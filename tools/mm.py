#!/usr/bin/env python3
"""Look up statements, drive metamath's proof assistant from a script, and check a proof.

    mm.py doctor                         is this clone ready to check, to prove, and signed in?
    mm.py frame [--save] <label>...      a statement with its hypotheses, in order, and its $d
    mm.py search [--labels] '<text>'     statements containing the text (or labels, with *)
    mm.py proof <label>                  the finished proof of a statement, step by step
    mm.py pa <label> <commands-file>     run proof-assistant commands on the lemma
    mm.py check <label> [<proof-file>]   verify a proof with metamath and metamath-knife

frame, search and proof cover set.mm and the mission's own statements, which are marked
[mission, proved] or [mission, open] as of the last `collab.py get`. `--save` also writes the frame to
cache/frames/. check reads Solutions/<label>.proof unless another file is given; run it before
every submission.
"""
import os, re, shutil, signal, subprocess, sys, tempfile, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmdb
from mmdb import ROOT, die

ANSI = re.compile(r"\x1b\[[0-9;]*m")


def tool(name, required=True):
    """A binary: the environment variable (RUMM, METAMATH, METAMATH_KNIFE), .tools/bin, then PATH."""
    given = os.environ.get(name.upper().replace("-", "_"))
    local = os.path.join(ROOT, ".tools", "bin", name)
    found = shutil.which(os.path.expanduser(given)) if given else \
        (local if os.access(local, os.X_OK) else shutil.which(name))
    if not found and required:
        die(f"{name} not found; run: sh scripts/setup.sh")
    return os.path.abspath(found) if found else None


def doctor():
    import collab       # here, because collab imports this module
    found = {name: tool(name, required=False) for name in ("metamath", "metamath-knife", "rumm")}
    for name, path in found.items():
        print(f"{name:15} {path or 'not found'}")
    ready = True
    for what, names in (("checking", ("metamath", "metamath-knife")), ("proving", ("rumm",))):
        missing = [name for name in names if not found[name]]
        print(f"{what + ':':15} " + (f"NOT ready, without {' and '.join(missing)}" if missing else "ready"))
        ready = ready and not missing
    print(f"{'sign-in:':15} " + ("a token is stored (not checked with the server)" if os.path.isfile(collab.TOKEN)
                                 else "no token is stored; to sign in, run: python3 tools/collab.py login"))
    if not ready:
        print("to install what is missing, run: sh scripts/setup.sh")
    sys.exit(0 if ready else 1)


# ---------- lookups ----------

def mark(s):
    """Where a mission statement stands; nothing for set.mm. A mission $a has no proof to speak of."""
    if not s.local:
        return ""
    return "   [mission]" if s.kind == "$a" else f"   [mission, {'open' if s.open else 'proved'}]"


def has_frame(db, label):
    s = db.stmts.get(label)
    return bool(s) and s.kind in ("$a", "$p")


def frame_text(db, label):
    s = db.stmts.get(label)
    if not has_frame(db, label):
        die(f"{label}: no $a or $p with that label in set.mm or the mission")
    lines = [f"  hyp {n}  {h} $e {db.stmts[h].text()}" for n, h in enumerate(s.hyps, 1)]
    lines.append(f"  {label} {s.kind} {s.text()}" + mark(s))
    if s.dv:
        lines.append("  $d " + " , ".join(f"{a} {b}" for a, b in s.dv))
    if s.dummy_dv:
        lines.append("  $d (for variables used only in the proof) " + " , ".join(f"{a} {b}" for a, b in s.dummy_dv))
    return "\n".join(lines)


def frame(args):
    save = "--save" in args
    labels = [a for a in args if a != "--save"]
    if not labels:
        die("frame needs a label")
    db = mmdb.load_area(mmdb.current_area())
    for label in labels:
        text = frame_text(db, mmdb.check_label(label))
        print(text)
        if save:
            folder = os.path.join(mmdb.CACHE, "frames")
            os.makedirs(folder, exist_ok=True)
            with open(os.path.join(folder, label + ".txt"), "w") as f:
                f.write(f"{db.stmts[label].comment}\n\n{text}\n")


def search(args, limit=40):
    labels = "--labels" in args
    rest = [a for a in args if a != "--labels"]
    if len(rest) != 1 or not rest[0].strip():
        die("search needs one quoted text")
    db = mmdb.load_area(mmdb.current_area())
    want = " ".join(rest[0].split())
    pattern = re.compile(".*".join(map(re.escape, want.split("*"))) + r"\Z") if labels else None
    n = 0
    for label in db.order:
        s = db.stmts[label]
        if s.type != "|-":
            continue
        if not (pattern.match(label) if labels else f" {want} " in f" {s.text()} "):
            continue
        n += 1
        if n <= limit:
            hyps = f"   [{len(s.hyps)} hyp]" if s.hyps else ""
            print(f"{label} {s.kind} {s.text()}{hyps}{mark(s)}")
    print(f"{n} match{'' if n == 1 else 'es'}" + (f" (first {limit} shown; refine the text)" if n > limit else ""))


# ---------- running metamath ----------

def run(cmd, cwd, seconds, max_bytes=2_000_000):
    """Run a command with no input, a time limit and an output limit. Returns (output, problem)."""
    with tempfile.TemporaryFile() as out:
        proc = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=out,
                                stderr=subprocess.STDOUT, start_new_session=True)
        t0, problem = time.time(), None
        while proc.poll() is None:
            time.sleep(0.05)
            if time.time() - t0 > seconds:
                problem = f"stopped after {seconds} s"
            elif os.fstat(out.fileno()).st_size > max_bytes:
                problem = "stopped: endless output (metamath was probably repeating a question)"
            if problem:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                break
        out.seek(0)
        text = ANSI.sub("", out.read(max_bytes).decode("utf-8", "replace"))
    return text, problem or (None if proc.returncode == 0 else f"exit code {proc.returncode}")


def without_repeats(text, longest=200):
    """The text with a block of lines that repeats up to the end shown once. For output cut off in a loop."""
    lines = text.split("\n")[:-1]      # the last line may be cut
    for size in range(1, min(longest, len(lines) // 3) + 1):
        if lines[-size:] == lines[-2 * size:-size] == lines[-3 * size:-2 * size]:
            start = len(lines) - size
            while start > 0 and lines[start - 1] == lines[start - 1 + size]:
                start -= 1
            return "\n".join(lines[:start + size] + [f"... (repeated {(len(lines) - start) // size} times)"])
    return text


def show_proof(label, limit=30000):
    """Print the proof of a $p of set.mm or the mission. A long one is saved whole in cache/proofs/."""
    area = mmdb.current_area()
    s = mmdb.load_area(area).stmts.get(mmdb.check_label(label))
    if not s or s.kind != "$p":
        die(f"{label}: no $p with that label in set.mm or the mission")
    if s.open:
        die(f"{label} is still open in the downloaded mission file; run collab.py get to refresh it")
    command = f"show proof {label} /lemmon /renumber"
    text, problem = run([tool("metamath"), f"read {area}.mm", "set scroll continuous", "set width 9999",
                         command, "exit"], mmdb.DOWNLOADS, 120, 20_000_000)
    _, found, shown = text.partition(f"MM> {command}\n")
    shown = shown.rpartition("MM> exit")[0].rstrip()
    if problem or not shown or shown.startswith("?"):
        die(f"metamath could not show the proof: {problem or ''}\n{(shown or text)[-2000:]}")
    if len(shown) > limit:
        folder = os.path.join(mmdb.CACHE, "proofs")
        os.makedirs(folder, exist_ok=True)
        path = os.path.join(folder, label + ".txt")
        with open(path, "w") as f:
            f.write(shown + "\n")
        shown = shown[:limit].rpartition("\n")[0] + f"\n... (cut; the whole proof is in {os.path.relpath(path, ROOT)})"
    print(shown)


def private_copy(folder, collector_text, base):
    """<folder>/check.mm and set.mm (a link), so that no tool can write to downloads/."""
    os.makedirs(folder, exist_ok=True)
    link = os.path.join(folder, "set.mm")
    if os.path.lexists(link):
        os.remove(link)
    os.symlink(base, link)
    with open(os.path.join(folder, "check.mm"), "w", encoding="utf-8") as f:
        f.write(collector_text)


def printed_proof(text):
    """The proof body that `show new_proof /compressed` printed last, or None if it has open steps."""
    last = text[text.rfind("show new_proof /compressed"):]
    m = re.search(r"(?s)below this line[^\n]*\n(.*?)\$\.", last)
    body = " ".join(m.group(1).replace("$=", " ").split()) if m else ""
    return body if body and "?" not in body else None


def pa(label, commands):
    area = mmdb.statement(label)["area"]
    base, collector = mmdb.area_files(area)
    with open(commands) as f:
        lines = [l.strip() for l in f if l.strip() and not l.startswith("#")]
    for l in lines:
        if re.match(r"(?i)(w(r(i(t(e)?)?)?)?|q(u(i(t)?)?)?|ex(i(t)?)?|\S*system|\")(\s|$)", l):
            die(f"leave this command out of the script: {l}")
    folder = os.path.join(mmdb.work_dir(label), "pa")
    with open(collector, encoding="utf-8") as f:
        private_copy(folder, f.read(), base)
    cmd = [tool("metamath"), "read check.mm", "set scroll continuous", "set width 9999", f"prove {label}",
           *lines, "show new_proof /unknown", "show new_proof /compressed"]
    text, problem = run(cmd, folder, 120)
    start = text.find(f"MM> prove {label}")
    shown = text[start if start >= 0 else 0:]
    if problem and "endless" in problem:
        shown = without_repeats(shown)
    print(shown if len(shown) < 30000 else shown[:15000] + "\n... (cut) ...\n" + shown[-15000:])
    if problem and problem.startswith("stopped"):
        print(f"{problem}. Nothing was kept. Give `assign` a step number and /no_unify, and set the "
              "variables with `let variable`.")
        sys.exit(2)
    body = printed_proof(text)
    if body is None:
        print("== NOT complete: the open steps are listed above")
        sys.exit(1)
    path = os.path.join(mmdb.work_dir(label), "pa.proof")
    with open(path, "w") as f:
        f.write(body + "\n")
    print(f"== complete: proof written to {os.path.relpath(path, ROOT)}")
    check(label, path)


# ---------- the final check ----------

def splice(text, label, proof):
    """The collector text with the open proof of `label` replaced."""
    blank = re.sub(r"(?s)\$\(.*?\$\)", lambda m: re.sub(r"\S", " ", m.group()), text)
    m = re.search(r"(?s)(?<!\S)" + re.escape(label) + r"\s+\$p\s.*?\$=(.*?)\$\.", blank)
    if not m:
        die(f"{label}: no $p with that label in the mission file")
    if "?" not in m.group(1).split():
        die(f"{label} already has a proof in the mission file; fetch it again")
    return text[:m.start(1)] + " " + proof + " " + text[m.end(1):]


def check(label, proof_file=None):
    area = mmdb.statement(label)["area"]
    base, collector = mmdb.area_files(area)
    path = proof_file or os.path.join(mmdb.SOLUTIONS, label + ".proof")
    if not os.path.isfile(path):
        die(f"no proof file {os.path.relpath(path, ROOT)}")
    with open(path) as f:
        proof = " ".join(f.read().split())
    if not proof or "?" in proof or "$" in proof:
        die("the proof file must hold a complete proof body, without $= $. or ?")
    metamath, knife = tool("metamath"), tool("metamath-knife")
    folder = os.path.join(mmdb.work_dir(label), "check")
    with open(collector, encoding="utf-8") as f:
        private_copy(folder, splice(f.read(), label, proof), base)

    text, problem = run([metamath, "read check.mm", "set scroll continuous", f"verify proof {label}", "exit"], folder, 120)
    tail = text[text.find("MM> verify proof"):]
    bad = problem or "?Error" in text or "?Warning" in tail or "not proved" in tail or "MM> verify proof" not in text
    print("metamath:       ", "REJECTED" if bad else "verified")
    if bad:
        print((text[text.find("?Error"):] if "?Error" in text else tail)[:4000], problem or "")

    text, problem = run([knife, "--verify", "check.mm"], folder, 300, 20_000_000)
    # Other open lemmas of the mission are reported as incomplete; anything else is a failure.
    blocks = re.split(r"(?m)^(?=(?:error|warning)\b)", text)[1:]
    wrong = [b for b in blocks if not b.startswith("warning: Proof incomplete")
             or re.search(r"\|\s+" + re.escape(label) + r"\s+\$p", b)]
    count = re.search(r"(\d+) diagnostics issued", text)
    bad2 = bool(wrong) or not count or int(count.group(1)) != len(blocks)
    print("metamath-knife: ", "REJECTED" if bad2 else "verified")
    if bad2:
        print("".join(wrong)[:4000] or text[-2000:], problem or "")
    if bad or bad2:
        print("== NOT OK")
        sys.exit(1)
    os.makedirs(mmdb.SOLUTIONS, exist_ok=True)
    final = os.path.join(mmdb.SOLUTIONS, label + ".proof")
    with open(final, "w") as f:
        f.write(proof + "\n")
    print(f"== OK: {os.path.relpath(final, ROOT)} is ready to submit")


def main(a):
    if a == ["doctor"]:
        doctor()
    elif a[:1] == ["frame"]:
        frame(a[1:])
    elif a[:1] == ["search"]:
        search(a[1:])
    elif a[:1] == ["proof"] and len(a) == 2:
        show_proof(a[1])
    elif a[:1] == ["pa"] and len(a) == 3:
        pa(a[1], a[2])
    elif a[:1] == ["check"] and len(a) in (2, 3):
        check(*a[1:])
    else:
        print(__doc__)
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
