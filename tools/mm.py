#!/usr/bin/env python3
"""Look up statements and proofs, and check a proof.

    mm.py doctor [--online]              check local tools and optionally verify the saved token
    mm.py frame [--save] [--tactic] <label>...
                                         statement, ordered hypotheses, rumm $f labels and $d
    mm.py search [--labels] '<text>'     statements containing the text (or labels, with *)
    mm.py search --shape '<expression>'  statements that conclude this (without |-; each ... for any
                                         tokens): first the same up to the names of variables, then
                                         more general ones, then the same without the antecedent or
                                         with another one
    mm.py proof <label>                  the finished proof of a statement, step by step
    mm.py check <label> [<proof-file>] [--dv <a>,<b>]...
                                         verify a proof with metamath and metamath-knife

frame, search and proof cover the mission's database (set.mm or iset.mm) and the mission's own statements, which are marked
[mission, proved] or [mission, open] as of the last `collab.py get`. frame marks an unknown label
`not found`, goes on with the others and exits 1. `--save` also writes the frame to
cache/frames/. `--tactic` adds, after each frame, an apply command with a `?` per $e hypothesis and a
`with ~<label> $ FILL IN $` for each variable that the goal cannot determine. check reads Solutions/<label>.proof unless another file is given; run it before
every submission. Each --dv adds one $d pair with a variable used only in the proof (prover.py proof
passes the pairs rumm adopted); on == OK they are saved in Solutions/<label>.dv and submitted with the
proof. A pair of two statement variables is refused.
"""
import hashlib, json, os, re, shutil, signal, subprocess, sys, tempfile, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmdb, unify
from mmdb import ROOT, die

MORE = 10         # how many statements of each further group search --shape shows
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


def sign_in_status(online):
    import collab       # here, because collab imports this module
    if not os.path.isfile(collab.TOKEN):
        return "no token is stored; to sign in, run: python3 tools/collab.py login", False
    if not online:
        return "a token is stored (not checked with the server)", False
    if not os.path.isfile(collab.SERVER):
        return "token unchecked (no saved server)", False
    try:
        with open(collab.SERVER) as f:
            saved = collab.base_address(f.read())
        if not saved or collab.base_address(os.environ.get("MMXED") or saved) != saved:
            return "token unchecked (server differs from saved address)", False
        me = collab.call("GET", "/api/v1/me", auth=True, refusals=True, timeout=5)
    except collab.Refused as e:
        if e.status == 401:
            return "token rejected; run: python3 tools/collab.py login", False
        return f"token unchecked (HTTP {e.status})", False
    except SystemExit:  # collab.call reports connection failures on stderr
        return "token unchecked (could not contact server)", False
    except (OSError, ValueError):
        return "token unchecked (read or response error)", False
    if isinstance(me, dict) and me.get("login"):
        return "token accepted", True
    return "token unchecked (unexpected response)", False


def doctor(online=False):
    found = {name: tool(name, required=False) for name in ("metamath", "metamath-knife", "rumm")}
    for name, path in found.items():
        print(f"{name:15} {path or 'not found'}")
    ready = True
    for what, names in (("checking", ("metamath", "metamath-knife")), ("proving", ("rumm",))):
        missing = [name for name in names if not found[name]]
        print(f"{what + ':':15} " + (f"NOT ready, without {' and '.join(missing)}" if missing else "ready"))
        ready = ready and not missing
    status, verified = sign_in_status(online)
    print(f"{'sign-in:':15} {status}")
    if not ready:
        print("to install what is missing, run: sh scripts/setup.sh")
    sys.exit(0 if ready and (not online or verified) else 1)


# ---------- lookups ----------

def restatement(db, label):
    """The `dffoo` to cite instead of a mission's own definition `df-foo`, or None.
    Only a local `$a |-` `df-...` with a local `$p` restatement is guarded; the database never is."""
    s = db.stmts.get(label)
    if not s or not s.local or s.kind != "$a" or s.type != "|-" or not label.startswith("df-"):
        return None
    r = db.stmts.get(label.replace("-", "", 1))
    return r.label if r and r.local and r.kind == "$p" else None


def mark(db, s):
    """Where a mission statement stands; nothing for the database. A mission $a has no proof to speak of."""
    if not s.local:
        return ""
    if s.kind == "$a":
        r = restatement(db, s.label)
        return f"   [mission, do not cite: use {r}]" if r else "   [mission]"
    return f"   [mission, {'open' if s.open else 'proved'}]"


def cited_labels(proof):
    """The labels a proof body cites: those between ( and ) of a compressed proof, or every token."""
    toks = proof.split()
    if toks[:1] == ["("]:
        return toks[1:toks.index(")")] if ")" in toks else toks[1:]
    return toks


def has_frame(db, label):
    s = db.stmts.get(label)
    return bool(s) and s.kind in ("$a", "$p")


def library(db):
    """The name of the mission's database, for messages."""
    return getattr(db, "library", "set.mm")


def frame_text(db, label):
    s = db.stmts.get(label)
    if not has_frame(db, label):
        die(f"{label}: no $a or $p with that label in {library(db)} or the mission")
    lines = [f"  hyp {n}  {h} $e {db.stmts[h].text()}" for n, h in enumerate(s.hyps, 1)]
    lines.append(f"  {label} {s.kind} {s.text()}" + mark(db, s))
    if s.floats:
        lines.append("  $f " + " , ".join(f"~{h} {db.stmts[h].text()}" for h in s.floats))
    if s.dv:
        lines.append("  $d " + " , ".join(f"{a} {b}" for a, b in s.dv))
    if s.dummy_dv:
        lines.append("  $d (for variables used only in the proof) " + " , ".join(f"{a} {b}" for a, b in s.dummy_dv))
    return "\n".join(lines)


def tactic_text(db, label):
    """An apply command for `label`: a `?` per $e hypothesis and a `with` entry to fill in for each
    variable that occurs in an $e hypothesis but not in the conclusion."""
    s = db.stmts[label]
    concl = set(s.expr)
    in_hyps = {t for h in s.hyps for t in db.stmts[h].expr}
    open_ = [f for f in s.floats if db.stmts[f].expr[0] in in_hyps - concl]
    parts = ["{ apply", "~" + label] + ["?"] * len(s.hyps)
    if open_:
        parts.append("with")
        parts += [f"~{f} $ FILL IN $" for f in open_]
    return "  " + " ".join(parts + ["}"])


def frame(args):
    save = "--save" in args
    tactic = "--tactic" in args
    labels = [a for a in args if a not in ("--save", "--tactic")]
    if not labels:
        die("frame needs a label")
    db = mmdb.load_area(mmdb.current_area())
    missing = False
    for label in labels:
        if not has_frame(db, label):
            print(f"  {label}: not found in {library(db)} or the mission")
            missing = True
            continue
        text = frame_text(db, label)
        print(text)
        if tactic:
            print(tactic_text(db, label))
        if save:
            folder = os.path.join(mmdb.CACHE, "frames")
            os.makedirs(folder, exist_ok=True)
            with open(os.path.join(folder, label + ".txt"), "w") as f:
                f.write(f"{db.stmts[label].comment}\n\n{text}\n")
    if missing:
        sys.exit(1)


def shape_matcher(db, tokens):
    """Match the whole expression, where each `...` stands for zero or more tokens.

    A query token that is a variable of the database matches any variable of the same type, the
    same one at every occurrence, and distinct query variables match distinct variables; every
    other token is literal. The closure returns None, "exact" (the tokens are equal literally) or
    "renamed".
    """
    parts = [[]]            # the tokens between the gaps
    for t in tokens:
        if t == unify.GAP:
            parts.append([])
        else:
            parts[-1].append(t)
    first, *middle = parts
    last = middle.pop() if middle else None
    middle = [part for part in middle if part]

    def kind(token):
        f = db.floats.get(token)
        return f.type if f else None

    def renaming(part, expr, at, to, back):
        """`to` and `back` extended so that `part` becomes the tokens of `expr` at `at`, or None."""
        to, back = dict(to), dict(back)
        for q, e in zip(part, expr[at:]):
            qt = kind(q)
            if qt is None:
                if q != e:
                    return None
            elif kind(e) != qt or to.setdefault(q, e) != e or back.setdefault(e, q) != q:
                return None
        return to, back

    def literal(part, expr, at, to, back):
        return (to, back) if expr[at:at + len(part)] == part else None

    def place(expr, fits, n, start, end, to, back):
        """Whether the middle parts from the n-th on fit, in order, into expr[start:end]."""
        if n == len(middle):
            return True
        for at in range(start, end - sum(map(len, middle[n:])) + 1):
            names = fits(middle[n], expr, at, to, back)
            if names and place(expr, fits, n + 1, at + len(middle[n]), end, *names):
                return True
        return False

    def matches(expr):
        end = len(expr) - len(last or ())
        if end < len(first) or (last is None and end != len(first)):
            return None
        for how, fits in (("exact", literal), ("renamed", renaming)):
            names = fits(first, expr, 0, {}, {})
            names = names and fits(last or [], expr, end, *names)
            if names and place(expr, fits, 0, len(first), end, *names):
                return how
        return None

    return matches


def search(args, limit=40):
    labels, shape = "--labels" in args, "--shape" in args
    if labels and shape:
        die("choose either --labels or --shape")
    rest = [a for a in args if a not in ("--labels", "--shape")]
    if len(rest) != 1 or not rest[0].strip():
        die("search needs one quoted text")
    want = " ".join(rest[0].split())
    if labels:
        pattern = re.compile(".*".join(map(re.escape, want.split("*"))) + r"\Z")
    db = mmdb.load_area(mmdb.current_area())
    if shape:
        matches = shape_matcher(db, want.split())
    found, renamed = [], []
    for label in db.order:
        s = db.stmts[label]
        if s.type != "|-":
            continue
        if shape:
            how = matches(s.expr)
            if how:
                (found if how == "exact" else renamed).append(label)
        elif pattern.match(label) if labels else f" {want} " in f" {s.text()} ":
            found.append(label)
    found += renamed
    n = len(found)

    def show(statements):
        for s in statements:
            hyps = f"   [{len(s.hyps)} hyp]" if s.hyps else ""
            print(f"{s.label} {s.kind} {s.text()}{hyps}{mark(db, s)}")

    show(db.stmts[label] for label in found[:limit])
    print(f"{n} match{'' if n == 1 else 'es'}" + (f" (first {limit} shown; refine the text)" if n > limit else ""))
    if shape:
        general, other = unify.hits(db, want.split(), skip=set(found), gap=True)
        for title, more in (("more general", general), ("without the antecedent, or with another one", other)):
            if more:
                print(f"{title}: {len(more)}" + (f" (best {MORE} shown)" if len(more) > MORE else ""))
                show(more[:MORE])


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


def show_proof(label, limit=30000):
    """Print the proof of a $p of the mission's database or the mission. A long one is saved whole in cache/proofs/."""
    area = mmdb.current_area()
    db = mmdb.load_area(area)
    s = db.stmts.get(mmdb.check_label(label))
    if not s or s.kind != "$p":
        die(f"{label}: no $p with that label in {library(db)} or the mission")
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
    """<folder>/check.mm and <library> (a link named as the base file, which the collector's
    `$[ <library> $]` include resolves to), so that no tool can write to downloads/."""
    os.makedirs(folder, exist_ok=True)
    link = os.path.join(folder, os.path.basename(base))
    if os.path.lexists(link):
        os.remove(link)
    os.symlink(base, link)
    with open(os.path.join(folder, "check.mm"), "w", encoding="utf-8") as f:
        f.write(collector_text)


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


def enclose(text, label, pairs):
    """The text with `label` (and the comment directly before it) in a new ${ $} block holding `pairs`."""
    blank = re.sub(r"(?s)\$\(.*?\$\)", lambda m: re.sub(r"\S", " ", m.group()), text)
    m = re.search(r"(?s)(?<!\S)" + re.escape(label) + r"\s+\$p\s.*?\$=.*?\$\.", blank)
    if not m:
        die(f"{label}: no $p with that label in the mission file")
    start = m.start()
    before = text[:start].rstrip()
    if before.endswith("$)"):
        start = before.rfind("$(")
    block = "${ " + " ".join(f"$d {a} {b} $." for a, b in pairs) + "\n"
    return text[:start] + block + text[start:m.end()] + "\n$}" + text[m.end():]


def check(label, proof_file=None, dv=()):
    area = mmdb.statement(label)["area"]
    base, collector = mmdb.area_files(area)
    path = proof_file or os.path.join(mmdb.SOLUTIONS, label + ".proof")
    if not os.path.isfile(path):
        die(f"no proof file {os.path.relpath(path, ROOT)}")
    with open(path) as f:
        proof = " ".join(f.read().split())
    if not proof or "?" in proof or "$" in proof:
        die("the proof file must hold a complete proof body, without $= $. or ?")
    pairs = []
    db = mmdb.load_area(area)
    guarded = []
    for cited in cited_labels(proof):
        r = restatement(db, cited)
        if r and r != label and cited not in guarded:
            guarded.append(cited)
    if guarded:
        for cited in guarded:
            print(f"REFUSED: {cited} is a mission definition: cite {restatement(db, cited)} instead (same statement)")
        print("== NOT OK")
        sys.exit(1)
    if dv:
        refused = [(a, b, kind) for a, b in dv for kind in [mmdb.dv_kind(db, label, a, b)]
                   if kind in ("self", "statement")]
        if refused:
            for a, b, kind in refused:
                print(mmdb.refusal(a, b, kind))
            print("== NOT OK")
            sys.exit(1)
        pairs = mmdb.added_pairs(db, label, dv)
    metamath, knife = tool("metamath"), tool("metamath-knife")
    folder = os.path.join(mmdb.work_dir(label), "check")
    with open(collector, encoding="utf-8") as f:
        text = splice(f.read(), label, proof)
    private_copy(folder, enclose(text, label, pairs) if pairs else text, base)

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
    dv_file = os.path.join(mmdb.SOLUTIONS, label + ".dv")
    if pairs:
        with open(dv_file, "w") as f:
            json.dump({"proof_sha256": hashlib.sha256(proof.encode()).hexdigest(), "dv": [list(p) for p in pairs]}, f)
        print(f"== OK: {os.path.relpath(final, ROOT)} and {os.path.relpath(dv_file, ROOT)} are ready to submit")
    else:
        if os.path.exists(dv_file):
            os.remove(dv_file)
        print(f"== OK: {os.path.relpath(final, ROOT)} is ready to submit")


def main(a):
    if a in (["doctor"], ["doctor", "--online"]):
        doctor(online="--online" in a)
    elif a[:1] == ["frame"]:
        frame(a[1:])
    elif a[:1] == ["search"]:
        search(a[1:])
    elif a[:1] == ["proof"] and len(a) == 2:
        show_proof(a[1])
    elif a[:1] == ["check"] and len(a) >= 2:
        rest, dv = a[1:], []
        while "--dv" in rest:
            i = rest.index("--dv")
            names = rest[i + 1].split(",") if i + 1 < len(rest) else []
            if len(names) != 2 or not all(names):
                die("--dv needs one pair: --dv <a>,<b>")
            dv.append(tuple(names))
            del rest[i:i + 2]
        if len(rest) not in (1, 2) or any(x.startswith("--") for x in rest):
            print(__doc__)
            sys.exit(1)
        check(*rest, dv=dv)
    else:
        print(__doc__)
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
