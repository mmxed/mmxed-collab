#!/usr/bin/env python3
"""Build a Metamath proof step by step with Rumm, then export and verify it.

    prover.py init <label>            start the proof: hypotheses h1.. and goal qed
    prover.py apply <label> <goal> '<tactic>'   apply a tactic to an open goal; prints the new state
    prover.py show <label>            the state: open goals, UNBOUND metavariables
    prover.py undo <label>            go back one apply
    prover.py proof <label>           once PROVED: write the proof and verify it (mm.py check)

apply, show and undo print only the open goals; with --all, every row. (--open is the default.)
Once verified, proof also saves the worksheet, Solutions/<label>.mmp, which collab.py submit sends
along, and the tactics you applied, Solutions/<label>.tactics.

Look statements up with mm.py frame and mm.py search. Fetch the lemma first (collab.py get). Set
RUMM_LIBRARY to a .rmm file to use its tactics with { use ... }.

Adapted from rumm/examples/agentic-poc/prover.py (https://github.com/tirix/rumm, commit
5262042, Apache-2.0). Changes: works on fetched mission lemmas, shows $d, looks up through mm.py,
runs rumm once per step instead of keeping a server behind a named pipe, and exports the proof from
the saved state instead of replaying a tactic.
"""
import hashlib, json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mm, mmdb
from mmdb import ROOT, die


# ---------- rumm ----------

def rumm(area, req, timeout=120):
    """Send one request to `rumm serve` and return its answer.

    Each call starts rumm anew, which takes about half a second with set.mm. Nothing stays running,
    and requests of any size go through its standard input."""
    base, collector = mmdb.area_files(area)
    folder = os.path.join(mmdb.WORK, ".rumm", area)
    with open(collector, encoding="utf-8") as f:
        mm.private_copy(folder, f.read(), base)
    try:
        done = subprocess.run([mm.tool("rumm"), "serve", "--db", "check.mm"], cwd=folder, text=True,
                              input=json.dumps({**req, "id": 1}) + "\n", capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        die(f"rumm did not finish this tactic in {timeout} s; the state is unchanged. Try a smaller step")
    try:
        return json.loads(done.stdout)
    except ValueError:
        die(f"rumm failed (exit code {done.returncode}); the state is unchanged\n{done.stderr[-2000:]}")


# ---------- proof state ----------

def path(label, name):
    return os.path.join(mmdb.work_dir(label), name)


def load(label):
    if not os.path.exists(path(label, "state.json")):
        die(f"no proof state: prover.py init {label}")
    with open(path(label, "state.json")) as f:
        return json.load(f)


def history(label):
    """One entry per apply: the state before it, the goal and the tactic. Older entries are bare states."""
    if not os.path.exists(path(label, "history.json")):
        return []
    with open(path(label, "history.json")) as f:
        return json.load(f)


def write(label, name, value):
    tmp = path(label, name + ".tmp")
    with open(tmp, "w") as f:
        json.dump(value, f)
    os.replace(tmp, path(label, name))


def init(label):
    area = mmdb.statement(label)["area"]
    db = mmdb.load_area(area)
    s = db.stmts.get(label)
    if not s or s.kind != "$p":
        die(f"{label}: no $p with that label in the mission")
    steps = [{"label": f"h{n}", "expr": db.stmts[h].text(), "ref": h, "hyps": []} for n, h in enumerate(s.hyps, 1)]
    steps.append({"label": "qed", "expr": s.text(), "ref": None, "hyps": []})
    if os.path.exists(path(label, "state.json")):
        os.replace(path(label, "state.json"), path(label, "state.old.json"))
        print(f"the previous state is kept in work/{label}/state.old.json")
    write(label, "history.json", [])
    write(label, "state.json", {"theorem": label, "steps": steps, "dv": []})
    print(mm.frame_text(db, label))
    show(load(label), all_rows=True)


def finished(state):
    return not any(s["ref"] is None for s in state["steps"]) and not unbound(state)


def unbound(state):
    return sorted(set(re.findall(r"&[A-Z]\d+", " ".join(s["expr"] for s in state["steps"]))))


def row(s):
    return f"{s['label']}:{','.join(s['hyps'])}:{s['ref'] or '?'} {s['expr']}"


def added(state, db=None):
    """The $d pairs the proof added to the statement's own: sorted, without declared ones."""
    if not state.get("dv"):
        return []
    label = state["theorem"]
    return mmdb.added_pairs(db or mmdb.load_area(mmdb.statement(label)["area"]), label, state["dv"])


def show(state, all_rows=False):
    rows = [s for s in state["steps"] if all_rows or s["ref"] is None]
    for s in rows:
        print(row(s))
    if not all_rows:
        print(f"finished rows left out: {len(state['steps']) - len(rows)} (--all prints them)")
    pairs = added(state)
    if pairs:
        print("$d added:", ", ".join(f"{a} {b}" for a, b in pairs))
    goals = [s["label"] for s in state["steps"] if s["ref"] is None]
    print("OPEN:", ", ".join(goals) or "none", "| UNBOUND:", " ".join(unbound(state)) or "none")
    if finished(state):
        print(f"PROVED (next: prover.py proof {state['theorem']})")


def apply(label, goal, tactic, all_rows=False):
    state = load(label)
    req = {"method": "apply", "state": state, "goal": goal, "tactic": tactic, "adopt_dv": True}
    if os.environ.get("RUMM_LIBRARY"):
        req["library"] = os.path.abspath(os.path.expanduser(os.environ["RUMM_LIBRARY"]))
    r = rumm(mmdb.statement(label)["area"], req)
    for w in r.get("warnings", []):
        print("warning:", w)
    if not r["ok"]:
        print(f"FAILED ({r['error']['kind']}): {r['error']['message']}")
        sys.exit(2)
    db = mmdb.load_area(mmdb.statement(label)["area"])
    before = {mmdb.pair(a, b) for a, b in state.get("dv", [])}
    new = sorted({mmdb.pair(a, b) for a, b in r["state"].get("dv", [])} - before)
    forbidden = [(a, b, kind) for a, b in new for kind in [mmdb.dv_kind(db, label, a, b)]
                 if kind in ("self", "statement")]
    if forbidden:
        for a, b, kind in forbidden:
            print(mmdb.refusal(a, b, kind))
        print("find another proof, or stop and report the missing pair; the state is unchanged")
        sys.exit(2)
    write(label, "history.json", history(label) + [{"goal": goal, "tactic": tactic, "state": state}])
    write(label, "state.json", r["state"])
    print("produced:", " ".join(r["produced"]) or "none", "| updated:", " ".join(r["updated"]) or "none",
          "| removed:", " ".join(r["removed"]) or "none")
    show(r["state"], all_rows)


def undo(label, all_rows=False):
    hist = history(label)
    if not hist:
        die("nothing to undo")
    last = hist.pop()
    write(label, "state.json", last.get("state", last))
    write(label, "history.json", hist)
    show(load(label), all_rows)


def worksheet(state, proof_text):
    """The state in .mmp form. The server needs THEOREM=<label> on line 1; the sha256 ties it to its proof."""
    return "\n".join([f"$( <MM> <PROOF_ASST> THEOREM={state['theorem']}  LOC_AFTER=?",
                      f"* proof sha256: {hashlib.sha256(proof_text.strip().encode()).hexdigest()}",
                      *map(row, state["steps"]), "$)"]) + "\n"


def tactic_log(hist):
    log = [e for e in hist if "tactic" in e]
    lines = [f"{e['goal']}: {' '.join(e['tactic'].split())}" for e in log]
    if len(log) < len(hist):
        lines.insert(0, f"# earlier steps not recorded: {len(hist) - len(log)}")
    return "".join(line + "\n" for line in lines)


def proof(label):
    state = load(label)
    if not finished(state):
        die("the state still has open goals or unbound metavariables")
    try:
        text = mmdb.compressed_proof(mmdb.load_area(mmdb.statement(label)["area"]), label, state["steps"])
    except ValueError as e:
        die(f"could not export the proof: {e}")
    with open(path(label, "prover.proof"), "w") as f:
        f.write(text + "\n")
    print(text)
    mm.check(label, path(label, "prover.proof"), dv=added(state))       # exits if the proof is not OK
    solution = os.path.join(mmdb.SOLUTIONS, label)
    with open(solution + ".proof") as f:
        saved = f.read()
    for ending, content in ((".mmp", worksheet(state, saved)), (".tactics", tactic_log(history(label)))):
        with open(solution + ending, "w", encoding="utf-8") as f:
            f.write(content)
    print(f"worksheet and tactics: Solutions/{label}.mmp, Solutions/{label}.tactics")


def main(a):
    flags = {}
    if a and a[0] in ("apply", "show", "undo"):
        flags = {"all_rows": "--all" in a}
        a = [x for x in a if x != "--all" and (x != "--open" or a[0] == "undo")]
    cmds = {"init": (init, 1), "apply": (apply, 3), "show": (lambda l, **k: show(load(l), **k), 1), "undo": (undo, 1),
            "proof": (proof, 1)}
    if not a or a[0] not in cmds or len(a) - 1 != cmds[a[0]][1]:
        print(__doc__)
        sys.exit(1)
    cmds[a[0]][0](*a[1:], **flags)


if __name__ == "__main__":
    main(sys.argv[1:])
