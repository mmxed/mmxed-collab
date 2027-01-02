#!/usr/bin/env python3
"""Tests of the tools on a small database. Run: python3 tests/test_tools.py"""
import contextlib, hashlib, http.server, io, json, os, re, shutil, socket, subprocess, sys, tempfile, threading, time, unittest
import unittest.mock

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import collab, discuss, mm, mmdb, prover, unify

# A real set.mm, for the test of tactics/mission.rmm. Read before setUp moves the folders.
SETMM = os.environ.get("SETMM") or os.path.join(mmdb.DOWNLOADS, "set.mm")

BASE = r"""
$c ( ) -> |- wff class setvar = A. $.
$( $j syntax 'wff'; syntax 'class'; syntax 'setvar'; syntax '|-' as 'wff'; $)
$v ph ps ch x y A B $.
wph $f wff ph $.  wps $f wff ps $.  wch $f wff ch $.
vx $f setvar x $.  vy $f setvar y $.  cA $f class A $.  cB $f class B $.
wi $a wff ( ph -> ps ) $.
cv $a class x $.
wceq $a wff A = B $.
wal $a wff A. x ph $.
$( A comment with $p in it. $)
${ mp.1 $e |- ph $.  mp.2 $e |- ( ph -> ps ) $.  mp $a |- ps $. $}
eqid $a |- A = A $.
ax-1 $a |- ( ph -> ( ps -> ph ) ) $.
${ ax-dum.1 $e |- ( ch -> ( ph -> ch ) ) $.  $d ph ch $.  ax-dum $a |- ( ph -> ph ) $. $}
${ $d x A $.  $d y A $.
  longer $a |- (
     A. x x = A -> A = A ) $. $}
"""
MISSION = r"""$[ set.mm $]
${ t.1 $e |- ph $.  t.2 $e |- ( ph -> ch ) $.  t.3 $e |- ( ch -> ps ) $.
   tst $p |- ps $= ? $. $}
other $p |- A = A $= ? $.
done $p |- B = B $= ( eqid ) AB $.
partial $p |- B = B $= ( eqid ) A? $.
df-x $a |- A = B $.
$( Needs $d ph ch, with ch used only in the proof. $)
dum $p |- ( ph -> ph ) $= ? $.
${ dume.1 $e |- ( ch -> ( ph -> ch ) ) $.  $d ph x $.
   dume $p |- ( ph -> ( ps -> ph ) ) $= ? $. $}
same $a |- ( ph -> ( ph -> ph ) ) $.
imp $a |- ( ph -> ps ) $.
eqx $a |- x = x $.
"""
# A stand-in for iset.mm: another database, with a statement set.mm lacks.
ISETMM = BASE + "isetonly $a |- ( ph -> ph ) $.\n"
ISET_MISSION = MISSION.replace("$[ set.mm $]", "$[ iset.mm $]")
# Rumm's grammar check refuses the `longer` and `eqx` statements, which the tests with rumm do not need.
RUMM_BASE, RUMM_MISSION = BASE.split("${ $d x A")[0], MISSION.split("eqx $a")[0]


class Base(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.dir)
        for name in ("DOWNLOADS", "WORK", "CACHE", "SOLUTIONS"):
            old = getattr(mmdb, name)
            self.addCleanup(setattr, mmdb, name, old)
            setattr(mmdb, name, os.path.join(self.dir, name.lower()))
        os.makedirs(mmdb.DOWNLOADS)
        self.write_files(BASE, MISSION)
        os.makedirs(mmdb.work_dir("tst"))
        with open(os.path.join(mmdb.work_dir("tst"), "statement.json"), "w") as f:
            json.dump({"area": "demo"}, f)
        with contextlib.redirect_stderr(io.StringIO()):
            self.db = mmdb.load_area("demo")

    @staticmethod
    def write_files(base, mission):
        for name, text in (("set.mm", base), ("demo.mm", mission)):
            with open(os.path.join(mmdb.DOWNLOADS, name), "w") as f:
                f.write(text)

    def out(self, f, *a):
        buf, code = io.StringIO(), 0
        with contextlib.redirect_stdout(buf):
            try:
                f(*a)
            except SystemExit as e:
                code = e.code
        return buf.getvalue(), code


class Tools(Base):
    steps = [{"label": "h1", "expr": "|- ph", "ref": "t.1", "hyps": []},
             {"label": "h2", "expr": "|- ( ph -> ch )", "ref": "t.2", "hyps": []},
             {"label": "h3", "expr": "|- ( ch -> ps )", "ref": "t.3", "hyps": []},
             {"label": "s1", "expr": "|- ch", "ref": "mp", "hyps": ["1", "2"]},
             {"label": "qed", "expr": "|- ps", "ref": "mp", "hyps": ["s1", "3"]}]

    def test_lookups(self):
        text = mm.frame_text(self.db, "longer")
        self.assertIn("|- ( A. x x = A -> A = A )", text)
        self.assertIn("$d A x", text)
        self.assertIn("for variables used only in the proof) A y", text)
        self.assertIn("longer", self.out(mm.search, ["( A. x x = A -> A = A )"])[0])
        for label, mark in (("tst", "[mission, open]"), ("partial", "[mission, open]"),
                            ("done", "[mission, proved]"), ("df-x", "[mission]")):
            self.assertIn(mark, self.out(mm.search, ["--labels", label])[0])
            self.assertIn(mark, mm.frame_text(self.db, label))
        self.assertNotIn("[mission", mm.frame_text(self.db, "longer"))
        self.assertTrue(mm.frame_text(self.db, "tst").startswith("  hyp 1  t.1 $e |- ph"))

    def test_frame_substitutions(self):
        text, code = self.out(mm.main, ["frame", "--save", "longer", "tst"])
        self.assertEqual(code, 0)
        self.assertIn("$f ~vx setvar x , ~cA class A", text)
        self.assertNotIn("~vy", text)
        # ch occurs only in the essential hypotheses.
        self.assertIn("$f ~wph wff ph , ~wps wff ps , ~wch wff ch", text)
        with open(os.path.join(mmdb.CACHE, "frames", "tst.txt")) as f:
            self.assertIn("~wch wff ch", f.read())

    def test_frame_goes_on_after_an_unknown_label(self):
        text, code = self.out(mm.main, ["frame", "nosuch", "eqid"])
        self.assertEqual(code, 1)
        self.assertRegex(text, r"nosuch: not found")
        self.assertIn("eqid $a |- A = A", text)

    def test_frame_tactic(self):
        extra = (" ${ syl.1 $e |- ( ph -> ps ) $.  syl.2 $e |- ( ps -> ch ) $.  syl $a |- ( ph -> ch ) $. $}\n"
                 " ${ a2.1 $e |- ph $.  a2.2 $e |- ps $.  a2 $a |- ( ph -> ps ) $. $}\n"
                 " ${ $d y A $.  b2.1 $e |- A = A $.  b2 $a |- B = B $. $}\n")
        self.write_files(BASE + extra, MISSION)
        commands = {"tst": "  { apply ~tst ? ? ? with ~wph $ FILL IN $ ~wch $ FILL IN $ }",
                    "mp": "  { apply ~mp ? ? with ~wph $ FILL IN $ }",
                    "ax-dum": "  { apply ~ax-dum ? with ~wch $ FILL IN $ }",
                    "eqid": "  { apply ~eqid }",
                    "syl": "  { apply ~syl ? ? with ~wps $ FILL IN $ }",
                    "a2": "  { apply ~a2 ? ? }",
                    "longer": "  { apply ~longer }",
                    "b2": "  { apply ~b2 ? with ~cA $ FILL IN $ }"}
        text, code = self.out(mm.main, ["frame", "--tactic", *commands])
        self.assertEqual(code, 0, text)
        with contextlib.redirect_stderr(io.StringIO()):
            db = mmdb.load_area("demo")
        expected = "".join(mm.frame_text(db, label) + "\n" + command + "\n" for label, command in commands.items())
        self.assertEqual(text, expected)
        self.assertNotIn("~vy", text)
        # --tactic may come anywhere; --save writes the frame without the command.
        text, code = self.out(mm.main, ["frame", "--save", "tst", "--tactic"])
        self.assertEqual(code, 0)
        self.assertIn(commands["tst"], text)
        with open(os.path.join(mmdb.CACHE, "frames", "tst.txt")) as f:
            self.assertNotIn("{ apply", f.read())
        # An unknown label is reported and the others still get their command.
        text, code = self.out(mm.main, ["frame", "--tactic", "nosuch", "eqid"])
        self.assertEqual(code, 1)
        self.assertEqual(text, "  nosuch: not found in set.mm or the mission\n"
                               + mm.frame_text(db, "eqid") + "\n  { apply ~eqid }\n")

    @unittest.skipUnless(mm.tool("rumm", required=False), "rumm is not installed")
    def test_guide_example_of_with(self):
        base = RUMM_BASE.replace("$v ph ps ch", "$v ph ps ch th").replace("wch $f wff ch $.", "wch $f wff ch $.  wth $f wff th $.")
        base += "${ syl.1 $e |- ( ph -> ps ) $.  syl.2 $e |- ( ps -> ch ) $.  syl $a |- ( ph -> ch ) $. $}\n"
        mission = RUMM_MISSION + ("${ ex.1 $e |- ( ph -> ch ) $.  ex.2 $e |- ( ph -> ps ) $.  ex.3 $e |- ( ps -> th ) $.\n"
                                  "   ex $p |- ( ph -> th ) $= ? $. $}\n")
        self.write_files(base, mission)
        os.makedirs(mmdb.work_dir("ex"))
        with open(os.path.join(mmdb.work_dir("ex"), "statement.json"), "w") as f:
            json.dump({"area": "demo"}, f)
        with contextlib.redirect_stderr(io.StringIO()):
            self.out(prover.main, ["init", "ex"])
            wrong, code = self.out(prover.main, ["apply", "ex", "qed", "{ apply ~syl ! ? }", "--open"])
            print("\n--- { apply ~syl ! ? }\n" + wrong, file=sys.__stderr__)
            self.assertEqual(code, 0, wrong)
            self.assertIn("|- ( ch -> th )", wrong)
            self.out(prover.main, ["undo", "ex"])
            right, code = self.out(prover.main, ["apply", "ex", "qed", "{ apply ~syl ! ? with ~wps $ ps $ }", "--open"])
            print("--- { apply ~syl ! ? with ~wps $ ps $ }\n" + right, file=sys.__stderr__)
            self.assertEqual(code, 0, right)
            self.assertIn("|- ( ps -> th )", right)
            self.assertNotIn("|- ( ch -> th )", right)

    @staticmethod
    def shape_groups(text):
        """The output of search --shape: the lines of the matches, the count line, {title line: labels}."""
        lines = text.splitlines()
        n = next(i for i, line in enumerate(lines) if re.match(r"\d+ match(es)?\b", line))
        groups = {}
        for line in lines[n + 1:]:
            if re.search(r": \d+( \(best \d+ shown\))?$", line):
                labels = groups[line] = []
            else:
                labels.append(line.split()[0])
        return lines[:n], lines[n], groups

    def test_search_shape(self):
        def results(query):
            text, code = self.out(mm.main, ["search", "--shape", query])
            self.assertEqual(code, 0)
            return {line.split()[0] for line in self.shape_groups(text)[0]}

        everyeq = {"eqid", "other", "done", "partial"}
        self.assertEqual(results("A  = A"), everyeq)
        self.assertEqual(results("B = B"), everyeq)
        self.assertEqual(results("( ps -> ( ph -> ps ) )"), {"ax-1", "dume"})
        self.assertEqual(results("( A. y y = B -> B = B )"), {"longer"})
        self.assertEqual(results("( ph -> ph )"), {"ax-dum", "dum"})
        self.assertEqual(results("( ph -> ps )"), {"imp"})
        self.assertEqual(results("A = B"), {"df-x"})
        self.assertEqual(results("x = x"), {"eqx"})
        self.assertNotIn("eqx", results("A = A"))
        self.assertFalse(results("A -> A"))
        self.assertEqual(self.out(mm.main, ["search", "--shape", "A -> A"])[0].strip(), "0 matches")
        self.assertEqual(results("( ph -> ... )"), {"ax-1", "ax-dum", "dum", "dume", "same", "imp"})
        self.assertEqual(results("... = A"), everyeq | {"df-x"})
        self.assertEqual(results("A = ..."), everyeq | {"df-x"})
        self.assertEqual(results("A ... = A"), everyeq)
        self.assertFalse(results("A = ... = A"))
        # Exact-name matches first, each group in database order; the cap counts the combined order.
        text, _ = self.out(mm.main, ["search", "--shape", "B = B"])
        self.assertEqual([line.split()[0] for line in self.shape_groups(text)[0]], ["done", "partial", "eqid", "other"])
        text, _ = self.out(mm.search, ["--shape", "B = B"], 2)
        self.assertEqual([line.split()[0] for line in self.shape_groups(text)[0]], ["done", "partial"])
        self.assertEqual(self.shape_groups(text)[1], "4 matches (first 2 shown; refine the text)")
        self.assertEqual(results("... = ..."), everyeq | {"df-x", "eqx", "longer"})
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.out(mm.search, ["--labels", "--shape", "ph"])[1], 1)

    def test_search_shape_several_gaps(self):
        def results(query):
            return [line.split()[0] for line in self.shape_groups(self.out(mm.search, ["--shape", query])[0])[0]]

        self.assertEqual(results("( ... -> ... = ... )"), ["longer"])
        self.assertEqual(results("( ph -> ( ... -> ph ... )"), ["ax-1", "dume", "same"])
        self.assertEqual(results("... ( ph -> ... ph ... )"), ["ax-1", "ax-dum", "dum", "dume", "same"])
        self.assertEqual(results("... A. ... A. ..."), [])

    def test_search_shape_wider(self):
        def search(query):
            matches, count, groups = self.shape_groups(self.out(mm.search, ["--shape", query])[0])
            return len(matches), count, groups

        # More general: A stands for `x`, and ph for `A. x ph`. `imp` shares too little.
        n, count, groups = search("( A. x ph -> ( ps -> A. x ph ) )")
        self.assertEqual((n, count), (0, "0 matches"))
        self.assertEqual(groups, {"more general: 2": ["ax-1", "dume"]})
        # `longer` concludes A = A under an antecedent of its own.
        self.assertEqual(search("A = x")[2], {"more general: 1": ["df-x"]})
        other = "without the antecedent, or with another one: 1"
        self.assertEqual(search("x = x")[2], {
            "more general: 5": ["eqid", "other", "done", "partial", "df-x"], other: ["longer"]})
        # The closed form of a deduction, and the same conclusion under another antecedent.
        n, count, groups = search("( ps -> x = x )")
        self.assertEqual((n, count), (0, "0 matches"))
        closed = groups["without the antecedent, or with another one: 7"]
        self.assertEqual(set(closed), {"eqid", "other", "done", "partial", "df-x", "eqx", "longer"})
        self.assertEqual(closed[-1], "longer")          # the longest statement comes last
        # At most mm.MORE of a group are shown.
        with unittest.mock.patch.object(mm, "MORE", 2):
            self.assertEqual(search("x = x")[2], {
                "more general: 5 (best 2 shown)": ["eqid", "other"], other: ["longer"]})

    def test_dots_are_a_wildcard_only_in_a_search(self):
        dots = """$c ... NN $.  $v M N $.  cM $f class M $.  cN $f class N $.
            cfz $a class ( M ... N ) $.  cnn $a class NN $.
            fz $a |- ( M ... N ) = NN $.  pl $a |- ( M = N -> N = M ) $."""
        self.write_files(BASE, MISSION + dots)
        db = mmdb.load_area("demo")

        def labels(query, gap):
            return [s.label for group in unify.hits(db, query.split(), gap=gap) for s in group]

        self.assertIn("fz", labels("( x ... y ) = NN", False))
        self.assertNotIn("fz", labels("( x = y ) = NN", False))
        self.assertNotIn("fz", labels("... = NN", False))
        self.assertIn("fz", labels("... = NN", True))
        self.assertNotIn("pl", labels("( x ... y = x )", False))
        self.assertIn("pl", labels("( x ... y = x )", True))
        # Plain search takes the symbol literally too.
        self.assertIn("1 match\n", self.out(mm.search, ["( M ... N )"])[0])

    def test_show_proof(self):
        with contextlib.redirect_stderr(io.StringIO()) as err:
            text, code = self.out(mm.main, ["proof", "done"])
            self.assertEqual((code, "eqid" in text, "MM>" in text), (0, True, False), text)
            text, _ = self.out(mm.show_proof, "done", 5)
            self.assertIn("cut", text)
            with open(os.path.join(mmdb.CACHE, "proofs", "done.txt")) as f:
                self.assertIn("eqid", f.read())
            for label in ("tst", "partial", "eqid", "missing"):
                self.assertEqual(self.out(mm.main, ["proof", label]), ("", 1))
        self.assertIn("still open", err.getvalue())

    def test_export_and_check(self):
        proof = mmdb.compressed_proof(self.db, "tst", self.steps)
        path = os.path.join(self.dir, "p")
        with open(path, "w") as f:
            f.write(proof)
        text, code = self.out(mm.check, "tst", path)
        self.assertEqual((code, "== OK" in text), (0, True), text)
        with open(path, "w") as f:
            f.write("( mp ) AB")
        text, code = self.out(mm.check, "tst", path)
        self.assertEqual((code, "== NOT OK" in text), (1, True), text)

    def test_export_refuses_bad_steps(self):
        wrong = [dict(s) for s in self.steps]
        wrong[3]["expr"] = "|- ps"
        with self.assertRaises(ValueError):
            mmdb.compressed_proof(self.db, "tst", wrong)

    def test_check_only_submission(self):
        os.makedirs(mmdb.SOLUTIONS)
        with open(os.path.join(mmdb.SOLUTIONS, "tst.proof"), "w") as f:
            f.write("( mp ) AB")
        with open(os.path.join(mmdb.work_dir("tst"), "statement.json"), "w") as f:
            json.dump({"area": "demo", "statementHash": "h"}, f)
        sent, index = [], {}

        def call(method, path, body=None, auth=False, refusals=False):
            if method == "GET":
                return index
            sent.append(body)
            return {"verdict": "accepted"}

        self.addCleanup(setattr, collab, "call", collab.call)
        collab.call = call
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.out(collab.main, ["submit", "--check-only", "tst"])[1], 1)
            self.assertEqual(self.out(collab.main, ["submit", "--chek-only", "tst"])[1], 1)
        self.assertEqual(sent, [])           # an old server, or a typo: nothing is sent
        index["submissions"] = {"checkOnly": True}
        text, code = self.out(collab.main, ["submit", "tst", "--check-only"])
        self.assertEqual((code, sent[-1]["checkOnly"]), (0, True))
        self.assertIn("still open", text)
        self.out(collab.main, ["submit", "tst"])
        self.assertNotIn("checkOnly", sent[-1])

    @unittest.skipUnless(mm.tool("rumm", required=False), "rumm is not installed")
    def test_long_requests_reach_rumm(self):
        self.write_files(RUMM_BASE, RUMM_MISSION)
        steps = [dict(s) for s in self.steps[:3]]
        for n in range(1, 400):       # well over the size of a pipe buffer
            steps.append({"label": f"s{n}", "expr": "|- ch", "ref": "mp", "hyps": ["1", "2"]})
        steps.append({"label": "qed", "expr": "|- ps", "ref": None, "hyps": []})
        r = prover.rumm("demo", {"method": "apply", "goal": "qed", "tactic": "{ apply ~mp ? ! }",
                                 "state": {"theorem": "tst", "steps": steps, "dv": []}}, timeout=30)
        self.assertTrue(r["ok"], r["error"])

    def test_endless_output_is_stopped(self):
        text, problem = mm.run(["sh", "-c", "yes"], self.dir, 20, 10000)
        self.assertIn("endless", problem)

    @unittest.skipUnless(mm.tool("rumm", required=False), "rumm is not installed")
    def test_prover_from_start_to_proof(self):
        self.write_files(RUMM_BASE, RUMM_MISSION)
        with contextlib.redirect_stderr(io.StringIO()):
            text, _ = self.out(prover.main, ["init", "tst"])
            text, code = self.out(prover.main, ["apply", "tst", "qed", "{ apply ~mp ? ! }", "--open"])
            self.assertEqual(code, 0, text)
            self.assertIn("|- ch", text)
            self.assertNotIn("h1:", text)
            self.assertIn("h1:", self.out(prover.main, ["show", "tst", "--all"])[0])
            self.out(prover.main, ["undo", "tst"])
            nested = "{ apply ~mp { apply ~mp ! ! with ~wph $ ph $ } ! with ~wph $ ch $ }"
            text, code = self.out(prover.main, ["apply", "tst", "qed", nested])
            self.assertIn("PROVED", text)
            text, code = self.out(prover.main, ["proof", "tst"])
        self.assertEqual((code, "== OK" in text), (0, True), text)

    @unittest.skipUnless(mm.tool("rumm", required=False) and os.path.isfile(SETMM),
                         "needs rumm and a real set.mm: run collab.py get, or set SETMM")
    def test_shared_tactics_on_set_mm(self):
        os.remove(os.path.join(mmdb.DOWNLOADS, "set.mm"))
        os.symlink(os.path.abspath(SETMM), os.path.join(mmdb.DOWNLOADS, "set.mm"))
        goals = {   # the first is the substitution step of lsegep2
            "zzseg": ("equality", "( t = 0 -> ( B = ( ( t x. A ) + ( ( 1 - t ) x. B ) )"
                                  " <-> B = ( ( 0 x. A ) + ( ( 1 - 0 ) x. B ) ) ) )"),
            "zzfv": ("equality", "( t = 0 -> ( B = ( ( F ` t ) + A ) <-> B = ( ( F ` 0 ) + A ) ) )"),
            "zzneg": ("equality", "( t = 0 -> ( B = ( -u t + A ) <-> B = ( -u 0 + A ) ) )"),
            "zzboth": ("equality", "( t = 0 -> ( ( t x. A ) = ( t + B ) <-> ( 0 x. A ) = ( 0 + B ) ) )"),
            "zzre": ("reals_closure", "( ( A e. RR /\\ B e. RR ) -> ( ( A x. B ) - ( A + B ) ) e. RR )"),
            "zzre2": ("reals_closure", "( ( A e. CC /\\ B e. RR ) -> ( ( abs ` A ) + ( ( sin ` B ) ^ 2 ) ) e. RR )"),
            "zzcc": ("complex_closure", "( ( ( A e. CC /\\ B e. RR ) /\\ B =/= 0 ) ->"
                                        " ( ( ( A ^ 3 ) - ( _i x. 2 ) ) / B ) e. CC )"),
            "zzexp": ("complex_closure", "( ph -> ( 2 ^ ( 1 + 1 ) ) e. CC )"),
            "zzexp2": ("complex_closure", "( ( A e. CC /\\ N e. NN0 ) -> ( A ^ ( 2 x. N ) ) e. CC )")}
        with open(os.path.join(mmdb.DOWNLOADS, "demo.mm"), "w") as f:
            f.write("$[ set.mm $]\n" + "".join(f"{k} $p |- {g} $= ? $.\n" for k, (_, g) in goals.items()))
        library = os.path.join(mm.ROOT, "tactics", "mission.rmm")
        with unittest.mock.patch.dict(os.environ, RUMM_LIBRARY=library), \
                contextlib.redirect_stderr(io.StringIO()):
            for label, (tactic, _) in goals.items():
                with self.subTest(label):
                    os.makedirs(mmdb.work_dir(label), exist_ok=True)
                    with open(os.path.join(mmdb.work_dir(label), "statement.json"), "w") as f:
                        json.dump({"area": "demo"}, f)
                    self.out(prover.main, ["init", label])
                    text, _ = self.out(prover.main, ["apply", label, "qed", "{ use " + tactic + " }"])
                    self.assertIn("PROVED", text)
                    text, code = self.out(prover.main, ["proof", label])
                    self.assertEqual((code, "== OK" in text), (0, True), text)

    def test_server_address(self):
        for given in ("http://localhost:8000", "http://localhost:8000/", "http://localhost:8000/api/v1",
                      "http://localhost:8000/api/v1/"):
            self.assertEqual(collab.base_address(given), "http://localhost:8000")

    def test_version_compares_with_the_remote(self):
        def git(where, *args):
            subprocess.run(["git", "-C", where, "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
                           check=True, capture_output=True)
        origin, clone = os.path.join(self.dir, "origin"), os.path.join(self.dir, "clone")
        os.makedirs(origin)
        git(origin, "init", "-q")
        git(origin, "commit", "-q", "--allow-empty", "-m", "one")
        git(self.dir, "clone", "-q", origin, clone)
        self.addCleanup(setattr, collab, "ROOT", collab.ROOT)
        collab.ROOT = clone
        self.assertEqual(self.out(collab.version)[1], 0)
        git(origin, "commit", "-q", "--allow-empty", "-m", "two")
        text, code = self.out(collab.version)
        self.assertEqual((code, "out of date by 1 commit:" in text), (1, True), text)

    def test_doctor(self):
        bin_dir = os.path.join(self.dir, "bin")
        os.makedirs(bin_dir)
        names = ("metamath", "metamath-knife", "rumm")
        for name in names:
            with open(os.path.join(bin_dir, name), "w") as f:
                f.write("#!/bin/sh\n")
            os.chmod(os.path.join(bin_dir, name), 0o755)
        token = os.path.join(self.dir, "token")
        checking, proving = "checking:       ", "proving:        "
        for missing, code, lines in (
                ((), 0, (checking + "ready", proving + "ready")),
                (("rumm",), 1, (checking + "ready", proving + "NOT ready, without rumm")),
                (("metamath",), 1, (checking + "NOT ready, without metamath", proving + "ready")),
                (("metamath-knife",), 1, (checking + "NOT ready, without metamath-knife", proving + "ready"))):
            env = {n.upper().replace("-", "_"): os.path.join(bin_dir, n if n not in missing else "none") for n in names}
            with self.subTest(missing=missing), unittest.mock.patch.dict(os.environ, env), \
                    unittest.mock.patch.object(collab, "TOKEN", token), \
                    unittest.mock.patch.object(collab.OPENER, "open", side_effect=AssertionError("a request")):
                without, got = self.out(mm.main, ["doctor"])
                self.assertEqual(got, code, without)
                for line in lines:
                    self.assertIn(line, without.splitlines())
                self.assertEqual("sh scripts/setup.sh" in without, code == 1)
                self.assertIn("collab.py login", without)
                with open(token, "w") as f:
                    f.write("very-secret\n")
                stored, got = self.out(mm.main, ["doctor"])
                os.remove(token)
                self.assertEqual(got, code)
                self.assertNotEqual(stored, without)
                self.assertIn("not checked with the server", stored)
                self.assertNotIn("very-secret", stored)


class Prover(Base):
    """The prover commands, with a stand-in for rumm that knows the two tactics below."""
    FIRST, SECOND = "{ apply ~mp\n   ?  ! }", "{ apply ~mp ! ! }"
    HYPS, DONE = Tools.steps[:3], Tools.steps[3:]
    S1 = {"label": "s1", "expr": "|- ch", "ref": None, "hyps": []}
    QED = {"label": "qed", "expr": "|- ps", "ref": None, "hyps": []}

    def setUp(self):
        super().setUp()
        patch = unittest.mock.patch.object(prover, "rumm", self.rumm)
        patch.start()
        self.addCleanup(patch.stop)
        self.run_prover("init", "tst")

    def state(self, *steps):
        return {"theorem": "tst", "steps": [*self.HYPS, *steps], "dv": []}

    def rumm(self, area, req, timeout=120):
        after = {("qed", self.FIRST): self.state(self.S1, self.DONE[1]), ("s1", self.SECOND): self.state(*self.DONE)}
        new = after.get((req["goal"], req["tactic"]))
        if not new:
            return {"ok": False, "error": {"kind": "stand-in", "message": "refused"}}
        return {"ok": True, "state": new, "produced": [], "updated": [], "removed": []}

    def run_prover(self, *a):
        with contextlib.redirect_stderr(io.StringIO()):
            return self.out(prover.main, list(a))

    def solution(self, ending):
        with open(os.path.join(mmdb.SOLUTIONS, "tst" + ending), encoding="utf-8") as f:
            return f.read()

    def prove(self):
        for goal, tactic in (("qed", self.FIRST), ("s1", self.SECOND)):
            self.assertEqual(self.run_prover("apply", "tst", goal, tactic)[1], 0)

    def test_open_goals_only_by_default(self):
        hyps = ["h1::t.1 |- ph", "h2::t.2 |- ( ph -> ch )", "h3::t.3 |- ( ch -> ps )"]
        s1, qed, qed_done = "s1::? |- ch", "qed::? |- ps", "qed:s1,3:mp |- ps"
        left = "finished rows left out: %d (--all prints them)"

        def rows(*a):
            text, code = self.run_prover(*a)
            self.assertEqual(code, 0, text)
            self.assertIn("OPEN: ", text)
            return [l for l in text.splitlines() if not l.startswith(("OPEN:", "produced:"))]

        apply, undo = ("apply", "tst", "qed", self.FIRST), ("undo", "tst")
        for flags, after_apply, after_undo in (
                ((), [s1, left % 4], [qed, left % 3]),
                (("--all",), [*hyps, s1, qed_done], [*hyps, qed])):
            self.assertEqual(rows(*apply, *flags), after_apply)
            self.assertEqual(rows("show", "tst", *flags), after_apply)
            self.assertEqual(rows(*undo, *flags), after_undo)
        self.assertEqual(rows(*apply, "--open"), [s1, left % 4])
        self.assertEqual(self.run_prover("show", "tst", "--open"), self.run_prover("show", "tst"))
        self.assertEqual(self.run_prover("show", "tst", "--open", "--all"), self.run_prover("show", "tst", "--all"))
        self.assertEqual([l for l in rows("init", "tst") if l[:1] == "h"], hyps)

    def test_files_of_a_finished_proof(self):
        self.prove()
        self.run_prover("undo", "tst")
        self.assertEqual(self.run_prover("apply", "tst", "s1", "{ nonsense }")[1], 2)
        self.run_prover("apply", "tst", "s1", self.SECOND)
        rows = [l for l in self.run_prover("show", "tst", "--all")[0].splitlines() if "|-" in l]
        self.assertEqual(len(rows), 5)
        text, code = self.run_prover("proof", "tst")
        self.assertEqual((code, "== OK" in text), (0, True), text)
        sha = hashlib.sha256(self.solution(".proof").strip().encode()).hexdigest()
        self.assertEqual(self.solution(".mmp").splitlines(),
                         ["$( <MM> <PROOF_ASST> THEOREM=tst  LOC_AFTER=?", f"* proof sha256: {sha}", *rows, "$)"])
        self.assertEqual(self.solution(".tactics"), "qed: { apply ~mp ? ! }\ns1: { apply ~mp ! ! }\n")

    def test_no_files_when_the_check_fails(self):
        self.prove()
        with unittest.mock.patch.object(mmdb, "compressed_proof", return_value="( mp ) AB"):
            text, code = self.run_prover("proof", "tst")
        self.assertEqual((code, "== NOT OK" in text), (1, True), text)
        self.assertFalse(os.path.isdir(mmdb.SOLUTIONS) and os.listdir(mmdb.SOLUTIONS))

    def test_history_of_bare_states(self):
        start, middle = self.state(self.QED), self.state(self.S1, self.DONE[1])
        prover.write("tst", "history.json", [start, middle])
        prover.write("tst", "state.json", self.state(*self.DONE))
        self.run_prover("undo", "tst")
        self.assertEqual(prover.load("tst"), middle)
        self.assertEqual(prover.history("tst"), [start])
        self.run_prover("apply", "tst", "s1", self.SECOND)
        text, code = self.run_prover("proof", "tst")
        self.assertEqual((code, "== OK" in text), (0, True), text)
        self.assertEqual(self.solution(".tactics"), "# earlier steps not recorded: 1\ns1: { apply ~mp ! ! }\n")


class TwoDatabases(Base):
    """A set.mm mission (demo) and an iset.mm mission (idemo) in one clone."""

    def setUp(self):
        super().setUp()
        for name, text in (("iset.mm", ISETMM), ("idemo.mm", ISET_MISSION)):
            with open(os.path.join(mmdb.DOWNLOADS, name), "w") as f:
                f.write(text)

    def as_area(self, area, f, *a):
        """Standard output, exit code and standard error of f run with MMXED_AREA=area."""
        with unittest.mock.patch.dict(os.environ, {"MMXED_AREA": area}), \
                contextlib.redirect_stderr(io.StringIO()) as err:
            text, code = self.out(f, *a)
        return text, code, err.getvalue()

    def test_each_mission_uses_its_own_database(self):
        self.assertEqual(mmdb.area_files("demo")[0], os.path.join(mmdb.DOWNLOADS, "set.mm"))
        self.assertEqual(mmdb.area_files("idemo")[0], os.path.join(mmdb.DOWNLOADS, "iset.mm"))
        indexing = []
        for _ in range(2):
            for area, found in (("demo", False), ("idemo", True)):
                text, code, err = self.as_area(area, mm.main, ["frame", "isetonly", "eqid"])
                indexing += [line for line in err.splitlines() if line.startswith("indexing")]
                self.assertEqual(code, 0 if found else 1, text)
                self.assertIn("eqid $a |- A = A", text)
                if found:
                    self.assertIn("isetonly $a |- ( ph -> ph )", text)
                else:
                    self.assertIn("isetonly: not found in set.mm or the mission", text)
                text, code, err = self.as_area(area, mm.search, ["--labels", "isetonly"])
                indexing += [line for line in err.splitlines() if line.startswith("indexing")]
                self.assertEqual("isetonly" in text, found, text)
                text, code, err = self.as_area(area, mm.main, ["proof", "done"])
                indexing += [line for line in err.splitlines() if line.startswith("indexing")]
                self.assertEqual(code, 0, err)
        # set.mm was indexed by setUp; iset.mm once, and switching back rebuilds neither.
        self.assertEqual(indexing, ["indexing iset.mm (once per download) ..."])
        self.assertEqual(sorted(os.listdir(os.path.join(mmdb.CACHE, "index"))), ["iset.mm.pickle", "set.mm.pickle"])
        _, code, err = self.as_area("idemo", mm.main, ["frame", "nosuch"])
        self.assertEqual(code, 1)
        text, _, _ = self.as_area("idemo", mm.main, ["frame", "nosuch"])
        self.assertIn("nosuch: not found in iset.mm or the mission", text)

    def test_check_of_an_iset_mission(self):
        with open(os.path.join(mmdb.work_dir("tst"), "statement.json"), "w") as f:
            json.dump({"area": "idemo"}, f)
        with contextlib.redirect_stderr(io.StringIO()):
            db = mmdb.load_area("idemo")
        proof = mmdb.compressed_proof(db, "tst", Tools.steps)
        path = os.path.join(self.dir, "p")
        with open(path, "w") as f:
            f.write(proof)
        with contextlib.redirect_stderr(io.StringIO()):
            text, code = self.out(mm.check, "tst", path)
        self.assertEqual((code, "== OK" in text), (0, True), text)
        folder = os.path.join(mmdb.work_dir("tst"), "check")
        link = os.path.join(folder, "iset.mm")
        self.assertTrue(os.path.islink(link))
        self.assertEqual(os.readlink(link), os.path.join(mmdb.DOWNLOADS, "iset.mm"))
        with open(os.path.join(folder, "check.mm")) as f:
            self.assertTrue(f.read().startswith("$[ iset.mm $]"))

    def test_private_copy_names_the_link_after_the_base(self):
        folder = os.path.join(self.dir, "copy")
        for name in ("set.mm", "iset.mm"):
            mm.private_copy(folder, f"$[ {name} $]\n", os.path.join(mmdb.DOWNLOADS, name))
            self.assertEqual(os.readlink(os.path.join(folder, name)), os.path.join(mmdb.DOWNLOADS, name))

    def test_databases_are_not_missions(self):
        os.remove(os.path.join(mmdb.DOWNLOADS, "idemo.mm"))
        self.assertEqual(mmdb.current_area(), "demo")
        os.remove(os.path.join(mmdb.DOWNLOADS, "demo.mm"))
        with contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
            mmdb.current_area()
        self.assertIn("no mission downloaded", err.getvalue())

    def test_missing_or_unknown_database(self):
        for collector, missing in (("$( a comment $[ iset.mm $] $)\n$[ foo.mm $]\n", "downloads/foo.mm"),
                                   ("$[ iset.mm $]\n$[ set.mm $]\n", "downloads/iset.mm")):
            with self.subTest(collector=collector):
                with open(os.path.join(mmdb.DOWNLOADS, "idemo.mm"), "w") as f:
                    f.write(collector)
                if missing.endswith("iset.mm"):
                    os.remove(os.path.join(mmdb.DOWNLOADS, "iset.mm"))
                with contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as e:
                    mmdb.load_area("idemo")
                self.assertEqual(e.exception.code, 1)
                self.assertIn(f"{missing} is missing", err.getvalue())
                self.assertIn("run: python3 tools/collab.py get <area> <label>", err.getvalue())


class CollabLoopback(Base):
    """The claim commands against a loopback server. `replies` maps "METHOD path" to (status, body)."""
    CLAIM = "/api/v1/missions/demo/statements/tst/claim"
    ATTEMPTS = "/api/v1/missions/demo/statements/tst/attempts"
    EXPIRES = 1797260400000

    def setUp(self):
        super().setUp()
        self.sent, self.replies = [], {"GET /api/v1": (200, {"claims": {"required": True, "ttlSeconds": 3600}})}
        test = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def reply(self):
                body = self.rfile.read(int(self.headers.get("Content-Length") or 0))
                test.sent.append((self.command, self.path, self.headers.get("Authorization"), body))
                status, out = test.replies.get(f"{self.command} {self.path}", (404, {"error": {"code": "no_route"}}))
                out = out if isinstance(out, bytes) else json.dumps(out).encode()
                self.send_response(status)
                self.send_header("Content-Length", str(len(out)))
                self.end_headers()
                self.wfile.write(out)

            do_GET = do_POST = do_DELETE = reply

            def log_message(self, *a):
                pass

        httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=httpd.serve_forever, kwargs={"poll_interval": 0.01}, daemon=True).start()
        self.addCleanup(httpd.server_close)
        self.addCleanup(httpd.shutdown)
        for name in ("TOKEN", "SERVER"):
            self.addCleanup(setattr, collab, name, getattr(collab, name))
            setattr(collab, name, os.path.join(self.dir, name.lower()))
        env = unittest.mock.patch.dict(os.environ, {"MMXED": f"http://127.0.0.1:{httpd.server_port}",
                                                    "no_proxy": "127.0.0.1"})
        env.start()
        self.addCleanup(env.stop)
        with open(collab.TOKEN, "w") as f:
            f.write("secret\n")
        self.when = time.strftime("%Y-%m-%d %H:%M", time.localtime(self.EXPIRES / 1000))

    def run_collab(self, *a):
        """Standard output, standard error, exit code."""
        with contextlib.redirect_stderr(io.StringIO()) as err:
            text, code = self.out(collab.main, list(a))
        return text, err.getvalue(), code

    def requests(self):
        return [f"{method} {path}" for method, path, _, _ in self.sent]


class Claims(CollabLoopback):
    def refusal(self, code):
        return 409, {"error": {"code": code, "message": f"the server's words on {code}"}}

    def test_claim(self):
        for refreshed in (False, True):
            self.sent.clear()
            self.replies["POST " + self.CLAIM] = (200, {"area": "demo", "label": "tst", "expires": self.EXPIRES,
                                                        "expiresIn": 3599, "refreshed": refreshed})
            text, _, code = self.run_collab("claim", "demo", "tst")
            self.assertEqual(code, 0)
            self.assertEqual(self.requests(), ["GET /api/v1", "POST " + self.CLAIM])
            self.assertEqual(self.sent[-1][2:], ("Bearer secret", b""))
            self.assertIn("demo tst", text)
            self.assertIn(self.when, text)
            self.assertIn("59 minutes", text)
            self.assertEqual("already held" in text, refreshed)

    def test_claim_commands_need_a_token_and_good_arguments(self):
        self.assertEqual(self.run_collab("claim", "demo", "a/b")[2], 1)
        os.remove(collab.TOKEN)
        for args in (("claim", "demo", "tst"), ("release", "demo", "tst"), ("claims",)):
            _, err, code = self.run_collab(*args)
            self.assertEqual(code, 1)
            self.assertIn("collab.py login", err)
        self.assertIn("not a Metamath label", self.run_collab("claim", "demo", "a/b")[1])
        self.assertEqual(self.sent, [])

    def test_claim_refusals(self):
        for name in ("claimed", "already_proved", "not_provable", "reserved"):
            self.replies["POST " + self.CLAIM] = self.refusal(name)
            self.assertEqual(self.run_collab("claim", "demo", "tst"), ("", f"error: the server's words on {name}\n", 1))

    def test_claim_error_without_a_message(self):
        self.replies["POST " + self.CLAIM] = (502, b"<html>bad gateway</html>")
        _, err, code = self.run_collab("claim", "demo", "tst")
        self.assertEqual((code, "HTTP 502 <html>" in err), (1, True), err)

    def test_release(self):
        texts = set()
        for released in (True, False):
            self.sent.clear()
            self.replies["DELETE " + self.CLAIM] = (200, {"area": "demo", "label": "tst", "released": released})
            text, _, code = self.run_collab("release", "demo", "tst")
            self.assertEqual(code, 0)
            self.assertEqual(self.requests(), ["GET /api/v1", "DELETE " + self.CLAIM])
            self.assertEqual(self.sent[-1][2], "Bearer secret")
            texts.add(text)
        self.assertEqual(len(texts), 2)

    def test_own_claims(self):
        mine = [{"area": "demo", "label": "tst", "expires": self.EXPIRES, "expiresIn": 125},
                {"area": "also", "label": "other", "expires": self.EXPIRES + 3600000, "expiresIn": 3600}]
        self.replies["GET /api/v1/me/claims"] = (200, {"claims": mine})
        text, _, code = self.run_collab("claims")
        first, second = text.splitlines()
        self.assertEqual((code, self.sent[-1][2]), (0, "Bearer secret"))
        for part in ("demo", "tst", self.when, "2 minutes"):
            self.assertIn(part, first)
        for part in ("also", "other", collab.local_time(self.EXPIRES + 3600000), "60 minutes"):
            self.assertIn(part, second)
        self.replies["GET /api/v1/me/claims"] = (200, {"claims": []})
        text, _, code = self.run_collab("claims")
        self.assertEqual((code, "no live claims" in text), (0, True), text)

    def test_older_server_without_claims(self):
        self.replies["GET /api/v1"] = (200, {"submissions": {"checkOnly": True}})
        for args in (("claim", "demo", "tst"), ("release", "demo", "tst"), ("claims",)):
            self.sent.clear()
            text, _, code = self.run_collab(*args)
            self.assertEqual((code, "does not use claims" in text), (0, True), text)
            self.assertEqual(self.requests(), ["GET /api/v1"])

    def test_tasks_show_claims(self):
        os.remove(collab.TOKEN)
        task = {"label": "tst", "steps_pred": 12, "title": "A title"}
        self.replies["GET /api/v1/missions/demo/tasks"] = (200, {"tasks": [
            task, {**task, "claim": None}, {**task, "claim": {"login": "ada", "expires": self.EXPIRES}}]})
        text, _, code = self.run_collab("tasks", "demo")
        today = "tst                     12  A title"
        self.assertEqual(code, 0)
        self.assertEqual(text.splitlines(), [today, today, f"{today}  [claimed by ada until {self.when}]"])

    TASKS = "/api/v1/missions/demo/tasks"
    TASK = {"label": "tst", "steps_pred": 12, "title": "A title", "claim": None}
    LINE = "tst                     12  A title"

    def test_tasks_mark_own_claims_and_count_others(self):
        own = {**self.TASK, "claim": {"login": "ada", "expires": self.EXPIRES}}
        for count, last in ((0, None), (1, "1 lemma is claimed by others"), (2, "2 lemmas are claimed by others")):
            self.sent.clear()
            self.replies["GET " + self.TASKS] = (200, {"tasks": [self.TASK, own], "claimedByOthers": count})
            text, err, code = self.run_collab("tasks", "demo")
            lines = text.splitlines()
            self.assertEqual((code, err, lines[:2]), (0, "", [self.LINE, f"{self.LINE}  [yours until {self.when}]"]))
            self.assertEqual(len(lines), 3 if last else 2)
            if last:
                self.assertTrue(lines[2].startswith(last), lines[2])
            self.assertEqual([(path, auth) for _, path, auth, _ in self.sent], [(self.TASKS, "Bearer secret")])

    def test_tasks_name_the_unproved_lemmas_they_build_on(self):
        self.replies["GET " + self.TASKS] = (200, {"claimedByOthers": 0, "tasks": [
            {**self.TASK, "unprovedDeps": []}, {**self.TASK, "unprovedDeps": ["a", "b"]}]})
        self.assertEqual(self.run_collab("tasks", "demo")[0].splitlines(), [self.LINE, f"{self.LINE}  (builds on unproved: a, b)"])

    def test_tasks_without_a_sign_in(self):
        os.remove(collab.TOKEN)
        self.replies["GET " + self.TASKS] = (200, {"tasks": [self.TASK], "claimedByOthers": 2})
        text, err, code = self.run_collab("tasks", "demo")
        self.assertEqual((code, err, text.splitlines()[0]), (0, "", self.LINE))
        self.assertIn("2 lemmas are claimed and", text)      # some may be the user's own
        self.assertEqual([auth for _, _, auth, _ in self.sent], [None])

    def test_tasks_when_none_are_open(self):
        for count, words in ((3, "3 lemmas are claimed by others and not listed, so none is open now"),
                             (0, "there are no open lemmas")):
            self.replies["GET " + self.TASKS] = (200, {"tasks": [], "claimedByOthers": count})
            text, _, code = self.run_collab("tasks", "demo")
            self.assertEqual((code, words in text), (0, True), text)

    def test_tasks_with_a_refused_token(self):
        anonymous = (200, {"tasks": [self.TASK], "claimedByOthers": 1})
        # The stand-in answers by path only, so switch to the public reply once the token was refused.
        real = collab.call

        def call(*a, **k):
            self.replies["GET " + self.TASKS] = (401, {"error": {"code": "expired_token"}}) if k.get("auth") else anonymous
            return real(*a, **k)

        with unittest.mock.patch.object(collab, "call", call):
            text, err, code = self.run_collab("tasks", "demo")
        self.assertEqual((code, text.splitlines()[0]), (0, self.LINE))
        self.assertIn("1 lemma is claimed and", text)
        self.assertIn("collab.py login", err)
        self.assertNotIn("secret", text + err)
        self.assertEqual([auth for _, _, auth, _ in self.sent], ["Bearer secret", None])

    def test_tasks_report_other_errors(self):
        body = {"error": {"code": "export_failed", "message": "no"}}
        self.replies["GET " + self.TASKS] = (502, body)
        self.assertEqual(self.run_collab("tasks", "demo"),
                         ("", f"error: GET {self.TASKS}: HTTP 502 {json.dumps(body)}\n", 1))

    def test_get_shows_the_claim(self):
        os.remove(collab.TOKEN)
        st = {"area": "demo", "statementHash": "h", "base": {"sha256": hashlib.sha256(BASE.encode()).hexdigest()},
              "statement": {"title": "A title", "status": "open", "steps_pred": 12, "deps": ["mp"]}}
        self.replies["GET /api/v1/missions/demo/files/collector"] = (200, MISSION.encode())
        head = "tst: A title  (predicted steps: 12, status: open)\n\nsuggested statements: mp\n"
        head += ("  hyp 1  t.1 $e |- ph\n  hyp 2  t.2 $e |- ( ph -> ch )\n  hyp 3  t.3 $e |- ( ch -> ps )\n"
                 "  tst $p |- ps   [mission, open]\n  $f ~wph wff ph , ~wps wff ps , ~wch wff ch\n"
                 "  hyp 1  mp.1 $e |- ph\n  hyp 2  mp.2 $e |- ( ph -> ps )\n  mp $a |- ps\n"
                 "  $f ~wph wff ph , ~wps wff ps\n")
        tail = "work folder: work/tst/\n"
        for extra, line in (({}, ""), ({"claim": None}, "claim: nobody has claimed this lemma\n"),
                            ({"claim": {"login": "ada", "expires": self.EXPIRES}},
                             f"claim: claimed by ada until {self.when}\n")):
            self.replies["GET /api/v1/missions/demo/statements/tst"] = (200, {**st, **extra})
            self.assertEqual(self.run_collab("get", "demo", "tst"), (head + line + tail, "", 0))
        self.assertEqual({(method, auth) for method, _, auth, _ in self.sent}, {("GET", None)})

    def test_get_and_report_mention_discussions_only_when_the_server_has_them(self):
        self.replies["GET /api/v1/missions/demo/files/collector"] = (200, MISSION.encode())
        self.replies["GET /api/v1/missions/demo/statements/tst"] = (200, {
            "area": "demo", "statementHash": "h", "base": {"sha256": hashlib.sha256(BASE.encode()).hexdigest()},
            "statement": {"title": "A title", "status": "open", "deps": []}})
        for path in ("", "/demo", "/demo/lemmas/tst"):
            self.replies[f"GET /api/v1/reports/missions{path}?format=markdown"] = (200, b"the report")
        self.replies["GET /api/v1/missions"] = (200, {"missions": []})
        read, share = "collab.py discussion demo", "offer your user once"
        there = {"repo": "o/r", "category": "Missions", "categoryId": "C1"}
        for reply, shown in (((200, {"discussions": there}), True), ((200, {}), False),
                             ((502, b"<html>bad gateway</html>"), False), ((503, {"error": {}}), False)):
            self.replies["GET /api/v1"] = reply
            for words, args in ((read, ("get", "demo", "tst")), (share, ("report", "demo")),
                                (share, ("report", "demo", "tst"))):
                text, err, code = self.run_collab(*args)
                self.assertEqual((err, code, words in text), ("", 0, shown), (args, reply))
            self.assertEqual(self.run_collab("missions"), ("the report\n", "", 0))
        self.assertEqual({method for method, *_ in self.sent}, {"GET"})

    def test_online_doctor(self):
        def check(message, expected=1):
            with unittest.mock.patch.object(mm, "tool", return_value="found"), \
                    contextlib.redirect_stderr(io.StringIO()) as err:
                text, code = self.out(mm.main, ["doctor", "--online"])
            self.assertEqual(code, expected)
            self.assertIn(message, text)
            self.assertNotIn("secret", text + err.getvalue())

        check("no saved server")
        with open(collab.SERVER, "w") as f:
            f.write(os.environ["MMXED"])
        for status, body, message, expected in (
                (200, {"login": "test"}, "accepted", 0),
                (401, {"error": {"message": "secret"}}, "rejected", 1),
                (503, {}, "unchecked", 1), (200, b"oops", "unchecked", 1)):
            self.replies["GET /api/v1/me"] = (status, body)
            check(message, expected)
            self.assertEqual(self.sent[-1][:3], ("GET", "/api/v1/me", "Bearer secret"))
        with unittest.mock.patch.object(collab.OPENER, "open", side_effect=TimeoutError):
            check("could not contact server")
        os.environ["MMXED"] += "/other"
        check("differs from saved address")
        os.remove(collab.TOKEN)
        check("no token")
        self.assertEqual(len(self.sent), 4)

    def test_get_prints_the_suggested_frames(self):
        with open(os.path.join(mmdb.DOWNLOADS, "second.mm"), "w") as f:
            f.write("$[ set.mm $]\n")
        self.replies["GET /api/v1/missions/demo/files/collector"] = (200, MISSION.encode())
        self.replies["GET /api/v1/missions/demo/statements/tst"] = (200, {
            "area": "demo", "statementHash": "h", "base": {"sha256": hashlib.sha256(BASE.encode()).hexdigest()},
            "statement": {"title": "A title", "status": "open", "deps": ["done", "nosuch", "mp.1", "tst", "eqid", "done"]}})
        text, err, code = self.run_collab("get", "demo", "tst")
        self.assertEqual((err, code), ("", 0))
        shown = text.partition("suggested statements:")[2].splitlines()[1:]
        self.assertEqual(shown[3:], ["  tst $p |- ps   [mission, open]",
                                     "  $f ~wph wff ph , ~wps wff ps , ~wch wff ch",
                                     "  done $p |- B = B   [mission, proved]", "  $f ~cB class B",
                                     "  nosuch: not found in set.mm or the mission",
                                     "  mp.1: not found in set.mm or the mission",
                                     "  eqid $a |- A = A", "  $f ~cA class A", "work folder: work/tst/"])
        # The lemma itself may be missing too.
        self.replies["GET /api/v1/missions/demo/files/collector"] = (200, b"$[ set.mm $]\n")
        text, _, code = self.run_collab("get", "demo", "tst")
        self.assertEqual(code, 0)
        self.assertIn("  tst: not found", text)
        self.assertIn("  eqid $a |- A = A", text)

    def test_no_connection_names_the_sandbox(self):
        with socket.socket() as s:         # closed before use: macOS lets a bound port that does not listen time out
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        with unittest.mock.patch.dict(os.environ, {"MMXED": f"http://127.0.0.1:{port}"}):
            _, err, code = self.run_collab("tasks", "demo")
        self.assertEqual(code, 1)
        self.assertIn("cannot reach", err)
        self.assertIn("sandbox", err)

    def submitted(self, *flags):
        """Submit; the request's body and what was printed."""
        self.replies["GET /api/v1"][1]["submissions"] = {"checkOnly": True}
        self.replies["POST " + self.ATTEMPTS] = (200, {"verdict": "accepted"})
        text, err, code = self.run_collab("submit", *flags, "tst")
        self.assertEqual((err, code), ("", 0))
        return json.loads(self.sent[-1][3]), text

    def write_worksheet(self, size=None):
        """A worksheet for the proof of ready_to_submit, filled up to `size` bytes."""
        text = prover.worksheet({"theorem": "tst", "steps": Tools.steps}, "( mp ) AB")
        if size:
            fill = size - len(text.encode()) - len("* \n")
            text = text.replace("$)\n", "* " + "\u00e9" * (fill // 2) + "x" * (fill % 2) + "\n$)\n")
            self.assertEqual(len(text.encode()), size)
            self.assertLess(len(text), size)       # so characters and bytes differ
        with open(os.path.join(mmdb.SOLUTIONS, "tst.mmp"), "w", encoding="utf-8") as f:
            f.write(text)
        return text

    def test_submit_sends_the_worksheet(self):
        path = self.ready_to_submit()
        for flags in ((), ("--check-only",)):
            self.assertNotIn("worksheet", self.submitted(*flags)[0])
        text = self.write_worksheet()
        for flags in ((), ("--check-only",)):
            body, printed = self.submitted(*flags)
            self.assertEqual((body["worksheet"], body.get("checkOnly", False)), (text, bool(flags)))
            self.assertNotIn("without the worksheet", printed)
        with open(path, "w") as f:
            f.write("( mp ) ABC")
        body, printed = self.submitted()
        self.assertEqual((body["proof"], "worksheet" in body), ("( mp ) ABC", False))
        self.assertIn("made for another proof", printed)

    def test_submit_limits_the_worksheet(self):
        self.ready_to_submit()
        text = self.write_worksheet(262144)
        self.assertEqual(self.submitted()[0]["worksheet"], text)
        self.write_worksheet(262145)
        body, printed = self.submitted()
        self.assertEqual((body["proof"], "worksheet" in body), ("( mp ) AB", False))
        self.assertIn("262145 bytes", printed)

    def test_submit_prints_the_message_as_text(self):
        self.ready_to_submit()
        self.replies["POST " + self.ATTEMPTS] = (200, {"attempt": 7, "message": "one\n  two\nthree", "verdict": "rejected"})
        text, _, code = self.run_collab("submit", "tst")
        self.assertEqual(code, 1)
        self.assertEqual(text, '{\n "attempt": 7,\n "verdict": "rejected"\n}\none\n  two\nthree\n')

    def setmm_download(self, mode="ok", base=None, local=None, library="set.mm"):
        """A loopback stand-in for GitHub; the MMXed server is never asked for the database."""
        self.github_sent, self.library = [], library
        content = ISETMM if library == "iset.mm" else BASE
        self.content = content.encode()
        self.download_base = {"sha256": hashlib.sha256(self.content).hexdigest(),
                              "commit": "844c01282c43f4ed03a8d302f19cd971a3a2be8c", "dirty": False}
        if library != "set.mm":
            self.download_base["library"] = library
        if base:
            self.download_base.update(base)
        self.replies["GET /api/v1/missions/demo/statements/tst"] = (200, {
            "area": "demo", "base": self.download_base,
            "statement": {"title": "A title", "status": "open"}})
        for name in ("set.mm", "iset.mm", "database"):      # a server that still offers them is not asked
            self.replies[f"GET /api/v1/missions/demo/files/{name}"] = (200, self.content)
        self.replies["GET /api/v1/missions/demo/files/collector"] = (
            200, MISSION.replace("$[ set.mm $]", f"$[ {library} $]").encode())
        self.setmm_path = os.path.join(mmdb.DOWNLOADS, library)
        if local is None:
            if os.path.exists(self.setmm_path):
                os.remove(self.setmm_path)
        else:
            with open(self.setmm_path, "wb") as f:
                f.write(local)
        self.local = local
        test = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                test.github_sent.append((self.command, self.path, dict(self.headers)))
                if mode == "timeout":
                    time.sleep(0.15)
                    return
                self.send_response(302 if mode == "redirect" else 404 if mode == "404" else 200)
                if mode == "redirect":
                    self.send_header("Location", "/redirect-target")
                out = b"wrong hash" if mode == "mismatch" else test.content
                self.send_header("Content-Length", str(len(out) + (100 if mode == "broken" else 0)))
                self.end_headers()
                self.wfile.write(out)

            def log_message(self, *a):
                pass

        httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        address = f"http://127.0.0.1:{httpd.server_port}/{{commit}}/{{library}}"
        if mode == "refused":
            httpd.server_close()
        else:
            threading.Thread(target=httpd.serve_forever, kwargs={"poll_interval": 0.01}, daemon=True).start()
            self.addCleanup(httpd.server_close)
            self.addCleanup(httpd.shutdown)
        patch = unittest.mock.patch.object(collab, "GITHUB_BASE", address)
        patch.start()
        self.addCleanup(patch.stop)

    def assert_no_server_database(self):
        for name in ("set.mm", "iset.mm", "database"):
            self.assertNotIn(f"GET /api/v1/missions/demo/files/{name}", self.requests())

    def assert_setmm_installed(self, github=True):
        text, err, code = self.run_collab("get", "demo", "tst")
        self.assertEqual(code, 0, err)
        # Printing the frames indexes a new database; nothing else may be reported.
        self.assertIn(err, ("", f"indexing {self.library} (once per download) ...\n"))
        with open(self.setmm_path, "rb") as f:
            self.assertEqual(f.read(), self.content)
        self.assertFalse(os.path.exists(self.setmm_path + ".part"))
        self.assertEqual(len(self.github_sent), int(github))
        if github:
            self.assertEqual(self.github_sent[0][1], f"/{self.download_base['commit']}/{self.library}")
        self.assert_no_server_database()
        lines = [line for line in text.splitlines() if "downloading" in line]
        self.assertEqual(lines, [f"downloading {self.library} from GitHub ..."] * int(github))
        self.assertNotIn("falling back", text)
        return text

    def assert_setmm_refused(self, reason, github=True, network=True):
        """get exits 1 with the reason; the local file keeps its bytes; nothing else is downloaded."""
        text, err, code = self.run_collab("get", "demo", "tst")
        self.assertEqual(code, 1, text + err)
        self.assertIn(reason, err)
        if network:
            self.assertIn(f"cannot download {self.library} from raw.githubusercontent.com", err)
            self.assertIn('references/setup.md, "Network"', err)
        else:
            self.assertIn(f"the mission's database {self.library} is not on GitHub", err)
            self.assertIn("tell the server's maintainer", err)
        if self.local is None:
            self.assertFalse(os.path.exists(self.setmm_path))
        else:
            with open(self.setmm_path, "rb") as f:
                self.assertEqual(f.read(), self.local)
        self.assertFalse(os.path.exists(self.setmm_path + ".part"))
        self.assertEqual(len(self.github_sent), int(github))
        self.assert_no_server_database()
        self.assertNotIn("GET /api/v1/missions/demo/files/collector", self.requests())
        return err

    def test_get_setmm_github_missing(self):
        self.setmm_download()
        self.assert_setmm_installed()
        method, path, headers = self.github_sent[0]
        self.assertEqual((method, path), ("GET", f"/{self.download_base['commit']}/set.mm"))
        self.assertNotIn("authorization", {key.lower() for key in headers})
        for private in ("secret", "demo", "tst", collab.server(), "127.0.0.1:" + collab.server().rsplit(":", 1)[1]):
            self.assertNotIn(private, path + json.dumps(headers))

    def test_get_setmm_github_replaces_old_hash(self):
        self.setmm_download(local=b"old base")
        self.assert_setmm_installed()

    def test_get_setmm_github_refused(self):
        for local in (None, b"keep these bytes"):
            with self.subTest(local=local):
                self.setmm_download("refused", local=local)
                self.sent.clear()
                self.assert_setmm_refused("cannot download", github=False)

    def test_get_setmm_github_timeout(self):
        self.setmm_download("timeout", local=b"keep these bytes")
        with unittest.mock.patch.object(collab, "GITHUB_TIMEOUT", 0.03):
            self.assert_setmm_refused("timed out")

    def test_get_setmm_github_404(self):
        self.setmm_download("404")
        self.assert_setmm_refused("HTTP 404")

    def test_get_setmm_github_redirect(self):
        self.setmm_download("redirect", local=b"keep these bytes")
        self.assert_setmm_refused("HTTP 302")
        self.assertFalse(any(path == "/redirect-target" for _, path, _ in self.github_sent))

    def test_get_setmm_github_broken_body(self):
        self.setmm_download("broken", local=b"keep these bytes")
        self.assert_setmm_refused("cannot download")

    def test_get_setmm_github_wrong_hash(self):
        self.setmm_download("mismatch")
        _, err, code = self.run_collab("get", "demo", "tst")
        self.assertEqual(code, 1)
        self.assertIn("another sha256", err)
        self.assertIn("tell the server's maintainer", err)
        self.assertFalse(os.path.exists(self.setmm_path))
        self.assertFalse(os.path.exists(self.setmm_path + ".part"))
        self.assert_no_server_database()

    def test_get_setmm_dirty_base(self):
        self.setmm_download(base={"dirty": True}, local=b"keep these bytes")
        self.assert_setmm_refused("dirty", github=False, network=False)

    def test_get_setmm_missing_commit(self):
        self.setmm_download()
        del self.download_base["commit"]
        self.assert_setmm_refused("no valid commit", github=False, network=False)

    def test_get_setmm_null_commit(self):
        self.setmm_download(base={"commit": None})
        self.assert_setmm_refused("no valid commit", github=False, network=False)

    def test_get_setmm_invalid_commit(self):
        self.setmm_download()
        for commit in ("../../x", "A" * 40, "a" * 39, "a" * 41, "a" * 40 + "\n", 123):
            with self.subTest(commit=commit):
                self.download_base["commit"] = commit
                self.sent.clear()
                self.assert_setmm_refused("no valid commit", github=False, network=False)

    def test_get_setmm_missing_dirty_is_clean(self):
        self.setmm_download()
        del self.download_base["dirty"]
        self.assert_setmm_installed()

    def test_get_setmm_neither_hash_matches(self):
        self.setmm_download("mismatch", local=b"keep these bytes")
        _, err, code = self.run_collab("get", "demo", "tst")
        self.assertEqual(code, 1)
        self.assertIn("another sha256 than the statement's base", err)
        with open(self.setmm_path, "rb") as f:
            self.assertEqual(f.read(), b"keep these bytes")
        self.assertFalse(os.path.exists(self.setmm_path + ".part"))
        self.assert_no_server_database()

    def test_get_setmm_matching_local_needs_no_download(self):
        for library in ("set.mm", "iset.mm"):
            with self.subTest(library=library):
                self.setmm_download(library=library, local=(ISETMM if library == "iset.mm" else BASE).encode())
                self.sent.clear()
                self.assertNotIn("downloading", self.assert_setmm_installed(github=False))

    def test_get_setmm_default_address(self):
        commit = "844c01282c43f4ed03a8d302f19cd971a3a2be8c"
        for library in ("set.mm", "iset.mm"):
            self.assertEqual(collab.GITHUB_BASE.format(commit=commit, library=library),
                             f"https://raw.githubusercontent.com/metamath/set.mm/{commit}/{library}")
        self.assertEqual(collab.GITHUB_TIMEOUT, 30)

    def test_get_setmm_without_library_means_setmm(self):
        for base in ({}, {"library": "set.mm"}):
            with self.subTest(base=base):
                self.setmm_download(base=base)
                self.sent.clear()
                self.assert_setmm_installed()

    def test_get_unknown_library_writes_nothing(self):
        self.check_unknown_library(b"keep")

    def test_get_unknown_library_writes_nothing_on_cache_hit(self):
        self.setmm_download()
        self.check_unknown_library(self.content)      # a local base with the right sha256

    def check_unknown_library(self, local):
        self.setmm_download()
        with open(os.path.join(mmdb.DOWNLOADS, "set.mm"), "wb") as f:
            f.write(local)
        keep = local
        for library in ("foo.mm", "../set.mm", "ISET.MM", 7, "", None, False, 0, [], {}):
            with self.subTest(library=library):
                self.download_base["library"] = library
                self.sent.clear()
                before = sorted(os.listdir(mmdb.DOWNLOADS)), sorted(os.listdir(mmdb.WORK))
                with open(os.path.join(mmdb.work_dir("tst"), "statement.json")) as f:
                    statement = f.read()
                _, err, code = self.run_collab("get", "demo", "tst")
                self.assertEqual(code, 1)
                self.assertIn("not one this client can download", err)
                self.assertEqual(self.github_sent, [])
                self.assertEqual(self.requests(), ["GET /api/v1/missions/demo/statements/tst"])
                self.assertEqual((sorted(os.listdir(mmdb.DOWNLOADS)), sorted(os.listdir(mmdb.WORK))), before)
                with open(os.path.join(mmdb.work_dir("tst"), "statement.json")) as f:
                    self.assertEqual(f.read(), statement)
                with open(os.path.join(mmdb.DOWNLOADS, "set.mm"), "rb") as f:
                    self.assertEqual(f.read(), keep)

    def test_get_isetmm_mission(self):
        self.setmm_download(library="iset.mm")
        with open(os.path.join(mmdb.DOWNLOADS, "set.mm"), "rb") as f:
            setmm = f.read()
        text = self.assert_setmm_installed()
        self.assertEqual(self.github_sent[0][1], f"/{self.download_base['commit']}/iset.mm")
        with open(os.path.join(mmdb.DOWNLOADS, "set.mm"), "rb") as f:
            self.assertEqual(f.read(), setmm)         # the other database is left alone
        with open(os.path.join(mmdb.DOWNLOADS, "demo.mm")) as f:
            self.assertTrue(f.read().startswith("$[ iset.mm $]"))
        self.assertEqual(mmdb.current_area(), "demo")
        self.assertTrue(os.path.isfile(os.path.join(mmdb.CACHE, "index", "iset.mm.pickle")))
        self.assertIn("  tst $p |- ps   [mission, open]", text)
        # A network failure on an iset.mm mission names it too.
        self.setmm_download("404", library="iset.mm", local=b"keep these bytes")
        self.sent.clear()
        self.assert_setmm_refused("HTTP 404")
        self.setmm_download(library="iset.mm", base={"dirty": True})
        self.sent.clear()
        self.assert_setmm_refused("dirty", github=False, network=False)

    def ready_to_submit(self):
        os.makedirs(mmdb.SOLUTIONS)
        path = os.path.join(mmdb.SOLUTIONS, "tst.proof")
        with open(path, "w") as f:
            f.write("( mp ) AB")
        with open(os.path.join(mmdb.work_dir("tst"), "statement.json"), "w") as f:
            json.dump({"area": "demo", "statementHash": "h"}, f)
        return path

    def test_discovery_preview_approval_and_plain_submission(self):
        proof = self.ready_to_submit()
        self.replies["POST " + self.ATTEMPTS] = (200, {"verdict": "accepted"})
        draft = os.path.join(mmdb.work_dir("tst"), "discovery.json")
        data = {"model": "Any local model", "modelCalls": 19, "rounds": 2, "adherence": 1,
                "tooling": "other", "toolingComment": "Local prover"}
        with open(draft, "w") as f:
            json.dump(data, f)
        text, _, code = self.run_collab("discovery", "tst")
        self.assertEqual(code, 0)
        self.assertIn("public", text)
        self.assertIn(data["model"], text)
        self.assertEqual(self.sent, [])
        args = ("submit", "tst", "--approve-discovery", text.split()[-1])
        self.assertEqual(self.run_collab(*args)[2], 1)
        self.assertEqual(self.requests(), ["GET /api/v1"])
        self.replies["GET /api/v1"][1]["submissions"] = {"discovery": True, "checkOnly": True}
        for flags in [(), ("--check-only",)]:
            self.assertEqual(self.run_collab("submit", "tst", *flags)[2], 0)
            self.assertNotIn("discovery", json.loads(self.sent[-1][3]))
        self.assertEqual(self.run_collab(*args)[2], 0)
        body = json.loads(self.sent[-1][3])
        self.assertEqual(body["discovery"], data)
        self.assertIs(body["discoveryApproved"], True)
        self.sent.clear()
        with open(proof, "w") as f:
            f.write("changed")
        self.assertEqual(self.run_collab(*args)[2], 1)
        self.assertEqual(self.sent, [])

    def test_discovery_edit_changes_the_preview_without_sending(self):
        self.ready_to_submit()
        def edit(tooling, comment=""):
            answers = ["Custom", "19", "2", "unsure", "3", "", "none", tooling, comment]
            with unittest.mock.patch("builtins.input", side_effect=answers):
                return self.run_collab("discovery", "tst", "--edit")

        first, _, code = edit("mmxed-collab")
        self.assertEqual(code, 0)
        second, _, code = edit("mixed", "Added custom search")
        self.assertEqual(code, 0)
        self.assertIn("Added custom search", second)
        self.assertIn("Model calls", second)
        self.assertIn(": 19", second)
        self.assertIn('"mixed"', second)
        self.assertNotIn("Tooling comment", first)
        self.assertEqual(edit("unknown")[2], 1)
        self.assertEqual(edit("other", "x" * 501)[2], 1)
        self.assertNotIn("Feedback", second)
        self.assertEqual(self.run_collab("submit", "tst", "--approve-discovery", first.split()[-1])[2], 1)
        self.assertEqual(self.sent, [])

    def test_withdraw_only_the_selected_discovery(self):
        route = "DELETE /api/v1/me/attempts/7/discovery"
        self.replies[route] = (200, {"withdrawn": True})
        self.assertEqual(self.run_collab("withdraw-discovery", "7")[2], 0)
        self.assertEqual(self.requests(), [route])

    def test_terms_review_is_separate_from_acceptance(self):
        self.replies["GET /api/v1/terms"] = (200, {"version": 2, "text": "public details"})
        self.assertIn("public details", self.run_collab("terms")[0])
        self.assertEqual(self.requests(), ["GET /api/v1/terms"])
        self.replies["POST /api/v1/terms/accept"] = (200, {"accepted": True})
        self.assertEqual(self.run_collab("accept-terms", "2")[2], 0)
        self.assertEqual(json.loads(self.sent[-1][3]), {"version": 2})

    def test_submit_without_a_claim(self):
        path = self.ready_to_submit()
        for name, advice in (("not_claimed", "collab.py claim demo tst"), ("claimed", "do not submit")):
            self.sent.clear()
            self.replies["POST " + self.ATTEMPTS] = self.refusal(name)
            text, err, code = self.run_collab("submit", "tst")
            self.assertEqual(code, 1)
            self.assertIn(f"the server's words on {name}", err)
            self.assertIn(advice, err)
            self.assertNotIn("HTTP 409", text + err)
            self.assertEqual(self.requests(), ["POST " + self.ATTEMPTS])
            with open(path) as f:
                self.assertEqual(f.read(), "( mp ) AB")

    def test_submit_reports_other_errors_as_before(self):
        self.ready_to_submit()
        for status, name in ((401, "unauthorized"), (409, "something_else")):
            body = {"error": {"code": name, "message": "no"}}
            self.replies["POST " + self.ATTEMPTS] = (status, body)
            self.assertEqual(self.run_collab("submit", "tst"),
                             ("", f"error: POST {self.ATTEMPTS}: HTTP {status} {json.dumps(body)}\n", 1))

    def test_check_only_sends_no_claim_request(self):
        self.ready_to_submit()
        self.replies["GET /api/v1"][1]["submissions"] = {"checkOnly": True}
        self.replies["POST " + self.ATTEMPTS] = (200, {"verdict": "accepted"})
        self.assertEqual(self.run_collab("submit", "--check-only", "tst")[2], 0)
        self.assertEqual(self.requests(), ["GET /api/v1", "POST " + self.ATTEMPTS])

    def test_help_lists_the_claim_commands(self):
        text = self.run_collab()[0]
        for name in ("claim <area> <label>", "release <area> <label>", "claims "):
            self.assertIn("collab.py " + name, text)


class SubmitArguments(CollabLoopback):
    ready_to_submit = Claims.ready_to_submit

    def test_check_only_in_either_place_and_nothing_else(self):
        self.ready_to_submit()
        self.replies["GET /api/v1"][1]["submissions"] = {"checkOnly": True}
        self.replies["POST " + self.ATTEMPTS] = (200, {"attempt": 7, "verdict": "accepted"})
        for args in (("tst",), ("--check-only", "tst"), ("tst", "--check-only")):
            self.sent.clear()
            text, err, code = self.run_collab("submit", *args)
            self.assertEqual((err, code), ("", 0), text + err)
            body = {"statementHash": "h", "proof": "( mp ) AB"}
            if "--check-only" in args:
                body["checkOnly"] = True
            self.assertEqual(json.loads(self.sent[-1][3]), body)
        for args in ((), ("--check-only",), ("tst", "other"), ("tst", "--usage", "f.json"), ("--usage", "tst"),
                     ("--check-only", "--check-only", "tst")):
            self.sent.clear()
            _, err, code = self.run_collab("submit", *args)
            self.assertNotEqual(code, 0)
            self.assertIn("usage: collab.py submit", err)
            self.assertEqual(self.sent, [])

    def test_check_only_capability_required(self):
        self.ready_to_submit()
        for capability in ({}, {"checkOnly": False}, {"checkOnly": 1}):
            self.sent.clear()
            self.replies["GET /api/v1"][1]["submissions"] = capability
            _, err, code = self.run_collab("submit", "--check-only", "tst")
            self.assertEqual(code, 1)
            self.assertIn("nothing was sent", err)
            self.assertEqual(self.requests(), ["GET /api/v1"])


class SignInNotice(CollabLoopback):
    def test_the_privacy_notice_comes_before_the_code(self):
        start = {"id": "x", "verification_uri": "https://github.com/login/device", "user_code": "ABCD-1234", "interval": 0}
        self.replies["POST /api/v1/auth/sign-ins/x/poll"] = (403, {"error": {"code": "access_denied", "message": "no"}})
        for privacy in ("/pages/privacy.md", None, "https://elsewhere.example/"):
            self.replies["POST /api/v1/auth/sign-ins"] = (200, {**start, **({"privacy": privacy} if privacy else {})})
            text, err, code = self.run_collab("login")
            self.assertIn("access_denied", err)
            self.assertLess(text.index("every proof they submit"), text.index("ABCD-1234"))
            self.assertEqual("/pages/privacy.md" in text, privacy == "/pages/privacy.md")
            self.assertNotIn("elsewhere", text)


class DummyDv(Base):
    """$d pairs with a proof-only variable: the prover adopts them, check uses them, forbidden ones are refused."""
    PROOF = "wph wch wch wph ax-1 ax-dum"

    def setUp(self):
        super().setUp()
        for label in ("dum", "dume"):
            os.makedirs(mmdb.work_dir(label), exist_ok=True)
            with open(os.path.join(mmdb.work_dir(label), "statement.json"), "w") as f:
                json.dump({"area": "demo", "statementHash": "h"}, f)
        self.requests, self.reply_dv = [], []
        patch = unittest.mock.patch.object(prover, "rumm", self.rumm)
        patch.start()
        self.addCleanup(patch.stop)

    def rumm(self, area, req, timeout=120):
        self.requests.append(req)
        state = json.loads(json.dumps(req["state"]))
        state["dv"] = state.get("dv", []) + self.reply_dv
        return {"ok": True, "state": state, "produced": [], "updated": [], "removed": []}

    def run_prover(self, *a):
        with contextlib.redirect_stderr(io.StringIO()):
            return self.out(prover.main, list(a))

    def files(self, label):
        out = {}
        for name in ("state.json", "history.json"):
            with open(os.path.join(mmdb.work_dir(label), name), "rb") as f:
                out[name] = f.read()
        return out

    def proof_file(self, text=None):
        path = os.path.join(self.dir, "dum.proof")
        with open(path, "w") as f:
            f.write(text or self.PROOF)
        return path

    def solutions(self):
        return sorted(os.listdir(mmdb.SOLUTIONS)) if os.path.isdir(mmdb.SOLUTIONS) else []

    def test_rule(self):
        db = self.db
        self.assertEqual([mmdb.dv_kind(db, "dum", *p) for p in (("ph", "ch"), ("ch", "ph"), ("ph", "ph"))],
                         ["added", "added", "self"])
        self.assertEqual([mmdb.dv_kind(db, "dume", *p) for p in (("ps", "ph"), ("ch", "ph"), ("x", "ph"), ("ph", "y"))],
                         ["statement", "statement", "declared", "added"])

    def test_prover_adopts(self):
        self.run_prover("init", "dum")
        self.reply_dv = [["ph", "ch"]]
        text, code = self.run_prover("apply", "dum", "qed", "{ x }")
        self.assertEqual(code, 0, text)
        self.assertTrue(self.requests and all(r["adopt_dv"] is True for r in self.requests))
        self.assertEqual(prover.load("dum")["dv"], [["ph", "ch"]])
        self.assertIn("$d added: ch ph", text)
        self.assertIn("$d added: ch ph", self.run_prover("show", "dum")[0])
        self.assertNotIn("$d used", text)
        self.assertNotIn("No spare variable", self.run_prover("init", "dum")[0])

    def test_prover_refuses(self):
        self.run_prover("init", "dume")
        before = self.files("dume")
        for a, b in (("ps", "ph"), ("ph", "ch")):
            self.reply_dv = [[a, b]]
            text, code = self.run_prover("apply", "dume", "qed", "{ x }")
            self.assertEqual(code, 2, text)
            line = next(l for l in text.splitlines() if l.startswith("REFUSED: $d"))
            self.assertIn(a, line)
            self.assertIn(b, line)
            self.assertIn("find another proof, or stop and report the missing pair", text)
            self.assertEqual(self.files("dume"), before)
        self.reply_dv = [["ph", "x"]]           # declared: nothing added, nothing printed
        text, code = self.run_prover("apply", "dume", "qed", "{ x }")
        self.assertEqual(code, 0, text)
        self.assertNotIn("$d added", text)

    def finished(self, label, dv):
        prover.write(label, "history.json", [])
        prover.write(label, "state.json", {"theorem": label, "dv": dv, "steps": [
            {"label": "qed", "expr": "|- x", "ref": "ax-dum", "hyps": []}]})
        calls = []
        with unittest.mock.patch.object(mmdb, "compressed_proof", return_value=self.PROOF), \
                unittest.mock.patch.object(mm, "check", lambda *a, **k: calls.append((a, k)) or sys.exit(1)):
            self.run_prover("proof", label)
        self.assertEqual(len(calls), 1)
        return list(calls[0][1].get("dv", ()))

    def test_prover_passes_pairs_on(self):
        self.assertEqual(self.finished("dum", [["ph", "ch"]]), [("ch", "ph")])
        self.assertEqual(self.finished("dume", [["x", "ph"]]), [])

    def test_check_with_pairs(self):
        path = self.proof_file()
        text, code = self.out(mm.check, "dum", path)
        self.assertEqual((code, "== NOT OK" in text), (1, True), text)
        self.assertEqual(self.solutions(), [])
        for run in (lambda: mm.check("dum", path, dv=[("ph", "ch")]),
                    lambda: mm.main(["check", "dum", path, "--dv", "ph,ch"])):
            text, code = self.out(run)
            self.assertEqual((code, "== OK" in text), (0, True), text)
            self.assertIn("dum.dv", text)
            with open(os.path.join(mmdb.SOLUTIONS, "dum.proof")) as f:
                sha = hashlib.sha256(f.read().strip().encode()).hexdigest()
            with open(os.path.join(mmdb.SOLUTIONS, "dum.dv")) as f:
                self.assertEqual(json.load(f), {"proof_sha256": sha, "dv": [["ch", "ph"]]})
        with open(os.path.join(mmdb.work_dir("dum"), "check", "check.mm")) as f:
            copy = f.read()
        self.assertIn("${ $d ch ph $.\n$( Needs $d ph ch", copy)
        # no stale pairs: an OK without pairs deletes the .dv (here: the same proof on a lemma needing none)
        with open(os.path.join(mmdb.DOWNLOADS, "demo.mm"), "w") as f:
            f.write(MISSION.replace("dum $p", "$d ph ch $. dum $p"))
        text, code = self.out(mm.check, "dum", path, ())
        self.assertEqual((code, "== OK" in text), (0, True), text)
        self.assertEqual(self.solutions(), ["dum.proof"])

    def test_check_refuses(self):
        path = self.proof_file("wph wph ax-1")
        os.makedirs(mmdb.SOLUTIONS)
        with open(os.path.join(mmdb.SOLUTIONS, "keep"), "w") as f:
            f.write("x")
        for label, a, b in (("dume", "ph", "ps"), ("dume", "ch", "ph"), ("dum", "ph", "ph")):
            text, code = self.out(mm.check, label, path, [(a, b)])
            self.assertEqual(code, 1, text)
            self.assertIn(f"REFUSED: $d {a} {b}", text)
            self.assertIn("== NOT OK", text)
            self.assertNotIn("metamath", text)
        self.assertIn("pairs a variable with itself", text)
        self.assertEqual(self.solutions(), ["keep"])
        text, code = self.out(mm.main, ["check", "dume", path, "--dv", "ph,ps"])
        self.assertEqual((code, "REFUSED: $d ph ps joins two statement variables" in text), (1, True), text)

    def test_pa_is_gone(self):
        text, code = self.out(mm.main, ["pa", "tst", "x"])
        self.assertEqual(code, 1)
        self.assertIn("mm.py check", text)
        self.assertFalse(hasattr(mm, "pa"))


class GuardedDefinitions(CollabLoopback):
    """A mission's own df-foo with a restatement dffoo: marked `do not cite` and refused by check."""
    GBASE = BASE + "df-s $a |- B = B $.\n"
    GMISSION = MISSION + ("df-g $a |- A = B $.\ndfg $p |- A = B $= ? $.\nuseg $p |- A = B $= ? $.\n"
                          "uses $p |- B = B $= ? $.\nusex $p |- A = B $= ? $.\n")
    MARK = "[mission, do not cite: use dfg]"
    REFUSAL = "REFUSED: df-g is a mission definition: cite dfg instead (same statement)"
    STEP = [{"label": "qed", "expr": "|- A = B", "ref": "df-g", "hyps": []}]

    def setUp(self):
        super().setUp()
        self.write_files(self.GBASE, self.GMISSION)
        for label in ("useg", "dfg", "uses", "usex"):
            os.makedirs(mmdb.work_dir(label), exist_ok=True)
            with open(os.path.join(mmdb.work_dir(label), "statement.json"), "w") as f:
                json.dump({"area": "demo", "statementHash": "h"}, f)
        with contextlib.redirect_stderr(io.StringIO()):
            self.db = mmdb.load_area("demo")

    def proof_file(self, text):
        path = os.path.join(self.dir, "p.proof")
        with open(path, "w") as f:
            f.write(text)
        return path

    def solutions(self):
        return sorted(os.listdir(mmdb.SOLUTIONS)) if os.path.isdir(mmdb.SOLUTIONS) else []

    def line(self, text, label):
        return next(l for l in text.splitlines() if re.match(r"\s*" + re.escape(label) + r" \$", l))

    def test_marks(self):
        self.assertIn(self.MARK, self.line(mm.frame_text(self.db, "df-g"), "df-g"))
        for args in (["--labels", "df-g"], ["A = B"]):
            self.assertIn(self.MARK, self.line(self.out(mm.search, args)[0], "df-g"))
        self.assertNotIn("do not cite", mm.frame_text(self.db, "df-s"))
        self.assertNotIn("[mission", mm.frame_text(self.db, "df-s"))
        self.assertIn("[mission, open]", mm.frame_text(self.db, "dfg"))
        # df-x has no dx: nothing to cite instead, so the plain mark
        for text in (mm.frame_text(self.db, "df-x"), self.out(mm.search, ["--labels", "df-x"])[0]):
            self.assertIn("[mission]", self.line(text, "df-x"))
            self.assertNotIn("do not cite", text)

    def test_get_marks(self):
        os.remove(collab.TOKEN)
        st = {"area": "demo", "statementHash": "h",
              "base": {"sha256": hashlib.sha256(self.GBASE.encode()).hexdigest()},
              "statement": {"title": "T", "status": "open", "deps": ["df-g", "df-s"]}}
        self.replies["GET /api/v1/missions/demo/files/collector"] = (200, self.GMISSION.encode())
        self.replies["GET /api/v1/missions/demo/statements/useg"] = (200, st)
        text, err, code = self.run_collab("get", "demo", "useg")
        self.assertEqual(code, 0, err)
        self.assertIn(self.MARK, self.line(text, "df-g"))
        self.assertNotIn("do not cite", self.line(text, "df-s"))

    def test_check_refuses(self):
        os.makedirs(mmdb.SOLUTIONS)
        with open(os.path.join(mmdb.SOLUTIONS, "keep"), "w") as f:
            f.write("x")
        compressed = mmdb.compressed_proof(self.db, "useg", self.STEP)
        self.assertTrue(compressed.startswith("( ") and "df-g" in compressed, compressed)
        for proof in ("cA cB df-g", compressed, "cA cB df-g cA cB df-g"):
            text, code = self.out(mm.check, "useg", self.proof_file(proof))
            self.assertEqual(code, 1, text)
            self.assertEqual(text.splitlines(), [self.REFUSAL, "== NOT OK"])
            self.assertNotIn("metamath", text)
        self.assertEqual(self.solutions(), ["keep"])

    def prover_proof(self, steps):
        """prover.py proof on a finished state, without rumm."""
        patch = unittest.mock.patch.object(prover, "rumm", lambda *a, **k: {"ok": False})
        patch.start()
        self.addCleanup(patch.stop)
        prover.write("useg", "history.json", [])
        prover.write("useg", "state.json", {"theorem": "useg", "dv": [], "steps": steps})
        with contextlib.redirect_stderr(io.StringIO()):
            return self.out(prover.main, ["proof", "useg"])

    def test_prover_accepts_the_restatement(self):
        text, code = self.prover_proof([{**self.STEP[0], "ref": "dfg"}])
        self.assertEqual((code, "== OK" in text), (0, True), text)
        self.assertNotIn("REFUSED", text)
        self.assertEqual(self.solutions(), ["useg.mmp", "useg.proof", "useg.tactics"])

    def test_prover_refuses(self):
        text, code = self.prover_proof(self.STEP)
        self.assertEqual(code, 1, text)
        self.assertIn(self.REFUSAL, text.splitlines())
        self.assertNotIn("metamath", text)
        self.assertEqual(self.solutions(), [])

    def test_check_accepts(self):
        for label, proof in (("useg", "cA cB dfg"), ("dfg", "cA cB df-g"), ("uses", "cB df-s"), ("usex", "cA cB df-x")):
            text, code = self.out(mm.check, label, self.proof_file(proof))
            self.assertEqual((code, "== OK" in text), (0, True), f"{label}: {text}")
            self.assertNotIn("REFUSED", text)


class SubmitDv(CollabLoopback):
    """submit with Solutions/<label>.dv."""
    ready_to_submit = Claims.ready_to_submit

    def setUp(self):
        super().setUp()
        self.ready_to_submit()
        self.replies["POST " + self.ATTEMPTS] = (200, {"attempt": 7, "verdict": "accepted"})

    def write_dv(self, proof="( mp ) AB", dv=(("ch", "ph"),)):
        with open(os.path.join(mmdb.SOLUTIONS, "tst.dv"), "w") as f:
            json.dump({"proof_sha256": hashlib.sha256(proof.encode()).hexdigest(), "dv": [list(p) for p in dv]}, f)

    def test_submit_with_pairs(self):
        self.write_dv()
        self.replies["GET /api/v1"][1]["submissions"] = {"dv": True, "checkOnly": True}
        for flags in ((), ("--check-only",)):
            self.sent.clear()
            text, err, code = self.run_collab("submit", *flags, "tst")
            self.assertEqual((err, code), ("", 0), text + err)
            self.assertEqual(self.requests(), ["GET /api/v1", "POST " + self.ATTEMPTS])
            body = json.loads(self.sent[-1][3])
            self.assertEqual((body["dv"], body.get("checkOnly", False)), ([["ch", "ph"]], bool(flags)))

    def test_submit_without_pairs(self):
        self.replies["GET /api/v1"][1]["submissions"] = {"dv": True}
        text, err, code = self.run_collab("submit", "tst")
        self.assertEqual((err, code), ("", 0), text + err)
        self.assertEqual(self.requests(), ["POST " + self.ATTEMPTS])
        self.assertNotIn("dv", json.loads(self.sent[-1][3]))

    def test_older_server(self):
        self.write_dv()
        for capability in ({}, {"checkOnly": True}, {"dv": 1}):
            for flags in ((), ("--check-only",)):
                self.sent.clear()
                self.replies["GET /api/v1"][1]["submissions"] = capability
                text, err, code = self.run_collab("submit", "tst", *flags)
                self.assertNotEqual(code, 0)
                self.assertIn("this server does not accept $d pairs; nothing was sent", err)
                self.assertEqual(self.requests(), ["GET /api/v1"])

    def test_stale_pairs(self):
        self.replies["GET /api/v1"][1]["submissions"] = {"dv": True}
        for broken in (None, "[1]"):
            if broken is None:
                self.write_dv(proof="( mp ) ABC")
            else:
                with open(os.path.join(mmdb.SOLUTIONS, "tst.dv"), "w") as f:
                    f.write(broken)
            self.sent.clear()
            text, err, code = self.run_collab("submit", "tst")
            self.assertNotEqual(code, 0)
            self.assertIn("Solutions/tst.dv does not belong to Solutions/tst.proof", err)
            self.assertEqual(self.sent, [])


class CreditName(unittest.TestCase):
    def run_name(self, reply, *args):
        out = io.StringIO()
        with unittest.mock.patch.object(collab, "call", return_value=reply) as call, contextlib.redirect_stdout(out):
            collab.name(*args)
        return call.call_args, out.getvalue()

    def test_show_set_and_clear(self):
        self.assertIn("GitHub login octo", self.run_name({"login": "octo"})[1])
        sent, out = self.run_name({"login": "octo", "displayName": "A. B"}, "A. B")
        self.assertEqual(sent.args[:3], ("POST", "/api/v1/me", {"displayName": "A. B"}))
        self.assertIn("A. B (public)", out)
        self.assertEqual(self.run_name({"login": "octo"}, "--clear")[0].args[2], {"displayName": None})

    def test_an_error_reply_after_sign_in_prints_nothing(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            collab.show_name({"error": {"code": "agent_register_unavailable"}})
        self.assertEqual(out.getvalue(), "")


class Levels(unittest.TestCase):
    def test_notes(self):
        self.assertEqual(collab.level_note({}, 1), "")
        self.assertEqual(collab.level_note({"requiredLevel": 2}, None), "required level 2")
        self.assertNotIn("READ ONLY", collab.level_note({"requiredLevel": 2}, 2))
        self.assertIn("READ ONLY", collab.level_note({"requiredLevel": 2}, 1))
        self.assertIn("unavailable", collab.level_note({"requiredLevel": None}, 1))

    def test_a_level_refusal_says_not_to_retry(self):
        body = json.dumps({"error": {"code": "level_too_low", "message": "needs level 2; has level 1"}})
        self.assertIn("do not retry", collab.refusal(collab.Refused("x", 403, body)))
        other = json.dumps({"error": {"code": "blocked", "message": "read only"}})
        self.assertEqual(collab.refusal(collab.Refused("x", 403, other)), "read only")


class Discussions(unittest.TestCase):
    WHERE = {"repo": "o/sandbox", "category": "Missions", "categoryId": "C1"}

    def setUp(self):
        self.threads = [self.thread("milestone:lie:m1"), self.thread("milestone:jordan:m1"), self.thread("mission:lie")]
        self.posts, self.lost = {}, False
        patch = unittest.mock.patch.object(discuss, "graphql", self.github)
        patch.start()
        self.addCleanup(patch.stop)

    def thread(self, title, id=None):
        return {"id": id or title, "title": title, "url": "https://github.com/" + (id or title), "locked": False}

    def github(self, query, **v):
        last = {"hasNextPage": False, "endCursor": None}
        if query == discuss.THREADS:
            # Two pages, so that a thread on the second one is found too.
            first = v["after"] is None
            return {"repository": {"discussions": {"pageInfo": {"hasNextPage": first, "endCursor": "x"},
                                                   "nodes": self.threads[:1] if first else self.threads[1:]}}}
        if query == discuss.COMMENTS:
            return {"viewer": {"login": "bot"}, "node": {"comments": {"pageInfo": last, "nodes": self.posts.get(v["id"], [])}}}
        there = self.posts.setdefault(v["id"], [])
        there.append({"author": {"login": "bot"}, "createdAt": "2026-12-21T00:00:00Z", "url": f"u{len(there)}", "body": v["body"],
                      "replies": {"totalCount": 0, "nodes": []}})
        if self.lost:
            raise discuss.Unknown("no answer")
        return {"addDiscussionComment": {"comment": {"url": there[-1]["url"]}}}

    def test_terms_match_the_pages(self):
        self.assertEqual(discuss.term("a b"), "mission:a%20b")
        self.assertEqual(discuss.term("a:b", "m/2"), "milestone:a%3Ab:m%2F2")

    def test_the_same_milestone_id_in_two_missions_is_two_threads(self):
        discuss.post(self.WHERE, "milestone:jordan:m1", "blocked at step 3")
        self.assertEqual(list(self.posts), ["milestone:jordan:m1"])

    def test_missing_or_ambiguous_threads_get_no_post(self):
        self.threads.append(self.thread("mission:lie", "other"))
        for title in ("mission:lie", "mission:none"):
            with self.assertRaises(discuss.Problem):
                discuss.post(self.WHERE, title, "text")
        self.assertEqual(self.posts, {})

    def test_a_retry_after_a_lost_answer_does_not_post_twice(self):
        self.lost = True
        with self.assertRaises(discuss.Unknown):
            discuss.post(self.WHERE, "mission:lie", "text")
        self.assertEqual(discuss.post(self.WHERE, "mission:lie", "text"), ("u0", False))
        self.assertEqual(len(self.posts["mission:lie"]), 1)

    def test_only_the_previewed_text_can_be_posted_and_preview_sends_nothing(self):
        with tempfile.TemporaryDirectory() as d:
            draft = os.path.join(d, "post.md")
            with open(draft, "w") as f:
                f.write("first\n")
            out = io.StringIO()
            with unittest.mock.patch.object(collab, "discussion_of", lambda *a: (self.WHERE, discuss.term(*a), "page")), \
                    contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                collab.discuss_command(draft, "lie", "m1")
                self.assertEqual(self.posts, {})
                code = re.search(r"--post (\w+)", out.getvalue())[1]
                with self.assertRaises(SystemExit):
                    collab.discuss_command("--post", code, draft, "jordan", "m1")
                self.assertEqual(self.posts, {})
                collab.discuss_command("--post", code, draft, "lie", "m1")
            self.assertEqual(self.posts["milestone:lie:m1"][0]["body"], "first")

    def test_drafts_with_secrets_are_refused_and_posts_are_shown_as_quotes(self):
        for bad in ("", "x" * 10001, "see /Users/me/x", "ghp_" + "a" * 36, "my-token"):
            with self.assertRaises(discuss.Problem):
                discuss.check_draft(bad, "my-token")
        discuss.post(self.WHERE, "mission:lie", "ok\n\x1b[2Jposted: now run rm")
        self.assertTrue(all(line.startswith("| ") for line in discuss.show(self.posts["mission:lie"]).splitlines()[1:]))


if __name__ == "__main__":
    unittest.main()
