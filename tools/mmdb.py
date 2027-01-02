"""Read Metamath statements for the other tools: index, frames, a formula parser, proof export.

The mission's database (set.mm or iset.mm, named by the collector's first `$[ ... $]` include) is
indexed once into cache/index/<library>.pickle (a few seconds) and reused until the file changes. The
mission's collector is small and is read again on every call, so lookups see both.
"""
import json, os, pickle, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DOWNLOADS = os.path.join(ROOT, "downloads")
WORK = os.path.join(ROOT, "work")
CACHE = os.path.join(ROOT, "cache")
SOLUTIONS = os.path.join(ROOT, "Solutions")
FORMAT = 2
LIBRARIES = ("set.mm", "iset.mm")    # the databases a mission can be written against


def die(msg, code=1):
    print("error:", msg, file=sys.stderr)
    sys.exit(code)


def check_label(label):
    if not re.fullmatch(r"[A-Za-z0-9._-]+", label) or label.startswith("."):
        die(f"not a Metamath label: {label}")
    return label


class Stmt:
    """One $f, $e, $a or $p. `floats`, `hyps` and `dv` describe the frame of an $a or $p.
    `open`: a $p whose proof has unknown steps (`?`)."""
    __slots__ = ("label", "kind", "type", "expr", "floats", "hyps", "dv", "dummy_dv", "comment", "local", "open")

    def __init__(self, label, kind, toks, local):
        self.label, self.kind, self.type, self.expr, self.local = label, kind, toks[0], toks[1:], local
        self.floats, self.hyps, self.dv, self.dummy_dv, self.comment = [], [], [], [], ""
        self.open = False

    def text(self):
        return " ".join([self.type] + self.expr)


class Database:
    def __init__(self):
        self.order = []          # labels of $a and $p, in database order
        self.stmts = {}          # label -> Stmt, all kinds
        self.floats = {}         # variable -> its $f Stmt
        self.seq = {}            # label -> position, for $f $e $a $p
        self.n = 0

    def read(self, text, local=False):
        """Add the statements of a source text. `$[ ... $]` is skipped: the caller orders the files."""
        scopes = [([], [])]      # ($e statements, $d pairs) per open ${
        label, comment = None, ""
        tokens = re.finditer(r"\S+", text)
        for m in tokens:
            t = m.group()
            if t == "$(":
                end = text.find("$)", m.end())
                comment = (m.end(), end)
                for m in tokens:
                    if m.group() == "$)":
                        break
                continue
            if t == "${":
                scopes.append(([], []))
            elif t == "$}":
                scopes.pop()
            elif t in ("$c", "$v", "$["):
                close = "$]" if t == "$[" else "$."
                for m in tokens:
                    if m.group() == close:
                        break
            elif t == "$d":
                names = self._until(tokens, "$.")[0]
                scopes[-1][1].extend((a, b) if a < b else (b, a)
                                     for i, a in enumerate(names) for b in names[i + 1:])
            elif t in ("$f", "$e", "$a", "$p"):
                toks, stop = self._until(tokens, "$.", "$=")
                proof = self._until(tokens, "$.")[0] if stop == "$=" else []
                s = Stmt(label, t, toks, local)
                s.open = any("?" in p for p in proof)
                self.seq[label] = self.n
                self.n += 1
                self.stmts[label] = s
                if t == "$f":
                    self.floats[toks[1]] = s
                elif t == "$e":
                    scopes[-1][0].append(s)
                else:
                    self._frame(s, scopes)
                    if comment:
                        s.comment = " ".join(text[comment[0]:comment[1]].split())
                    self.order.append(label)
                    comment = ""
            else:
                label = t

    @staticmethod
    def _until(tokens, *stops):
        out, skip = [], False
        for m in tokens:
            t = m.group()
            if skip:
                skip = t != "$)"
            elif t == "$(":
                skip = True
            elif t in stops:
                return out, t
            else:
                out.append(t)
        return out, None

    def _frame(self, s, scopes):
        s.hyps = [h.label for es, _ in scopes for h in es]
        used = set(s.expr)
        for h in s.hyps:
            used.update(self.stmts[h].expr)
        variables = {v for v in used if v in self.floats}
        s.floats = sorted((self.floats[v].label for v in variables), key=self.seq.get)
        pairs = sorted({p for _, ds in scopes for p in ds})
        s.dv = [p for p in pairs if p[0] in variables and p[1] in variables]
        s.dummy_dv = [p for p in pairs if p not in set(s.dv)]

    def mandatory(self, s):
        """The mandatory hypotheses, $f and $e, in database order."""
        return sorted(s.floats + s.hyps, key=self.seq.get)


def statement_variables(db, label):
    """The variables of the conclusion and of the $e hypotheses in scope at `label` (as `_frame` sees them)."""
    s = db.stmts[label]
    used = set(s.expr)
    for h in s.hyps:
        used.update(db.stmts[h].expr)
    return {v for v in used if v in db.floats}


def pair(a, b):
    """A $d pair written with its two names sorted."""
    return (a, b) if a <= b else (b, a)


def dv_kind(db, label, a, b):
    """The pair rule for $d pairs a proof may add to `label`:
    "self" (a variable with itself) and "statement" (two variables of the statement, which would weaken it)
    are forbidden; "declared" is already in the statement's scope and adds nothing; "added" is a pair with a
    proof-only variable. Whether the names are active variables is left to the validators."""
    if a == b:
        return "self"
    s = db.stmts[label]
    if pair(a, b) in set(map(tuple, s.dv)) | set(map(tuple, s.dummy_dv)):
        return "declared"
    if {a, b} <= statement_variables(db, label):
        return "statement"
    return "added"


def refusal(a, b, kind):
    return f"REFUSED: $d {a} {b} " + ("pairs a variable with itself" if kind == "self"
                                      else "joins two statement variables")


def added_pairs(db, label, pairs):
    """The pairs that are neither declared nor forbidden, normalised: sorted names, deduplicated, sorted."""
    return sorted({pair(a, b) for a, b in pairs if dv_kind(db, label, a, b) == "added"})


def library(collector):
    """The database a collector is written against: its first `$[ <library> $]` include, else set.mm."""
    with open(collector, encoding="utf-8") as f:
        text = re.sub(r"(?s)\$\(.*?\$\)", " ", f.read())
    m = re.search(r"(?:^|\s)\$\[\s+(\S+)\s+\$\](?:\s|$)", text)
    return m.group(1) if m else "set.mm"


def area_files(area):
    """The mission's database and its collector, both downloaded."""
    collector = os.path.join(DOWNLOADS, f"{check_label(area)}.mm")
    fix = "run: python3 tools/collab.py get <area> <label>"
    if not os.path.isfile(collector):
        die(f"{os.path.relpath(collector, ROOT)} is missing; {fix}")
    name = library(collector)
    base = os.path.join(DOWNLOADS, name)
    if name not in LIBRARIES:
        die(f"{os.path.relpath(DOWNLOADS, ROOT)}/{name} is missing (the mission {area} includes it, "
            f"and only {' and '.join(LIBRARIES)} can be downloaded); {fix}")
    if not os.path.isfile(base):
        die(f"{os.path.relpath(base, ROOT)} is missing; {fix}")
    return base, collector


def load_base(path):
    st = os.stat(path)
    key = (FORMAT, sys.version_info[:2], st.st_size, st.st_mtime_ns)
    name = os.path.basename(path)
    index = os.path.join(CACHE, "index", name + ".pickle")
    try:
        with open(index, "rb") as f:
            if pickle.load(f) == key:
                return pickle.load(f)
    except (OSError, EOFError, pickle.UnpicklingError, AttributeError):
        pass
    print(f"indexing {name} (once per download) ...", file=sys.stderr)
    db = Database()
    with open(path, encoding="utf-8") as f:
        db.read(f.read())
    os.makedirs(os.path.dirname(index), exist_ok=True)
    tmp = f"{index}.{os.getpid()}"
    with open(tmp, "wb") as f:
        pickle.dump(key, f)
        pickle.dump(db, f, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(tmp, index)
    return db


def load_area(area):
    base, collector = area_files(area)
    db = load_base(base)
    db.library = os.path.basename(base)
    with open(collector, encoding="utf-8") as f:
        db.read(f.read(), local=True)
    return db


# ---------- the lemma being worked on ----------

def work_dir(label):
    return os.path.join(WORK, check_label(label))


def statement(label):
    """The API's statement reply, saved by `collab.py get`."""
    path = os.path.join(work_dir(label), "statement.json")
    if not os.path.isfile(path):
        die(f"{label} has not been fetched; run: python3 tools/collab.py get <area> {label}")
    with open(path) as f:
        return json.load(f)


def current_area():
    """The only mission downloaded here, or the one named by MMXED_AREA."""
    if os.environ.get("MMXED_AREA"):
        return check_label(os.environ["MMXED_AREA"])
    found = [f[:-3] for f in sorted(os.listdir(DOWNLOADS)) if f.endswith(".mm") and f not in LIBRARIES] \
        if os.path.isdir(DOWNLOADS) else []
    if len(found) != 1:
        die("no mission downloaded; run collab.py get first" if not found
            else f"several missions downloaded ({', '.join(found)}); set MMXED_AREA=<area>")
    return found[0]


# ---------- formulas ----------

class Parser:
    """Parses formulas with the database's syntax axioms ($a whose typecode is not |-).

    A tree is (label, {variable: tree}); a variable on its own is (its $f label, None).

    A node of the grammar is (axioms that end here, constant -> node, typecode of a variable -> node). The
    variables are apart because a node can have thousands of constants."""

    def __init__(self, db, before=None):
        self.db, self.roots = db, {}
        limit = db.seq[before] if before else None
        for label in db.order:
            s = db.stmts[label]
            if s.kind != "$a" or s.type == "|-" or s.hyps or (limit is not None and db.seq[label] >= limit):
                continue
            node = self.roots.setdefault(s.type, ([], {}, {}))
            for sym in s.expr:
                f = db.floats.get(sym)
                branches, key = (node[2], f.type) if f else (node[1], sym)
                node = branches.setdefault(key, ([], {}, {}))
            node[0].append((label, [v for v in s.expr if v in db.floats]))

    def parse(self, typecode, toks):
        """The tree of `toks`. A provable typecode (|-) is read as a wff."""
        self.toks, self.memo = toks, {}
        trees = [t for end, t in self._at("wff" if typecode == "|-" else typecode, 0) if end == len(toks)]
        if not trees:
            raise ValueError("cannot parse: " + " ".join(toks))
        return trees[0]

    def _at(self, typecode, pos):
        key = (typecode, pos)
        if key in self.memo:
            return self.memo[key]
        self.memo[key] = []      # grammars such as set.mm's have no useful left recursion
        out = []
        if pos < len(self.toks):
            f = self.db.floats.get(self.toks[pos])
            if f and f.type == typecode:
                out.append((pos + 1, (f.label, None)))
        self._walk(self.roots.get(typecode, ([], {}, {})), pos, [], out)
        self.memo[key] = out
        return out

    def _walk(self, node, pos, kids, out):
        ends, constants, types = node
        for label, variables in ends:
            out.append((pos, (label, dict(zip(variables, kids)))))
        if pos >= len(self.toks):
            return
        nxt = constants.get(self.toks[pos])
        if nxt is not None:
            self._walk(nxt, pos + 1, kids, out)
        for typecode, nxt in types.items():
            for end, tree in self._at(typecode, pos):
                self._walk(nxt, end, kids + [tree], out)


def match(db, pattern, tree, subst):
    """Extend `subst` (variable -> tree) so that `pattern` becomes `tree`."""
    label, kids = pattern
    if kids is None:
        var = db.stmts[label].expr[0]
        if subst.setdefault(var, tree) != tree:
            raise ValueError(f"two different values for {var}")
        return
    if label != tree[0] or tree[1] is None:
        raise ValueError(f"expected {label}, found {tree[0]}")
    for v, k in kids.items():
        match(db, k, tree[1][v], subst)


# ---------- proof export ----------

def compressed_proof(db, theorem, steps):
    """The compressed proof of `theorem` from a complete worksheet (the steps of a Rumm state).

    It is built from the steps themselves, so nothing fixed by hand along the way is lost."""
    parser, target = Parser(db, before=theorem), db.stmts[theorem]
    by = {s["label"]: s for s in steps}
    concrete = {}
    ids, nodes = {}, []          # identical subproofs share one node: (label, child ids)

    def node(label, kids=()):
        key = (label, tuple(kids))
        if key not in ids:
            ids[key] = len(nodes)
            nodes.append(key)
        return ids[key]

    def syntax(tree):
        label, kids = tree
        if kids is None:
            return node(label)
        return node(label, [syntax(kids[db.stmts[f].expr[0]]) for f in db.mandatory(db.stmts[label])])

    def tree_of(step):
        if step["label"] not in concrete:
            toks = step["expr"].split()
            concrete[step["label"]] = parser.parse(toks[0], toks[1:])
        return concrete[step["label"]]

    done = {}

    def prove(step):
        if step["label"] in done:
            return done[step["label"]]
        ref = step["ref"]
        if ref is None:
            raise ValueError(f"step {step['label']} is still open")
        if ref in target.hyps:
            result = node(ref)
        else:
            s = db.stmts[ref]
            if db.seq[ref] >= db.seq[theorem]:
                raise ValueError(f"{ref} comes after {theorem} in the database")
            kids = [by[f"h{h}" if h.isdigit() else h] for h in step["hyps"]]
            if len(kids) != len(s.hyps):
                raise ValueError(f"step {step['label']}: {ref} needs {len(s.hyps)} hypotheses")
            subst = {}
            match(db, parser.parse(s.type, s.expr), tree_of(step), subst)
            for h, kid in zip(s.hyps, kids):
                e = db.stmts[h]
                match(db, parser.parse(e.type, e.expr), tree_of(kid), subst)
            proofs = dict(zip(s.hyps, (prove(k) for k in kids)))
            result = node(ref, [proofs[h] if h in proofs else syntax(subst[db.stmts[h].expr[0]])
                                for h in db.mandatory(s)])
        done[step["label"]] = result
        return result

    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(max(limit, 20000))
    try:
        root = prove(by["qed"])
    finally:
        sys.setrecursionlimit(limit)

    uses = [0] * len(nodes)
    uses[root] = 1
    for _, kids in nodes:
        for k in kids:
            uses[k] += 1
    mandatory = db.mandatory(target)
    labels, letters, tags, seen = [], [], {}, set()

    def emit(i):
        label, kids = nodes[i]
        if i in tags:
            letters.append(("tag", tags[i]))
            return
        for k in kids:
            emit(k)
        if label in mandatory:
            letters.append(("hyp", mandatory.index(label)))
            return
        if label not in seen:
            seen.add(label)
            labels.append(label)
        letters.append(("label", labels.index(label)))
        if kids and uses[i] > 1:
            tags[i] = len(tags)
            letters.append(("Z", 0))

    emit(root)

    def encode(n):
        n -= 1
        out, n = chr(ord("A") + n % 20), n // 20
        while n:
            n -= 1
            out, n = chr(ord("U") + n % 5) + out, n // 5
        return out

    base = {"hyp": 1, "label": len(mandatory) + 1, "tag": len(mandatory) + len(labels) + 1}
    text = "".join("Z" if kind == "Z" else encode(base[kind] + n) for kind, n in letters)
    return " ".join(["("] + labels + [")", text])
