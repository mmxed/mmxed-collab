"""Find the statements whose conclusion covers a formula, for mm.py search --shape.

A variable of a statement stands for any formula of its type, the same one everywhere, as in a proof
step: `( ( A - B ) + B ) = A` covers `( ( C - 1 ) + 1 ) = C`. The variables of the formula looked for
stand for themselves. Only with gap=True, as in a search, can `...` in that formula stand for any
tokens; otherwise it is set.mm's symbol, as in `( 1 ... N )`.
"""
import copy

import mmdb

GAP = "..."
BRACKETS = ("(", ")", ",")
DISCOURAGED = "(New usage is discouraged.)"


class Target:
    """A formula to be covered: its tokens, and where a formula of each type can end in it."""

    def __init__(self, parser, toks, gap=False):
        self.parser = copy.copy(parser)         # the same grammar, with its own tokens and results
        self.parser.toks, self.parser.memo = toks, {}
        self.toks, self.found = toks, {}
        self.gap = GAP if gap else None

    def ends(self, typecode, pos):
        key = (typecode, pos)
        if key not in self.found:
            self.found[key] = sorted({end for end, _ in self.parser._at(typecode, pos)})
        return self.found[key]

    def cover(self, pattern, subst, i=0, j=0, weight=0):
        """Every way to turn `pattern` into the formula: (variable -> tokens, extending `subst`; weight).

        The weight is the number of constants the two share, without brackets: how specific the match is."""
        floats, toks = self.parser.db.floats, self.toks
        while i < len(pattern) and j < len(toks) and toks[j] != self.gap:
            token = pattern[i]
            f = floats.get(token)
            if f is None:
                if token != toks[j]:
                    return
                weight += token not in BRACKETS
                i, j = i + 1, j + 1
            elif token in subst:
                value = subst[token]
                if tuple(toks[j:j + len(value)]) != value:
                    return
                i, j = i + 1, j + len(value)
            else:
                for end in self.ends(f.type, j):
                    yield from self.cover(pattern, {**subst, token: tuple(toks[j:end])}, i + 1, end, weight)
                return
        if j < len(toks) and toks[j] == self.gap:
            for k in range(i, len(pattern) + 1):
                yield from self.cover(pattern, subst, k, j + 1, weight)
        elif i == len(pattern) and j == len(toks):
            yield subst, weight


def split(toks):
    """The two sides of `( P -> Q )`, or (None, toks)."""
    if len(toks) > 4 and toks[0] == "(" and toks[-1] == ")":
        depth = 0
        for i, t in enumerate(toks):
            depth += (t == "(") - (t == ")")
            if depth == 1 and t == "->":
                return toks[1:i], toks[i + 1:-1]
            if depth == 0:
                break
    return None, toks


def constants(db, toks):
    """The number of constants of a formula, without brackets."""
    return sum(t not in db.floats and t not in BRACKETS and t != GAP for t in toks)


def clash(db, s, subst):
    """Whether the values break a $d condition of `s` by sharing a variable."""
    return any(x in db.floats and x in subst[b]
               for a, b in s.dv if a in subst and b in subst for x in subst[a])


def hits(db, toks, skip=(), gap=False):
    """The statements that cover the formula `toks` (without |-), as two lists, each best first:

    - those that cover all of it;
    - those that cover only Q, where `toks` is ( P -> Q ) or Q: they conclude Q, or ( W -> Q ) for another W.

    `gap`: `...` stands for any tokens. Left out: the labels in `skip`; statements whose new usage is
    discouraged; those that conclude a mere variable, `ps` or `( ph -> ps )`, and so cover everything; and those
    that have at most half of the formula's constants, the rest being in the values of their variables."""
    parser = mmdb.Parser(db)
    left, right = split(toks)
    whole, core = Target(parser, toks, gap), Target(parser, right, gap)
    total = constants(db, right)
    enough = total or constants(db, toks)

    def weigh(target, pattern, s):
        """The weight of the first match that respects the $d conditions, if it is close enough."""
        found = next((w for subst, w in target.cover(pattern, {}) if not clash(db, s, subst)), None)
        return found if found is None or 2 * found > enough else 0

    general, other = [], []
    for label in db.order:
        s = db.stmts[label]
        if s.type != "|-" or label in skip or DISCOURAGED in s.comment:
            continue
        antecedent, conclusion = split(s.expr)
        if len(conclusion) == 1:
            continue
        weight, group = weigh(whole, s.expr, s), general
        if weight is None and total:
            group = other
            if left is not None:
                weight = weigh(core, s.expr, s)
            if weight is None and antecedent is not None:
                weight = weigh(core, conclusion, s)
        if weight:
            group.append((-weight, len(s.hyps), len(s.expr), s))
    return [[hit[-1] for hit in sorted(group, key=lambda hit: hit[:-1])] for group in (general, other)]
