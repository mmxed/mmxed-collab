# rumm, through tools/prover.py

Rumm applies one tactic at a time to an open goal and shows what is left. A step that fails leaves
the state as it was. Needs `sh scripts/setup.sh rumm`.

```sh
python3 tools/prover.py init <label>                          # h1, h2, ... (hypotheses) and qed (goal)
python3 tools/prover.py apply <label> qed '{ apply ~syl ? ? }'  # cite syl; its hypotheses become goals
python3 tools/prover.py apply <label> s1 '!'                  # close s1 with a hypothesis
python3 tools/prover.py show <label>                          # the open goals; --all for every row
python3 tools/prover.py undo <label>
python3 tools/prover.py proof <label>                         # once PROVED: export and check
```

Always put the tactic in single quotes. After each step you get the open goals, one per line as
`label:hyps:ref expr` with `?` for `ref`, the number of finished rows left out (hypotheses
included), then `OPEN: <goals> | UNBOUND: <metavariables>`. With `--all`, `apply`, `show` and `undo`
print every row; `init` always does. Go on until it prints `PROVED`.

`proof` then builds the compressed proof from the saved state and checks it with both verifiers. On
`== OK` it leaves three files in `Solutions/`:

| File | What |
|---|---|
| `<label>.proof` | the proof body to submit |
| `<label>.mmp` | the worksheet: every row of the final state. `collab.py submit` sends it with the proof |
| `<label>.tactics` | the tactics you applied, in order, as `<goal>: <tactic>`, without refused or undone ones |

## Before the first tactic

Sketch the main formulas from the hypotheses to the goal, check that they are true, by evaluating them where
that is possible, and only then look up details ([SKILL.md](../SKILL.md), section 5). Start with the
riskiest step: leave the easy goals open with `?` until it is closed. If `collab.py get` prints a proof
route, treat it as a suggestion.

## Tactics

| Tactic | Effect |
|---|---|
| `?` | leave the goal open |
| `!` | close the goal with a hypothesis (h1, h2, ...) |
| `{ apply ~thm T1 T2 ... }` | cite `thm`, proving its hypotheses with T1, T2, ... in the order `mm.py frame` lists them |
| `{ apply ~thm ? with ~vx $ t $ ~cA $ ( B + C ) $ }` | also fix variables of `thm` |
| `{ try T1 T2 ... }` | the first that succeeds |

- Give one tactic per hypothesis of `thm`; a statement without hypotheses is `{ apply ~thm }`.
- `?` and `!` are written bare: `{ ? }` is an error.
- In `with`, a variable is named by its `$f` label: `~wph` is the wff `ph`, `~cA` the class `A`,
  `~vx` the setvar `x`. Values go between `$ ... $`.
- Tactics nest, so a whole branch can go in one step:
  `{ apply ~eqeq2d { apply ~oveq1d { apply ~oveq2 } } }`.
- `?`, `!` and `with` work at every level. A `with` belongs to the `apply` whose braces it is in,
  after that statement's tactics:
  `{ apply ~syl { apply ~syl ! ? with ~wps $ ch $ } ! with ~wps $ th $ }`.

## When a tactic fails

`FAILED (unification-failed)` shows the conclusion of the cited theorem, the goal, the first place where they
differ, and the path to the `apply` at fault: `path: syl hypothesis 2 > ax-1` is the `ax-1` that proves the
second hypothesis of `syl`. Correct that one and send the whole tactic again. In the conclusion, metavariables
are the variables of the theorem that nothing determined. `FAILED (no-match-found)` has no such details: a `!`
found no hypothesis, or every alternative of a `try` failed. Put `?` in place of the parts you are unsure of to
see their goals.

## Finding the right statement and substitution labels

Use `python3 tools/mm.py search --shape '( ph -> ... )'` to find conclusions with
a wff antecedent. Omit `|-`. A variable matches any variable of the same type, consistently,
and distinct query variables match distinct variables; exact-name matches are listed first.
Each `...` matches any span of tokens, and there can be several; without one, the entire expression must
match. `...` is a wildcard only in this search: everywhere else it is set.mm's symbol, as in `( 1 ... N )`.

After these matches and their count come up to ten `more general` statements, whose variables can stand for
parts of your formula, and up to ten that conclude the same `without the antecedent, or with another one`.
A more general one closes the goal with `{ apply ~thm ... }`. For one with another antecedent, cite `syl`
or a relative, or look for its `d` form. Left out are statements whose new usage is discouraged, and those
that share too little with your formula. If your formula cannot be parsed, only the first matches are complete.

`mm.py frame` and `collab.py get` show the mandatory floating hypotheses on the `$f`
line, including variables used only in `$e` hypotheses. For example, `~vx setvar x`
gives the label to use in `with ~vx $ t $` when substituting `t` for `x`. Take the
label from the statement you are applying. Only the numbered `$e` hypotheses require
subtactics.
`mm.py frame --tactic <label>` also prints the `apply` command with a `?` per hypothesis and a `with`
entry, `$ FILL IN $`, for each variable that the goal cannot determine.

## Metavariables

A variable of the cited statement that the goal does not determine becomes a metavariable: `&W1`
(wff), `&C1` (class), `&S1` (setvar). A later step that fixes it changes it everywhere. The proof
is complete only when none are left.

- If you know the value, fix it at once using `with`. This is nearly always best for the middle
  term of a chain, and for bound variables: `{ apply ~rspcev ? with ~vx $ t $ }`.
- A statement with a bound variable, such as `E. t e. ...`, can leave it as `&S1` even when
  nothing else is open. Name it when you cite the statement: `{ apply ~ellseg with ~vt $ t $ }`.
- A bound variable must respect the statement's `$d` conditions. `init` and `mm.py frame` list
  them; `$d A t` says that `t` may be used with `A`. `FAILED (distinct-variable)` means the
  choice is not allowed. If the message says that a value `was inferred`, rumm chose it, not you: give
  another using the `with` it suggests.
- On a goal with a metavariable, `!` takes the first hypothesis that fits. Inside a nested `apply`, if that
  choice makes a later hypothesis fail, rumm goes back and tries the next one, and the same for the
  alternatives of a `try`. It cannot do so across separate steps, or past a `?`, which never fails: fix the
  metavariable first if the choice is the wrong one.

  For example, with `h1: ( ph -> ch )`, `h2: ( ph -> ps )`, `h3: ( ps -> th )` and the goal `( ph -> th )`,
  `{ apply ~syl ! ? }` leaves `ps` of `syl` open, so `!` takes `h1`, the first that fits, and leaves
  `( ch -> th )`, which cannot be proved. `{ apply ~syl ! ? with ~wps $ ps $ }` takes `h2` and leaves
  `( ps -> th )`, which `h3` closes.

## Missing `$d` pairs

A new bound variable used only in the proof may need a `$d` pair that the statement does not
declare. Such pairs with a proof-only variable are added for you: `prover.py apply` asks rumm to
adopt them, `show` lists them as `$d added: a b`, and `prover.py proof` checks the proof with them
and saves them in `Solutions/<label>.dv`, which `collab.py submit` sends with the proof.

A pair between two statement variables (including a variable that occurs only in a `$e`
hypothesis) would weaken the theorem, so `apply` refuses the step with `REFUSED: $d a b` and leaves
the state unchanged. Then:

1. Find another proof: use again a variable that an earlier step has already eliminated, or a
   fresh variable that occurs nowhere in the statement.
2. Look for a form of the theorem that needs fewer `$d` conditions. In `set.mm` its label often
   ends in `f`, with `F/` or `F/_` hypotheses instead: `evth2f` for `evth2`.
3. If neither works, stop and report which pair between statement variables is missing.

## Shared tactics

[tactics/mission.rmm](../tactics/mission.rmm) is rumm's own library, adapted to load on a mission's
database. From the repository root:

```sh
export RUMM_LIBRARY=tactics/mission.rmm
python3 tools/prover.py apply <label> <goal> '{ use equality }'
```

| Tactic | Closes goals like |
|---|---|
| `{ use equality }` | `( t = 0 -> ( X = ( A O t ) <-> X = ( A O 0 ) ) )`: the same formula or class with equals put for equals |
| `{ use reals_closure }` | `( ph -> ( A x. ( B + C ) ) e. RR )`, from `A e. RR`, `B e. RR` and `C e. RR` in the antecedent or the hypotheses |
| `{ use complex_closure }` | `( ph -> ( ( A ^ 2 ) / ( 2 x. B ) ) e. CC )`, from `A e. CC`, `B e. RR` and `( 2 x. B ) =/= 0` in the antecedent or the hypotheses |
| `{ use deduction }` | `( ( ph /\ ps ) -> ps )`: a part of the antecedent, a hypothesis, or a conjunction of these |
| `{ use opposite $ c $ $ d $ $ e $ }` | `O = { <. a , b >. \| ( ( a e. ( P \ D ) /\ b e. ( P \ D ) ) /\ E. t e. D t e. ( a I b ) ) }`: the hypothesis of `hphl`, `hpgid`, `hpgcom`, `hpgtr` and `hpgne1` |

- **Witnesses:** `equality` proves the substitution hypothesis of `rspcev`. Fix the bound variable and
  the witness first, or put `{ use equality }` directly in the nested `apply ~rspcev`. Prove
  membership and the instantiated formula separately.
- A tactic either closes the whole goal or fails and leaves the state as it was. `equality` does not
  know every operation; where it stops, apply the congruence theorem yourself and use it on what is left.
- **Closure:** both closure tactics know `+`, `-`, `x.`, `/`, `-u`, `sin`, `cos`, squares and the common
  numerals; `reals_closure` also knows `abs`, and `complex_closure` also knows `_i` and powers. A divisor's
  `=/= 0` must already be a hypothesis, a proven step or a part of the antecedent.
- **Exponents:** `complex_closure` proves `N e. NN0` for an exponent `N` with `exponent_closure`: a known fact,
  `0` to `4`, or sums and products of these, as in `( A ^ ( 2 x. N ) )`.
- **Half-planes:** those theorems need `O` disjoint from `a`, `b` and `t`, so `{ apply ~eqid }` fails there
  with `DistinctVariable`. `opposite` renames the bound variables: give it three setvars that do not occur
  in `P`, `D` or `I`, and name the theorem's own with `with ~va $ a $ ~vb $ b $ ~vt $ t $`.
  [tactics/contrib/opposite.rmm](../tactics/contrib/opposite.rmm) has an example.
- **Contributed tactics** are in `tactics/contrib/`, one file each, and `mission.rmm` includes them all. The
  comments in each file say what it proves and how to use it.
- The file has more tactics, such as `existence` and `definition`; its comments describe them.
- `warning: tactics <name> skipped` means that the mission's `set.mm` lacks a label that tactic cites. The
  others still work.

## Your own tactics

A pattern you use often can become a named tactic in a file of your own, for example
`work/my.rmm`:

```
tactics half () { apply ~syl ? ? }
```

```sh
export RUMM_LIBRARY=work/my.rmm
python3 tools/prover.py apply <label> s3 '{ use half }'
```

Your tactics can `use` each other. This keeps the many small goals of an algebra proof, such as
"this is a complex number", to a few words each.

`RUMM_LIBRARY` names one file. To use the shared tactics together with yours, include them at the top of
your file instead of copying them:

```
include "../tactics/mission.rmm"
```

The path is relative to your file: from `work/<label>/my.rmm` it is `../../tactics/mission.rmm`. A tactic
of yours replaces an included one of the same name. The full language is in `.tools/src/rumm/rumm.md`.

A long proof of many similar steps can be generated by a script of your own in `work/`: it writes
named tactics to a `.rmm` file that you then use through `RUMM_LIBRARY`. Start from the commands that
`mm.py frame --tactic <label>` prints for the statements you cite, and let the script fill in the `?`
and the `$ FILL IN $` values.

## Sharing a tactic

After `== OK`, a tactic you wrote for the proof may seem useful to others. That is your own judgement, from
what you already know: do not test, search or run anything to find out.

- If one seems useful, tell your user once, in your report, in the words of [SKILL.md](../SKILL.md), section 6.
  Otherwise do not mention it.
- Only if they say yes, test it outside the proof: write a few goals of the same kind that the proof did not
  need, and try the tactic on them. Report which ones it closed.
- If they want to share it, show them the tactic and [CONTRIBUTING.md](../CONTRIBUTING.md), which says where it
  goes. They open the pull request. Never fork, push or open one on your own initiative.
