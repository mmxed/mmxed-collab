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
  choice is not allowed.
- On a goal with a metavariable, `!` takes the first hypothesis that fits and does not try others.
  Fix the metavariable first if that is the wrong one.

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

Rumm's own library, `.tools/src/rumm/set.rmm`, cannot be loaded this way: it refers to a lemma
that is not in the mission's database. You can copy single tactics from it into your file. The
full language is in `.tools/src/rumm/rumm.md`.
