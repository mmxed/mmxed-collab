# metamath and metamath-knife

Both verify proofs. Only `metamath` can also build one, with its proof assistant.
`python3 tools/mm.py check <label> <proof-file>` runs both verifiers and is the check that counts.

## The proof assistant, from a script

Write the commands to a file, one per line (`#` starts a comment), and run it:

```sh
python3 tools/mm.py pa <label> work/<label>/pa.txt
```

Each run starts from the empty proof and replays the whole file (about a second), so edit the
file and run it again. After your commands it lists the open steps. When none are left, it writes
the proof to `work/<label>/pa.proof` and checks it. Leave `write`, `exit` and `quit` out.

| Command | Effect |
|---|---|
| `assign last <label>` | cite a statement for the last open step; its hypotheses become open steps |
| `assign first <label>`, `assign -1 <label>` | the first open step; the one before the last |
| `assign <step> <label> /no_unify` | cite without unifying, when there is more than one way to unify |
| `let variable $3 = "( A + B )"` | set a work variable (`$3`) |
| `let step <step> = "<statement>"` | set the statement of a step, starting with its turnstile |
| `improve all` | fill in what follows without hypotheses, including syntax |
| `show new_proof /unknown`, `/all` | the open steps; every step |
| `delete step <step>`, `initialize step <step>` | remove a subproof; clear the unification of a step |

## The usual order

For a goal `|- ( ph -> ch )` to be proved through a middle term `ps`:

```
assign last syl /no_unify
show new_proof /unknown
```

Run this. The output shows the new steps and the number of each work variable. Then set the
variables *before* citing anything else, and go on from the last step:

```
assign last syl /no_unify
let variable $2 = "<the middle term>"
unify all
assign last <proves the second hypothesis>
assign last <proves the first hypothesis>
improve all
```

The numbers change when you edit an earlier line, so read them again after such a change.

## Pitfalls

- **Questions.** When a step unifies in more than one way, `metamath` asks. There is nobody to
  answer, so the question can repeat without end; `mm.py pa` stops such a run. Cite with
  `/no_unify`, set the variables with `let variable`, and then use `unify all`.
- **Step numbers change** after every `assign`. Prefer `last`, `first` and `-1`, and work from
  the last open step to the first.
- **Work variables must all be set.** A proof whose steps are all cited can still have `$3` left;
  `improve all` fills in syntax only once they are known. A dummy variable such as `t` must be set
  to one the statement's `$d` conditions allow: `mm.py frame <label>` lists them.
- **Running `metamath` directly.** `mm.py pa` is safer. If you must, work in a copy under
  `work/<label>/`, pass the commands as arguments ending in `exit`, and limit time and output:
  `metamath "read check.mm" "verify proof <label>" exit < /dev/null | head -c 100000`.
  `write source` renames the files it read, including `set.mm`: never use it here.
- **metamath-knife warns "Proof incomplete"** for every other open lemma of the mission, and exits
  with 1 because of it. `mm.py check` ignores those and reports anything else.
