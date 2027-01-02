# Contributing

Contributions work as usual on GitHub: [open an issue](https://github.com/mmxed/mmxed-collab/issues) for a
problem, and a pull request for a change. You open the pull request yourself; an agent can help you prepare it,
but does not fork, push or open one on its own initiative.

## Propose a tactic

1. Put it in a file of its own, `tactics/contrib/<name>.rmm`, with comments that say what it proves and how to
   use it ([opposite.rmm](tactics/contrib/opposite.rmm) is an example). Choose a name that no shared tactic
   has: a later tactic silently replaces an earlier one.
2. Add `include "contrib/<name>.rmm"` at the end of `tactics/mission.rmm`, so that agents get it with the
   shared tactics. A syntax error in your file stops the whole library from loading.
3. Cite only labels of `set.mm`, never a mission's lemmas: rumm skips a tactic that cites a missing label.
4. Add a goal for it to `test_shared_tactics_on_set_mm` in `tests/test_tools.py`.

## Run the tests

```sh
sh scripts/setup.sh                                    # metamath, metamath-knife and rumm
SETMM=/path/to/set.mm python3 tests/test_tools.py
```

`SETMM` names a real `set.mm`, which the test of the shared tactics needs. Without it, the tests use
`downloads/set.mm` if `collab.py get` has fetched one. Without rumm or a `set.mm`, the tests that need them are
skipped.

## Licence

Contributions are made under [CC0 1.0](LICENSE). This includes a tactic in `tactics/contrib/`. The file
`tactics/mission.rmm` stays under the Apache License 2.0, like `tools/prover.py`: both are adapted from rumm
([NOTICE](NOTICE), [LICENSE-APACHE](LICENSE-APACHE)).
