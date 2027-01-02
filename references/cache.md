# Keeping what you look up

`cache/` is yours, and using it is optional. Git ignores everything in it except its README.

| Path | What |
|---|---|
| `cache/index/` | `<library>.pickle`, the index of each mission database (`set.mm`, `iset.mm`), made by the tools; rebuilt when that file changes |
| `cache/frames/<label>.txt` | statements saved with `mm.py frame --save <label>...` |
| `cache/proofs/<label>.txt` | proofs too long for `mm.py proof` to print whole |
| `cache/notes/` | a good place for your own notes: useful lemmas, tactics that worked, dead ends |

```sh
python3 tools/mm.py frame --save rspcev oveq12d   # also keeps the description of each statement
```

- A lookup takes about a second, so a saved frame saves you searching again, not time.
- Saved frames are copies, and so is their `proved` or `open` mark. If the mission's database changes (`get` says "downloading
  set.mm" or "downloading iset.mm", from GitHub), delete `cache/frames/` and look them up again.
- Keep notes on one lemma in `work/<label>/`, and here only what helps with the next one.
