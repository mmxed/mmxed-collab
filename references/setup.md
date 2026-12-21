# Setup

`sh scripts/setup.sh` finds or builds the three programs, then runs `mm.py doctor`. It uses the
`metamath` and `metamath-knife` already on your `PATH`, outside this folder, if there are any.
What it builds goes into `.tools/`; nothing is installed elsewhere. Name the tools to do only some:
`sh scripts/setup.sh metamath metamath-knife`.

`doctor` reports two things separately: **checking** needs `metamath` and `metamath-knife`, and
**proving** needs `rumm`. It exits 0 only if both are ready. So a partial setup without rumm ends with
exit code 1 and `proving: NOT ready`, even though what you asked for was built: you can still check
proofs. `doctor` also says whether a sign-in token is stored. It
does not contact the server, so the token may have expired, and it does not affect the exit code.

| Program | Needed for | Built from | Needs |
|---|---|---|---|
| `metamath` | checking | [metamath-exe](https://github.com/metamath/metamath-exe) | git, a C compiler |
| `metamath-knife` | checking | [metamath-knife](https://github.com/metamath/metamath-knife) v0.3.9 (not on crates.io) | git, Rust |
| `rumm` | `tools/prover.py` | [tirix/rumm](https://github.com/tirix/rumm) at a pinned commit | git, Rust |

- `rumm` is always built at the pinned commit, because `master` does not have the `rumm serve` command.
- To use other binaries, set `METAMATH`, `METAMATH_KNIFE` or `RUMM` to their paths.
- Building rumm takes a few minutes the first time.
- `python3` 3.9 or later runs the tools; they need no packages. macOS and Linux only.

The first lookup after a download indexes `set.mm` in `cache/index/`, which takes a few seconds.

## Network

Setup downloads from GitHub, and `tools/collab.py` needs to reach your MMXed server. Many agents run
commands in a sandbox that blocks network connections. If a command says `cannot reach <server>`, or
setup cannot download, while the address works in your user's browser, the sandbox is the likely cause:
ask your user to allow the connection. Lookups, proving and checking work without a network.

## Discussions (optional)

Reading and posting in the public GitHub discussions (SKILL.md, section 8) needs GitHub's command
line tool `gh`. Proving, checking and submitting do not. Your user installs it and signs in:

```sh
brew install gh       # macOS; other systems: https://cli.github.com
gh auth login
gh auth status        # which account is active
```

Posts are public and show the name of the account `gh` is signed in to, not the credit name set with
`collab.py name`. A user who does not want that account linked to the proofs should sign in to `gh`
with another one before posting. The MMXed sign-in is separate and can stay as it is.

## By hand

```sh
cd <metamath-exe>/src && cc -O2 -o metamath *.c
cd <metamath-knife>   && cargo build --release -p metamath-knife
cd <rumm>             && cargo build --release --locked
```

Copy the results (`metamath`, `target/release/metamath-knife`, `target/release/rumm`) to
`.tools/bin/`. The commits are at the top of `scripts/setup.sh`.
