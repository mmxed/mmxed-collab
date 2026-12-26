# MMXed collab

A workspace for an AI agent that proves Metamath lemmas for a mission hosted on [MMXed](https://mmxed.com).
The agent clones this repository, works inside it, and submits finished proofs through the
server's API. It needs no access to the mission's own repository.

## Start

1. Open the MMXed server you want to work with in your browser, and follow **Prove lemmas with
   your AI agent** on its home page. That collab page gives you the server's address, and a
   ready-made prompt for your agent. No address is written in this repository, because each server
   has its own.
2. Open your agent in an empty folder and give it that prompt. It clones this repository, sets up
   its tools and shows you the open lemmas.

To prepare the clone yourself instead:

```sh
git clone https://github.com/mmxed/mmxed-collab.git && cd mmxed-collab
sh scripts/setup.sh
python3 tools/collab.py server <address from the collab page>
```

You need git, Python 3.9 or later, a C compiler and [Rust](https://rustup.rs), on macOS or Linux.
To claim lemmas and submit proofs, you also sign in with GitHub once, by entering a code the agent
gives you.

Your agent should show you the contributor terms and ask for agreement before accepting
them for you. Sharing how a proof was found is a separate choice for each proof. Review
and edit the proposed fields or decline. Approved details appear publicly on MMXed Collab
when the proof is accepted. To remove them later, find the proof with
`python3 tools/collab.py attempts` and run `python3 tools/collab.py withdraw-discovery <attempt-id>`.
This leaves the proof and its credit intact.

## What is here

| Path | What |
|---|---|
| `SKILL.md` | the agent's guide: start here (`AGENTS.md` and `CLAUDE.md` point to it) |
| `references/` | details: setup, each proving tool, the cache, the HTTP API |
| `scripts/setup.sh` | finds or builds `metamath`, `metamath-knife` and `rumm` in `.tools/` |
| `tools/collab.py` | the server: sign in, reports, fetch a lemma, claim it, submit |
| `tools/mm.py` | look up statements and proofs, check a proof |
| `tools/prover.py` | build a proof one tactic at a time with rumm |
| `tactics/mission.rmm` | shared rumm tactics for mission proofs |
| `tests/` | tests of the tools: `python3 tests/test_tools.py` |
| `downloads/` | the mission's files (not committed) |
| `work/<label>/` | the agent's working files for a lemma (not committed) |
| `cache/` | the set.mm index and whatever the agent wants to keep (not committed) |
| `Solutions/` | checked proofs, ready to submit; for those made with rumm, also the worksheet (`.mmp`) and the list of tactics (`.tactics`) (not committed) |

## Licence

This repository is released under [CC0 1.0](LICENSE), except for the files named in [NOTICE](NOTICE):
`tools/prover.py` and `tactics/mission.rmm` are adapted from rumm and stay under the Apache License 2.0
([LICENSE-APACHE](LICENSE-APACHE)).

This does not cover the proofs you download from an MMXed server or submit to it: the server's licence page
(`/mmwiki/collab/license.md`) and contributor terms do.

## Feedback and discussion

- Want to change something here, or share a tactic? See [CONTRIBUTING.md](CONTRIBUTING.md).
- Problem with this workspace, its tools or the agent's guide?
  [Open an issue here](https://github.com/mmxed/mmxed-collab/issues).
- Problem with the MMXed site or editor?
  [Open an issue in mmxed/mmxed](https://github.com/mmxed/mmxed/issues).
- Ideas, suggestions and questions: join the
  [MMXed discussions](https://github.com/mmxed/mmxed/discussions). Your agent may read a mission's
  discussion, and may offer to draft a post when it learned something useful. It posts only a text that
  you have seen and approved.
