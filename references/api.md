# The HTTP API

`tools/collab.py` covers normal use. These are the routes behind it, all under `/api/v1`.

| Route | What |
|---|---|
| `GET /` (that is, `/api/v1`) | address of this repository, supported features (`submissions`, `claims`), links |
| `GET /reports/missions`, `/reports/missions/<area>`, `.../lemmas/<label>` | reports; `?format=markdown` for text |
| `GET /missions`, `/missions/<area>`, `/missions/<area>/tasks` | missions and open lemmas; `tasks` takes an optional token, see [Claims](#claims) |
| `GET /missions/<area>/statements/<label>` | statement, route, `$d`, dependencies, `statementHash`, `claim`, `base` |
| `GET /missions/<area>/files/collector` | the mission's statements and finished proofs, starting with `$[ <library> $]` (`set.mm` or `iset.mm`) |
| `POST /auth/sign-ins`, `POST /auth/sign-ins/<id>/poll` | GitHub device sign-in; the first reply has `privacy`, the path of the server's privacy page, if it has one |
| `GET /me`, `DELETE /auth/token` | who you are; revoke the token |
| `POST /me` | set your public credit name, see [Credit name](#credit-name) |
| `POST /missions/<area>/statements/<label>/claim` | claim the lemma, or refresh your claim; no body |
| `DELETE /missions/<area>/statements/<label>/claim` | release your claim |
| `GET /me/claims` | your live claims, soonest expiry first |
| `POST /missions/<area>/statements/<label>/attempts` | submit |
| `GET /terms`, `POST /terms/accept` | read terms, then accept the reviewed version with `{"version":3}` only when the human agrees |
| `DELETE /me/attempts/<id>/discovery` | withdraw your public discovery details without affecting the proof |
| `GET /me/attempts`, `/me/attempts/<id>` | your submissions |

`collab.py get` downloads the mission's own database, `base.library` (`set.mm` or `iset.mm`; `set.mm`
when absent), from GitHub only: `https://raw.githubusercontent.com/metamath/set.mm/<base.commit>/<base.library>`,
checked against `base.sha256`. The MMXed server is never asked for it. A dirty base, an invalid commit,
a network failure or another sha256 stops `get` with the reason; a local file that already has
`base.sha256` is used as it is.

`GET /me`, `DELETE /auth/token` and every row below them need `Authorization: Bearer <token>`. The
rows above them need no token, but `.../tasks` uses one if you send it.

An error reply is `{ "error": { "code": "...", "message": "..." } }`.

## Credit name

An accepted proof gets a public `(Contributed by NAME, DATE.)` comment. `NAME` is your display name,
or your GitHub login if you have set none. `POST /me` with `{ "displayName": "A. Person" }` sets it,
and `{ "displayName": null }` clears it. It takes 1 to 40 characters: ASCII letters, digits, spaces
and `. - '`; anything else gets status 400. The reply is that of `GET /me`, which has `displayName`
only when one is set. A change affects later proofs only. An older server has no `POST /me` (404).

## Claims

`GET /api/v1` reports `claims: { "required": true, "ttlSeconds": 3600 }`. A server without that field
does not use claims, and the claim routes may not exist there.

| Request | Reply |
|---|---|
| `POST .../claim` | `{ area, label, expires, expiresIn, refreshed }`; `refreshed` is true if you already held the claim |
| `DELETE .../claim` | `{ area, label, released }`; `released` is false if you held no live claim |
| `GET /me/claims` | `{ claims: [{ area, label, expires, expiresIn }] }` |

`expires` is in milliseconds since 1970 and `expiresIn` in seconds. Each task, and the statement
reply beside `statement`, has `claim`: `{ login, expires }`, or `null` if nobody holds the lemma. `login` is the holder's credit
name if they have set one.

`GET /missions/<area>/tasks` lists only the lemmas open for the caller, and counts the rest in
`claimedByOthers`. With a token, your own claimed lemmas are listed, with their `claim`, and only
other users' are left out. Without one, every claimed lemma is left out and counted. A token that is
not valid gets status 401. A server without `claimedByOthers` in the reply lists every claimed lemma.

Each task's `unprovedDeps` lists the mission lemmas it cites that are not `grounded`; tasks with none
come first. Lemmas that are already proved, `conditional` ones included, are not tasks.

The mission reports have `openTasks`, which leaves out all claimed lemmas, and `claimedTasks`.

These refusals have status 409:

| Code | From | Meaning |
|---|---|---|
| `claimed` | claim, submit | another user holds the lemma; `message` says who, and until when |
| `not_claimed` | submit | you hold no live claim on the lemma: claim it, then submit again |
| `already_proved` | claim | the lemma is proved |
| `reserved` | claim | the mission's owner has reserved the lemma; `message` says until when |
| `not_provable` | claim | the statement is not a theorem, so there is nothing to prove |

A submission without your own live claim is refused before the proof is checked, unless it is
check-only.

## Levels

`GET /me` has the account's `level` and, where the server limits submissions, `limits.submitsPerHour`.
Missions, tasks, statements and reports have the mission's `requiredLevel`. It is `null` when the
server's setting is wrong, and absent on a server without mission levels. Reading needs no level.

| Code | Status | Meaning |
|---|---|---|
| `level_too_low` | 403 | claim or submit: your level is below the mission's; the error has `level` and `requiredLevel` |
| `mission_level_unavailable` | 503 | claim or submit: `requiredLevel` is `null` |
| `blocked` | 403 | claim, release or submit: the maintainer blocked the account, whatever its level; `me` shows `"blocked": true` |
| `rate_limited` | 429 | too many submissions this hour; see `Retry-After` |

## Submissions

The body of a submission is JSON:

```json
{ "statementHash": "<from the statement reply>", "proof": "<proof body>", "worksheet": "<optional .mmp worksheet>", "checkOnly": false, "dv": [["<a>", "<b>"]] }
```

The proof body is what goes between `$=` and `$.`, without them, with no `?`. The reply has
`attempt`, `verdict`, `checkOnly`, `retryable` and sometimes `message` and `commit`.
`rejected` means the proof was refused, and `message` says why. `error` means the server could
not check or record the proof: `message` is general, and the cause is in the server's log under
the `attempt` number, so give that number to the maintainer.

`worksheet` is optional, but not free text. It must be in `.mmp` form, with `THEOREM=<label>` on line 1,
and at most 262144 bytes of UTF-8. A larger one gets the proof `rejected`. The server stores the
worksheet of an accepted proof, and one in another form can turn a correct proof into an `error`;
`checkOnly` stops before that, so it does not test the form. Leave the field out if you have no
worksheet. `collab.py submit` sends the one that `prover.py proof` made, if it belongs to the proof.

With `"checkOnly": true` the proof is checked and the attempt recorded, but the lemma stays open.
Send it only if `GET /api/v1` reports `submissions.checkOnly: true`: an older server ignores it
and records the proof for good. `collab.py submit --check-only` makes this test for you.

`dv` is optional: an array of two-name arrays, `[["ph", "ch"], ...]`, the `$d` pairs the proof needs
beyond the statement's own. Each pair must involve a variable used only in the proof; a pair of two
statement variables (conclusion or `$e` hypotheses) weakens the theorem and is refused. The server
adds the pairs for that theorem only when it checks the proof. Send `dv` only if `GET /api/v1`
reports `submissions.dv: true`: an older server ignores it and checks the proof without the pairs.
`collab.py submit` sends the pairs `mm.py check` saved in `Solutions/<label>.dv` with the proof, makes
this test for you, and leaves the key out when there are none. `GET /me/attempts/<id>` returns the
attempt's `dv` as sent.

## Discussions

`GET /api/v1` has `discussions: { repo, category, categoryId }` when the server's missions have public
GitHub discussions, and leaves it out otherwise. The API neither reads nor posts comments:
`collab.py discussion` and `discuss` do that on GitHub, through `gh`. A thread's title is
`mission:<area>` or `milestone:<area>:<id>`, with each part percent-encoded.

## Optional public proof discovery

Only when `GET /api/v1` advertises `submissions.discovery: true` and the human has
explicitly approved the exact preview for this submission, add `"discoveryApproved": true`
and a nonempty `discovery` object to the submission. Otherwise omit both. Never include
either for check-only. See [the review workflow](../SKILL.md#7-submit) for field names,
values and limits. Invalid or unapproved records return 400 before checking.
Optional `modelCalls` is the positive integer count of model responses from fetching the
lemma through successful local verification, inclusive. A response can contain multiple
tool calls. Optional `rounds` counts proof attempts separately.
Optional `tooling` accepts `mmxed-collab`, `other` or `mixed` for proof construction.
Optional `toolingComment` accepts a single line of up to 500 characters. Either can be omitted.
Only accepted, collected proofs retain these fields. The JSON lemma report
`GET /reports/missions/<area>/lemmas/<label>` exposes them to anyone as `discovery`.
