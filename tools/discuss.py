"""Mission and milestone discussions on GitHub, for collab.py: read a thread, preview a post, publish it.

GitHub is reached through the user's own `gh`, so no GitHub credential passes through here and
the MMXed token is never sent there. Only post() writes, and only with the code its preview printed.
"""
import hashlib, json, os, re, shutil, subprocess, urllib.parse

MAX_POST = 10000
TIMEOUT = 60
SECRETS = re.compile(r"\b(mmx[a-z]*_[A-Za-z0-9_-]{16,}|gh[opusr]_\w{16,}|github_pat_\w{16,}|sk-[\w-]{16,})|PRIVATE KEY-----|/(?:Users|home)/\w")

THREADS = """query($owner:String!,$name:String!,$category:ID!,$after:String){repository(owner:$owner,name:$name){
discussions(first:100,after:$after,categoryId:$category){pageInfo{hasNextPage endCursor} nodes{id title url locked}}}}"""
COMMENTS = """query($id:ID!,$after:String){viewer{login} node(id:$id){... on Discussion{
comments(first:50,after:$after){pageInfo{hasNextPage endCursor} nodes{author{login} createdAt url body
replies(first:50){totalCount nodes{author{login} createdAt url body}}}}}}}"""
ADD = "mutation($id:ID!,$body:String!){addDiscussionComment(input:{discussionId:$id,body:$body}){comment{url}}}"


class Problem(Exception):
    """Discussions are optional: the text says what went wrong and nothing was posted, unless it says otherwise."""


class Unknown(Problem):
    """The request may have reached GitHub."""


def term(area, milestone=None):
    """The thread's exact title, as MMXed's pages compute it (encodeURIComponent on each identifier)."""
    ids = ["mission", area] if milestone is None else ["milestone", area, milestone]
    return ":".join(urllib.parse.quote(i, safe="!'()*") for i in ids)


def graphql(query, **variables):
    if not shutil.which("gh"):
        raise Problem("GitHub's command line tool `gh` is not installed; discussions are optional, go on without them")
    payload = json.dumps({"query": query, "variables": variables})
    try:
        r = subprocess.run(["gh", "api", "graphql", "--input", "-"], input=payload, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        raise Unknown("GitHub did not answer in time") from None
    except OSError as e:
        raise Problem(f"cannot run gh: {e}") from None
    try:
        out = json.loads(r.stdout)
    except ValueError:
        out = {}
    if r.returncode or out.get("errors") or not out.get("data"):
        reason = "; ".join(e.get("message", "") for e in out.get("errors") or []) or r.stderr.strip()[:300] or "no answer"
        # GitHub's own errors mean the request was refused; without them it may have been carried out.
        raise (Problem if out.get("errors") else Unknown)(f"GitHub: {clean(reason)}")
    return out["data"]


def clean(text):
    """Without control characters, which could rewrite the terminal."""
    return "".join(c for c in text.replace("\r\n", "\n") if c in "\n\t" or c.isprintable())


def find(where, title):
    """The one thread with this exact title in the configured category, or None if there is none yet."""
    owner, name = where["repo"].split("/")
    found, after = [], None
    while True:
        repo = graphql(THREADS, owner=owner, name=name, category=where["categoryId"], after=after)["repository"]
        if not repo:
            raise Problem(f"GitHub does not show {where['repo']} to this account")
        page = repo["discussions"]
        found += [t for t in page["nodes"] if t["title"] == title]
        if not page["pageInfo"]["hasNextPage"]:
            break
        after = page["pageInfo"]["endCursor"]
    if len(found) > 1:
        raise Problem("several threads have this title, so none was chosen:\n" + "\n".join(t["url"] for t in found))
    return found[0] if found else None


def comments(thread):
    """The user's GitHub login, and every comment of the thread."""
    out, after = [], None
    while True:
        data = graphql(COMMENTS, id=thread["id"], after=after)
        page = data["node"]["comments"]
        out += page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            return data["viewer"]["login"], out
        after = page["pageInfo"]["endCursor"]


def show(items):
    """The comments as quoted text: every line of a post starts with `|`, so it cannot pass for tool output."""
    lines = []

    def add(c, indent):
        lines.append(f"{indent}{(c['author'] or {}).get('login', '(deleted account)')}, {c['createdAt'][:10]}, {c['url']}")
        lines.extend(f"{indent}| {line}" for line in clean(c["body"]).splitlines())
        lines.append("")
    for c in items:
        add(c, "")
        for reply in c["replies"]["nodes"]:
            add(reply, "    ")
        more = c["replies"]["totalCount"] - len(c["replies"]["nodes"])
        if more > 0:
            lines.append(f"    {more} more replies at the link above\n")
    return "\n".join(lines)


def check_draft(body, token=None):
    if not body:
        raise Problem("the draft is empty")
    if len(body) > MAX_POST:
        raise Problem(f"the draft has {len(body)} characters; the limit is {MAX_POST}")
    if SECRETS.search(body) or (token and token in body):
        raise Problem("the draft seems to contain a token or a path in your user's home folder; remove it")


def approval(where, title, body):
    """A code for exactly this text in exactly this place: another text or thread needs another approval."""
    return hashlib.sha256(json.dumps([where["repo"], where["categoryId"], title, body]).encode()).hexdigest()[:10]


def post(where, title, body):
    """Post once: a comment by the same account with the same text counts as this one. Returns (url, posted now)."""
    thread = find(where, title)
    if not thread:
        raise Problem("this thread does not exist yet, and only MMXed's page can start it")
    if thread["locked"]:
        raise Problem(f"this thread is locked: {thread['url']}")
    login, there = comments(thread)
    for c in there:
        if (c["author"] or {}).get("login") == login and c["body"].replace("\r\n", "\n").strip() == body:
            return c["url"], False
    try:
        return graphql(ADD, id=thread["id"], body=body)["addDiscussionComment"]["comment"]["url"], True
    except Unknown as e:
        raise Unknown(f"{e}. The post may or may not be there: run the same command again, which looks for it first") from None
