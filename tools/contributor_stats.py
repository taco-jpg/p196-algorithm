#!/usr/bin/env python3
"""Render the P196 contributor table from a complete main commit graph.

The Markdown includes a small resumable checkpoint. Run outside a checkout
with --repo pointing at a bare or ordinary Git repository. No dependencies.
"""
import argparse
import base64
from collections import Counter, defaultdict
import hashlib
import html
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

URL = "https://github.com/taco-jpg/p196-algorithm"
MARK = "<!-- p196-contributors-v1 "
ENV = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
       "GIT_OPTIONAL_LOCKS": "0", "GIT_CONFIG_GLOBAL": os.devnull,
       "GIT_CONFIG_NOSYSTEM": "1", "GIT_ATTR_NOSYSTEM": "1", "LC_ALL": "C"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(state):
    data = json.dumps(state, separators=(",", ":"), sort_keys=True).encode()
    return MARK + digest(data) + " " + base64.b64encode(data).decode() + " -->"


def decode(report):
    lines = [s for s in report.splitlines() if s.startswith(MARK)]
    require(len(lines) == 1 and lines[0].endswith(" -->"), "invalid checkpoint")
    checksum, payload = lines[0][len(MARK):-4].split(" ")
    data = base64.b64decode(payload, validate=True)
    require(checksum == digest(data), "checkpoint checksum mismatch")
    return json.loads(data)


def identity(name, email):
    # Names are display labels. Keep addresses out of the public checkpoint.
    return digest(email.lower() or b"name:" + name)[:32]


class Repo:
    def __init__(self, path, ref):
        git_dir = subprocess.check_output(
            ["git", "-C", str(path), "rev-parse", "--absolute-git-dir"], env=ENV
        ).decode().strip()
        self.git = ["git", "--git-dir=" + git_dir, "-c", "core.bare=true",
                    "-c", "core.attributesFile=" + os.devnull,
                    "-c", "core.packedGitLimit=128m", "-c", "core.packedGitWindowSize=16m",
                    "-c", "core.deltaBaseCacheLimit=24m", "-c", "diff.algorithm=myers"]
        require(self.run("rev-parse", "--is-shallow-repository").strip() == b"false",
                "shallow history, supply a complete commit graph")
        self.head = self.run("rev-parse", "--verify", "--end-of-options",
                             ref + "^{commit}").strip().decode()
        self.date = self.run("show", "-s", "--format=%cI", self.head).strip().decode()
        self.git += ["--attr-source=" + self.head]
        entry = self.run("ls-tree", self.head, "--", ".mailmap")
        self.mailmap = entry.split()[2].decode() if entry else None
        if entry:
            self.run("cat-file", "blob", self.mailmap)
            self.git += ["-c", "mailmap.blob=" + self.mailmap]

    def run(self, *args, data=None):
        return subprocess.check_output(self.git + list(args), input=data, env=ENV)

    def graph(self):
        fmt = "%H %T %P%x00" + ("%aN%x00%aE" if self.mailmap else "%an%x00%ae")
        lines = self.run("log", "--no-show-signature", "--format=" + fmt, self.head)
        trees, commits = {}, {}
        for line in lines.split(b"\n"):
            if not line:
                continue
            record, name, email = line.split(b"\0")
            sha, tree, *parents = record.decode().split()
            trees[sha] = tree
            commits[sha] = parents, identity(name, email), name
        count = int(self.run("rev-list", "--count", self.head))
        require(len(commits) == count, "incomplete history walk")
        empty_tree = self.run("hash-object", "-t", "tree", "--stdin", data=b"").strip().decode()
        authors, labels = {}, defaultdict(Counter)
        merges = empty = 0
        for sha, (parents, key, name) in commits.items():
            if len(parents) > 1:
                merges += 1
            elif trees[sha] == (trees[parents[0]] if parents else empty_tree):
                empty += 1
            else:
                authors[sha] = key
                labels[key][name.decode(errors="replace")] += 1
        return authors, labels, (count, merges, empty)

    def changes(self, commits, *, raw=False):
        # Even exact renames can read their blob during numstat. Inventory
        # both paths first, then use Git similarity detection for the totals.
        args = ["log", "--no-walk=unsorted", "--no-merges", "--root",
                "--no-ext-diff", "--no-textconv", "--no-show-signature",
                "--format=@%H", "--no-color", "--no-abbrev", "-l1000"]
        if raw:
            args.extend(["--raw", "--no-renames"])
        else:
            args.extend(["--numstat", "--find-renames=50%"])
        with subprocess.Popen(self.git + args + commits + ["--"], env=ENV,
                              stdout=subprocess.PIPE) as proc:
            sha = None
            for line in proc.stdout:
                if line.startswith(b"@"):
                    sha = line[1:].strip().decode()
                    yield sha, None
                elif line.strip():
                    require(sha is not None, "diff without a commit")
                    yield sha, line
            proc.stdout.close()
            require(proc.wait() == 0, "incomplete Git diff")

    def missing(self, commits):
        ids = defaultdict(set)
        for sha, line in self.changes(commits, raw=True):
            if not line:
                continue
            modes = line.split(b"\t", 1)[0].split()
            for mode, oid in zip(modes[:2], modes[2:4]):
                if mode.lstrip(b":") not in (b"000000", b"160000"):
                    ids[sha].add(oid)
        objects = sorted(set().union(*ids.values()))
        data = b"".join(oid + b"\n" for oid in objects)
        checked = self.run("cat-file", "--batch-check=%(objectname)", data=data)
        lines = checked.splitlines()
        require(len(lines) == len(objects), "incomplete object inventory")
        absent = {line.split()[0] for line in lines if line.endswith(b" missing")}
        return {sha: ids[sha] & absent for sha in commits if ids[sha] & absent}

    def numstat(self, commits):
        values = {}
        for sha, line in self.changes(commits):
            if line is None:
                require(sha not in values, "duplicate commit")
                values[sha] = [0, 0, 0]
            else:
                # Git C-quotes paths containing newlines or tabs. Never parse
                # a pathname or the brace syntax of a rename as metadata.
                a, d, _ = line.split(b"\t", 2)
                if (a, d) == (b"-", b"-"):
                    values[sha][2] += 1
                else:
                    values[sha][0] += int(a)
                    values[sha][1] += int(d)
        require(set(values) == set(commits), "commit coverage mismatch")
        return values


def fingerprint(authors, keys):
    return digest("".join(x + authors[x] for x in keys).encode())


def resume(repo, old, authors):
    if old is None:
        return set(), {}, set()
    base = old["head"]
    require(re.fullmatch(r"[0-9a-f]{40,64}", base), "bad checkpoint SHA")
    require(old["mailmap"] == repo.mailmap, ".mailmap changed, rebuild the baseline")
    repo.run("merge-base", "--is-ancestor", base, repo.head)
    prior = set(repo.run("rev-list", "--no-merges", base).decode().split()) & authors.keys()
    keys = sorted(prior)
    require(old["graph"] == fingerprint(authors, keys), "checkpoint graph mismatch")
    if old["missing"]:
        bits = base64.b64decode(old["missing"], validate=True)
        require(len(bits) == (len(keys) + 7) // 8, "checkpoint coverage mismatch")
        pending = {x for i, x in enumerate(keys) if bits[i // 8] & (1 << (i % 8))}
    else:
        pending = set()
    covered = prior - pending
    totals = old["totals"]
    require(all(len(row) == 4 and all(type(x) is int and x >= 0 for x in row)
                for row in totals.values()), "invalid counts")
    require(Counter(authors[x] for x in covered) == {k: v[0] for k, v in totals.items()},
            "checkpoint author counts mismatch")
    return covered, totals, pending



def github_counts(commits):
    """Ask for the per-commit fields, not the capped repository statistics."""
    import time
    import urllib.request
    url = "https://api.github.com/graphql"
    token = os.environ["GH_TOKEN"]
    fields = " ".join('c%d:object(oid:"%s"){... on Commit{oid additions deletions}}'
                      % (i, sha) for i, sha in enumerate(commits))
    query = ('{rateLimit{remaining} repository(owner:"taco-jpg",name:"p196-algorithm"){'
             + fields + '}}')
    req = urllib.request.Request(url, json.dumps({"query": query}).encode(),
                                 {"Authorization": "Bearer " + token,
                                  "Content-Type": "application/json"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=55) as response:
                result = json.load(response)
            if result.get("errors"):
                raise ValueError("GraphQL error " + str(result["errors"][0].get("type")))
            data = result["data"]
            require(data["rateLimit"]["remaining"] >= 50, "low GraphQL allowance")
            rows = data["repository"]
            output = {}
            for i, sha in enumerate(commits):
                item = rows["c%d" % i]
                require(item["oid"] == sha, "unexpected commit ID")
                a, d = item["additions"], item["deletions"]
                require(all(type(x) is int and x >= 0 for x in [a, d]), "invalid line count")
                output[sha] = (a, d, 0)
            return output
        except (OSError, ValueError, KeyError, TypeError) as error:
            if "allowance" in str(error) or "RATE_LIMITED" in str(error):
                raise
            if attempt == 2:
                if len(commits) <= 1:
                    raise
                mid = len(commits) // 2
                return {**github_counts(commits[:mid]), **github_counts(commits[mid:])}
            time.sleep(2 ** attempt)


def calculate(repo, old=None, partial=False, retry=False, missing_out=None, github=False):
    authors, labels, counts = repo.graph()
    covered, totals, pending = resume(repo, old, authors)
    todo = [s for s in authors if s not in covered and (retry or s not in pending)]
    bootstrap = int(old.get("github", 0)) if old else 0
    require(not (github and (partial or missing_out)), "choose one input source")
    step = 64 if github else 100
    for start in range(0, len(todo), step):
        batch = todo[start:start + step]
        if github and start % 512 == 0:
            print("Checking", start, "of", len(todo), flush=True)
        if partial or missing_out:
            missing = repo.missing(batch)
            if missing_out:
                for oid in sorted(set().union(*missing.values())):
                    missing_out.write(oid + b"\n")
                continue
            batch = [s for s in batch if s not in missing]
        if batch:
            results = github_counts(batch) if github else repo.numstat(batch)
            if github:
                bootstrap += len(results)
            for sha, (a, d, binary) in results.items():
                row = totals.setdefault(authors[sha], [0, 0, 0, 0])
                row[0] += 1
                row[1] += a
                row[2] += d
                row[3] += binary
                covered.add(sha)
    if missing_out:
        return None
    missing = authors.keys() - covered
    require(not missing or partial, "incomplete stats, retry with the missing objects")
    keys = sorted(authors)
    bits = bytearray((len(keys) + 7) // 8)
    if missing:
        for i, sha in enumerate(keys):
            if sha in missing:
                bits[i // 8] |= 1 << (i % 8)
    state = dict(head=repo.head, github=bootstrap, mailmap=repo.mailmap, graph=fingerprint(authors, keys),
                 missing=base64.b64encode(bits).decode() if missing else "", totals=totals)
    return render(repo, state, labels, counts, sorted(missing))


def label(name):
    name = re.sub(r"\S*@\S*", "[address]", name)
    return "<code>" + html.escape(name).replace("|", "&#124;") + "</code>"


def render(repo, state, labels, counts, missing):
    total, merges, empty = counts
    eligible = total - merges - empty
    totals = state["totals"]
    names = {k: sorted(c, key=lambda n: (-c[n], n))[0] for k, c in labels.items()}
    ambiguous = Counter(names.values())
    rows = []
    for key, name in names.items():
        shown = label(name) + (" · " + key[:6] if ambiguous[name] > 1 else "")
        n, a, d, b = totals.get(key, [0, 0, 0, 0])
        rows.append((sum(labels[key].values()), shown, n, a, d, b))
    measured, added, deleted, binary = [sum(r[i] for r in rows) for i in range(2, 6)]
    require(measured + len(missing) == eligible, "coverage mismatch")
    out = [
        "# P196 contributor leaderboard", "",
        f"Default branch `main` through [{repo.head}]({URL}/commit/{repo.head}) "
        f"at {repo.date} (commit time).", "",
        f"Of {total:,} reachable commits, {merges:,} are merges and {empty:,} are empty. "
        f"**{eligible:,} contributions** remain.", "",
    ]
    if missing:
        out.extend([f"**Partial line totals.** The commit column covers all contributors. "
                    f"The line columns cover {measured:,} of {eligible:,} contributions. "
                    f"{len(missing):,} still need historical objects. A dash means no "
                    "measured changes for that author.", ""])
    out.extend(["| Git author | Commits | Measured | Added | Deleted | Net |",
                "|:--|--:|--:|--:|--:|--:|"])
    for count, name, n, a, d, _ in sorted(rows, key=lambda r: (-r[0], r[1])):
        values = f"{a:,} | {d:,} | {a-d:+,}" if n else "— | — | —"
        out.append(f"| {name} | {count:,} | {n:,} | {values} |")
    api = state["github"]
    out += [
        f"| **Total** | **{eligible:,}** | **{measured:,}** | **{added:,}** | "
        f"**{deleted:,}** | **{added-deleted:+,}** |", "",
        "## Reading the table", "",
        "Commits include nonempty, non-merge changes on every path reachable from "
        "`main`, including merged work. The root is compared with an empty tree. "
        "Each author is grouped by case-insensitive Git author email after applying "
        "`.mailmap` when present. The most frequent name labels each group. "
        "Shared addresses combine people or agents. Different addresses can split "
        "one person. These rows do not identify Serotine workers or GitHub accounts.", "",
        (f"GitHub supplied per-commit additions and deletions for {api:,} commits. "
         "GitHub can handle renames or large diffs differently from local Git. " if api else "")
        + (f"Local Git supplied {measured-api:,} commits via "
           "`--numstat --find-renames=50% -l1000`. Unchanged moves add no lines. "
           "Git can skip exhaustive similarity matching on large changes. "
           f"Binary changes ({binary:,} local file pairs) add no text lines. "
           if measured > api else "")
        + "Generated files, repeated edits and archived text count. "
          "Net is additions minus deletions across history, not unique or surviving lines.", "",
        "## Updating this table", "",
        "Copy the current report into `table.md`. Use Python 3.10+ and Git 2.43+ "
        "with a dedicated bare cache. The first refresh obtains the main commit and "
        "tree graph. Later refreshes fetch new history and only the file versions "
        "needed to measure new contributions.", "",
        "```sh",
        "python3 tools/contributor_stats.py --refresh --repo ../p196-stats.git --report table.md",
        "```", "",
        "A changed mailmap, rewritten history, missing diff or large batch stops the "
        "refresh before replacement. Check the new scope before rebuilding from a "
        "complete repository or with `--github` and read-only metadata access.", "",
        "The last line of the Markdown source holds the resumable checkpoint. "
        "The coverage bitmap marks unmeasured commits in ascending full object-ID order "
        "among eligible commits, least significant bit first.", "",
        encode(state), "",
    ]
    return "\n".join(out)



def refresh(path, old):
    """Update a dedicated bare cache without a checkout or a history download."""
    require(old and not old["missing"], "refresh requires a complete baseline")
    path = Path(path).resolve()
    base = ["git", "-C", str(path)]
    upstream = URL + ".git"
    require(re.fullmatch(r"[0-9a-f]{40}", old["head"]), "invalid baseline")
    if not path.exists():
        subprocess.run(["git", "init", "--bare", "-q", str(path)], env=ENV, check=True)
        for args in (["remote", "add", "-t", "main", "origin", upstream],
                     ["config", "remote.origin.promisor", "true"],
                     ["config", "remote.origin.partialclonefilter", "blob:none"]):
            subprocess.run(base + args, env=ENV, check=True)

    def read(*args):
        return subprocess.check_output(base + list(args), env=ENV).decode().strip()

    require(Path(read("rev-parse", "--absolute-git-dir")).resolve() == path
            and read("rev-parse", "--is-bare-repository") == "true"
            and read("remote", "get-url", "origin") == upstream
            and read("config", "remote.origin.partialclonefilter") == "blob:none",
            "expected a dedicated bare P196 metadata cache")
    fetch = base + ["fetch", "-q", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
                    "--filter=blob:none", "origin"]
    ref = "refs/remotes/origin/main"
    subprocess.run(fetch + ["refs/heads/main:" + ref], env=ENV, check=True)
    head = read("rev-parse", ref)

    def prefetch(ids):
        if not ids:
            return
        require(len(ids) <= 4096, "large update, use per-commit metadata")
        data = b"".join(x + b"\n" for x in sorted(ids))
        checked = subprocess.check_output(base + ["cat-file", "--batch-check=%(objectname)"],
                                          input=data, env=ENV)
        missing = [line.split()[0] for line in checked.splitlines() if line.endswith(b" missing")]
        if missing:
            # Avoid telling the server that we have all blobs reachable from
            # commits in a filtered pack. Only ask for the listed blob IDs.
            git = base + ["-c", "fetch.negotiationAlgorithm=noop", "-c", "fetch.unpackLimit=1"]
            subprocess.run(git + fetch[len(base):-1] + ["--stdin", "origin"],
                           input=b"\n".join(missing) + b"\n", env=ENV, check=True)

    inputs = read("ls-tree", head, "--", ".mailmap", ".gitattributes").splitlines()
    prefetch({line.split()[2].encode() for line in inputs})
    repo = Repo(path, head)
    if head == old["head"]:
        return repo
    authors, _, _ = repo.graph()
    covered, _, _ = resume(repo, old, authors)
    new = sorted(authors.keys() - covered)
    need = set()
    for start in range(0, len(new), 100):
        for ids in repo.missing(new[start:start + 100]).values():
            need.update(ids)
    prefetch(need)
    return repo


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", default=".")
    p.add_argument("--ref", default="refs/remotes/origin/main")
    p.add_argument("--report", type=Path, required=True)
    p.add_argument("--refresh", action="store_true",
                   help="increment a complete report from main using a dedicated bare cache")
    p.add_argument("--github", action="store_true",
                   help="use GitHub per-commit metadata with GH_TOKEN instead of file objects")
    p.add_argument("--partial", action="store_true",
                   help="label partial results and skip commits missing file objects")
    p.add_argument("--retry", action="store_true", help="also retry unmeasured commits")
    p.add_argument("--missing-ids", type=Path,
                   help="write the missing blob IDs for the next update without changing the report")
    args = p.parse_args()
    prior = args.report.read_text(encoding="utf-8") if args.report.exists() else None
    old = decode(prior) if prior is not None else None
    if args.refresh:
        require(not (args.github or args.missing_ids or args.partial), "refresh uses local Git")
        repo = refresh(args.repo, old)
    else:
        repo = Repo(args.repo, args.ref)
    if args.missing_ids:
        with args.missing_ids.open("xb") as f:
            calculate(repo, old, args.partial, args.retry, f)
        return
    report = calculate(repo, old, args.partial, args.retry, github=args.github)
    if report != prior:
        with tempfile.NamedTemporaryFile(dir=args.report.parent, delete=False,
                                         mode="w", encoding="utf-8") as tmp:
            tmp.write(report)
        os.replace(tmp.name, args.report)
    print(repo.head, "updated" if report != prior else "unchanged")


if __name__ == "__main__":
    main()
