#!/usr/bin/env python3
"""Publish one already reviewed Git object graph to one new archival ref.
No mathematical verifier, Lean command, source edit, force push, or owned-ref update.
"""
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import urllib.error
import urllib.parse
import urllib.request

REPO = "taco-jpg/p196-algorithm"
OWNED_BRANCH = "research/serotine95-first-hit-start-reviewed-20261224"
PUBLISHER_BRANCH = "research/serotine95-publication-recovery-20261224"
EXPECTED_OWNED = "6b4af9eebf796c65cb8aabf8ecd88288436ed5c5"
CANDIDATE = "eb01207b08b00412bbbe1cf272d5582d972b1876"
CANDIDATE_TREE = "edb363acda5a9e6079bd8d674e654f9affaf43b4"
ORIGINAL_PACKET = "6b4af9eebf796c65cb8aabf8ecd88288436ed5c5"
ARCHIVE_BRANCH = "research/serotine95-firsthit2-published-eb01207b"
PACKET = "research/checkpoints/serotine95-first-hit-start-native-gate/"
SCRIPT_PATH = "research/checkpoints/serotine95-first-hit-start-publication/publish_exact_git_objects.py"
WORKFLOW_PATH = ".github/workflows/research-serotine95-publish-exact-git.yml"
MAX_API = 1800
MAX_COMMITS = 128
MAX_TREES = 1024
MAX_BLOBS = 512
MAX_BYTES = 96 * 1024 * 1024
MAX_BLOB_BYTES = 12 * 1024 * 1024
stats = {"api_calls": 0, "commits": 0, "trees": 0, "blobs": 0, "new_object_bytes": 0}
visiting = set()
receipt_path = Path(os.environ["RUNNER_TEMP"]) / "r95-exact-git-publication.json"

def require(ok, label):
    if not ok:
        raise RuntimeError(label)

def oid(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value), "invalid Git object identity")
    return value

def git(*args, data=None, allow_failure=False):
    result = subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=180, check=False)
    if result.returncode != 0 and not allow_failure:
        raise RuntimeError("git command failed: " + args[0] + " code=" + str(result.returncode)
                           + " stderr=" + result.stderr.decode("utf-8", "replace")[-3000:])
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("unexpected Git API redirect")

opener = urllib.request.build_opener(NoRedirect)

def api(path, absent_ok=False):
    require(path.startswith("/git/"), "unexpected API scope")
    stats["api_calls"] += 1
    require(stats["api_calls"] <= MAX_API, "API bound exceeded")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + path,
        headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-r95-exact-git-publication"})
    try:
        with opener.open(request, timeout=60) as response:
            body = response.read(20 * 1024 * 1024 + 1)
        require(len(body) <= 20 * 1024 * 1024, "API response bound exceeded")
        return json.loads(body)
    except urllib.error.HTTPError as error:
        if error.code == 404 and absent_ok:
            return None
        raise RuntimeError("Git API HTTP " + str(error.code) + " for " + path) from None

def present(identity, kind):
    result = git("cat-file", "-t", oid(identity), allow_failure=True)
    if result.returncode != 0:
        return False
    require(result.stdout.strip().decode() == kind, "existing object type mismatch")
    return True

def install(identity, kind, data):
    require(isinstance(data, bytes), "object bytes required")
    expected = hashlib.sha1((kind + " " + str(len(data))).encode() + b"\0" + data).hexdigest()
    require(expected == identity, "immutable " + kind + " bytes do not reproduce original identity")
    stats["new_object_bytes"] += len(data)
    require(stats["new_object_bytes"] <= MAX_BYTES, "object byte bound exceeded")
    result = git("hash-object", "-w", "-t", kind, "--stdin", data=data)
    require(result.stdout.strip().decode() == identity, "Git object write identity mismatch")

def blob(identity):
    if present(identity, "blob"):
        return
    stats["blobs"] += 1
    require(stats["blobs"] <= MAX_BLOBS, "blob bound exceeded")
    value = api("/git/blobs/" + oid(identity))
    require(value["sha"] == identity and value["encoding"] == "base64", "blob API identity mismatch")
    require(type(value["size"]) is int and 0 <= value["size"] <= MAX_BLOB_BYTES, "blob size bound")
    data = base64.b64decode("".join(value["content"].splitlines()), validate=True)
    require(len(data) == value["size"], "blob size mismatch")
    install(identity, "blob", data)

def tree(identity):
    if present(identity, "tree"):
        return
    stats["trees"] += 1
    require(stats["trees"] <= MAX_TREES, "tree bound exceeded")
    value = api("/git/trees/" + oid(identity))
    require(value["sha"] == identity and value.get("truncated") is False, "tree API identity mismatch")
    pieces = []
    names = set()
    for entry in value["tree"]:
        name, mode, kind, child = entry["path"], entry["mode"], entry["type"], oid(entry["sha"])
        require(isinstance(name, str) and name not in ("", ".", "..")
                and "/" not in name and "\0" not in name and name not in names, "invalid tree entry")
        names.add(name)
        require((mode, kind) in {("040000", "tree"), ("100644", "blob"),
                ("100755", "blob"), ("120000", "blob"), ("160000", "commit")}, "unexpected Git mode")
        if kind == "tree":
            tree(child)
        elif kind == "blob":
            blob(child)
        raw_mode = "40000" if mode == "040000" else mode
        pieces.append((raw_mode + " " + name).encode("utf-8") + b"\0" + bytes.fromhex(child))
    install(identity, "tree", b"".join(pieces))

def identity_line(value):
    name, email = value["name"], value["email"]
    require(all(isinstance(s, str) and "\n" not in s and "\r" not in s and "\0" not in s
                for s in (name, email)), "invalid commit identity")
    require("<" not in name and ">" not in name and "<" not in email and ">" not in email,
            "invalid commit identity delimiter")
    date = datetime.datetime.fromisoformat(value["date"].replace("Z", "+00:00"))
    require(date.tzinfo is not None, "commit date lacks timezone")
    return name + " <" + email + "> " + str(int(date.timestamp())) + " -0800"

def commit(identity):
    if present(identity, "commit"):
        return
    require(identity not in visiting, "commit graph cycle")
    visiting.add(identity)
    stats["commits"] += 1
    require(stats["commits"] <= MAX_COMMITS, "commit bound exceeded")
    value = api("/git/commits/" + oid(identity))
    require(value["sha"] == identity and value["verification"]["reason"] == "unsigned"
            and value["verification"]["signature"] is None, "unsupported original commit encoding")
    parents = [oid(p["sha"]) for p in value["parents"]]
    require(len(parents) == len(set(parents)) and len(parents) <= 8, "invalid original parents")
    root_tree = oid(value["tree"]["sha"])
    message = value["message"]
    require(isinstance(message, str) and "\0" not in message, "invalid original message")
    raw = ("tree " + root_tree + "\n"
           + "".join("parent " + parent + "\n" for parent in parents)
           + "author " + identity_line(value["author"]) + "\n"
           + "committer " + identity_line(value["committer"]) + "\n\n" + message).encode("utf-8")
    # This exact encoding was independently checked against three actual commits.
    # Any different original encoding is a hard failure; no metadata is invented.
    require(hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == identity,
            "original commit metadata does not reproduce exact bytes")
    for parent in parents:
        commit(parent)
    tree(root_tree)
    install(identity, "commit", raw)
    visiting.remove(identity)

def ref(branch, absent_ok=False):
    value = api("/git/ref/heads/" + urllib.parse.quote(branch, safe="/"), absent_ok)
    if value is None:
        return None
    require(value["ref"] == "refs/heads/" + branch and value["object"]["type"] == "commit",
            "unexpected reference response")
    return oid(value["object"]["sha"])

def file_at(commit_id, path):
    return git("show", oid(commit_id) + ":" + path).stdout

def main():
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Actions execution required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "repository mismatch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push event required")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + PUBLISHER_BRANCH, "publisher branch mismatch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "repeated attempt prohibited")
    head = git("rev-parse", "HEAD").stdout.strip().decode()
    require(head == os.environ["GITHUB_SHA"], "checkout identity mismatch")
    expected_parent = oid(os.environ["EXPECTED_ACTIVATION_PARENT"])
    require(git("rev-parse", "HEAD^").stdout.strip().decode() == expected_parent,
            "activation parent mismatch")
    require(git("diff", "--name-only", expected_parent, "HEAD").stdout.decode().splitlines()
            == [WORKFLOW_PATH], "activation changed unrelated paths")
    require(git("show", expected_parent + ":" + SCRIPT_PATH).stdout
            == Path(SCRIPT_PATH).read_bytes(), "publisher script changed during activation")
    require(git("diff", "--exit-code").returncode == 0, "dirty checkout")
    remote = git("remote", "get-url", "origin").stdout.decode().strip()
    allowed_urls = ("https://github.com/" + REPO, "https://github.com/" + REPO + ".git")
    require(remote.rstrip("/") in allowed_urls, "unexpected Git fetch remote")
    push_urls = git("remote", "get-url", "--push", "--all", "origin").stdout.decode().splitlines()
    require(len(push_urls) == 1 and push_urls[0].rstrip("/") in allowed_urls,
            "unexpected or multiple Git push remotes")
    require(ref(OWNED_BRANCH) == EXPECTED_OWNED, "owned branch changed; no publication allowed")
    require(ref(ARCHIVE_BRANCH, True) is None, "archive already exists; do not repeat publication")
    candidate_metadata = api("/git/commits/" + CANDIDATE)
    require(candidate_metadata["tree"]["sha"] == CANDIDATE_TREE
            and [p["sha"] for p in candidate_metadata["parents"]] == [EXPECTED_OWNED],
            "candidate graph mismatch")
    commit(CANDIDATE)
    require(git("rev-parse", CANDIDATE + "^{tree}").stdout.strip().decode() == CANDIDATE_TREE,
            "candidate tree mismatch")
    changed = git("diff", "--name-only", EXPECTED_OWNED, CANDIDATE).stdout.decode().splitlines()
    archives = {
        "original-control4-evidence.zip": ("e603333896453fc942ca3ed46e2487550e8e967e", 7221277, "f1ba2889b2cfa7af4a70fe5f926ab16c88d63b1490c21c6874e868373bf7df87"),
        "original-temporal-evidence.tar.gz": ("6467eac5e5b75e570a1fa647ad5c7d852dc73e4d", 1582581, "daff9ff5ec7bb9806805582bcc65220501ec89814e7e68c7da230d587be469ac"),
        "original92-actual-evidence.tar.gz": ("1f70556031ef5f7113c9a85e8c8b6829f9af1c4f", 5577941, "2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8"),
    }
    expected_paths = sorted(PACKET + path for path in archives)
    require(changed == expected_paths, "candidate must add exactly the three original archive paths")
    require(git("diff", "--name-status", EXPECTED_OWNED, CANDIDATE).stdout.decode().splitlines()
            == ["A\t" + path for path in expected_paths], "candidate archive changes must be additions only")
    for path, (identity, size, digest) in archives.items():
        full_path = PACKET + path
        require(git("rev-parse", CANDIDATE + ":" + full_path).stdout.strip().decode() == identity,
                "original archive Git identity mismatch")
        data = file_at(CANDIDATE, full_path)
        require(len(data) == size and hashlib.sha256(data).hexdigest() == digest,
                "original archive bytes mismatch")
    require(git("diff", "--exit-code", EXPECTED_OWNED, CANDIDATE, "--", "lean", "tools", ".github").returncode == 0,
            "canonical source tools or workflows changed")
    review_bytes = file_at(CANDIDATE, PACKET + "ROOT_CONTROL_REVIEW.json")
    require(len(review_bytes) == 20623 and hashlib.sha256(review_bytes).hexdigest()
            == "e6e96b9deafe6af1dd39419648e3b4fdb0423f7d16401ceed98e70f595783618",
            "root review binding mismatch")
    review = json.loads(review_bytes)
    require(review["status"] == "PASS" and review["checks_failed"] == 0
            and review["blockers"] == [], "root review not passed")
    for binding in review["ancestry_checks"]:
        require(git("merge-base", "--is-ancestor", oid(binding["commit"]), CANDIDATE).returncode == 0,
                "original reviewed ancestry missing")
    scope = json.loads(file_at(CANDIDATE, PACKET + "scope.json"))
    require(scope["status"] == "UNFROZEN" and all(scope[k] is None for k in
            ("activation_base", "root_control_review")),
            "mathematical activation must remain inactive")
    require(scope["source_snapshot_commit"] == "f3878005c0b8aecf86444cb88395847c5516e361"
            and scope["activation_branch"] == OWNED_BRANCH, "actual source snapshot or native branch mismatch")
    require(scope["new_module_count"] == 1 and scope["new_endpoint_count"] == 2
            and scope["native_stage_count"] == 3 and scope["old_module_count"] == 4,
            "actual first-hit native scope mismatch")
    require(all(scope[key] == 0 for key in
            ("old_builds", "old_replays", "new_tool_builds", "new_trace_files", "new_ledger_entries")),
            "old native or fabricated provenance prohibited")
    pins = {
        "prepare_first_hit_start_native_gate.py": (58813, "b000338244c7e6dc74057c8a211f8aa8b51e45199dc4bed5bff01f1ccf851588"),
        "scope.json": (5009, "a09b5a825e7f463f4833ee3f9192293fb936d814e146d86326465e2a5675ef9c"),
        "research-serotine95-first-hit-start-native.yml.txt": (3137, "fbdb7c817aba6f0afced25989072d78d810f978a2941868ebc79c9f85321f1fa"),
        "sources/OuterElevenNineActualFirstHitStart.lean.txt": (2703, "7ae340c3745f8994a316cd4da6c57b26be4948b19748cddee8d7c1b3d361d56c"),
        "sources/ImportedAudit.lean.txt": (1360, "8e1f38ec9bd347d41629e9e14ceeae3f8fa2281a3d66271e2108c08cf0e2926c"),
        "reviews/ActualFirstHit.COMBINED_REVIEW.json": (10033, "6285a5c7cac45a8e8b78e64eac9419a0c3c2d44258a5bbc324bbcae0fee07fcc"),
        "SOURCE_MANIFEST.json": (16002, "46300dbd722ba12e3603aa201ae2642b5f435ffe05530fe868eaaf570873d0c8")
    }
    for path, (size, digest) in pins.items():
        data = file_at(CANDIDATE, PACKET + path)
        require(len(data) == size and hashlib.sha256(data).hexdigest() == digest, "reviewed file mismatch")
    require(ref(OWNED_BRANCH) == EXPECTED_OWNED, "owned branch changed before archive publication")
    require(ref(ARCHIVE_BRANCH, True) is None, "archive ref appeared; stop")
    hook_dir = Path(os.environ["RUNNER_TEMP"]) / "r95-exact-git-create-only-hooks"
    require(not hook_dir.exists() and not hook_dir.is_symlink(), "hook directory already exists")
    hook_dir.mkdir(mode=0o700)
    hook = hook_dir / "pre-push"
    hook_source = (
        "#!/usr/bin/env python3\n"
        "import sys\n"
        "expected = " + repr(CANDIDATE) + "\n"
        "target = " + repr("refs/heads/" + ARCHIVE_BRANCH) + "\n"
        "urls = " + repr(allowed_urls) + "\n"
        "lines = sys.stdin.read().splitlines()\n"
        "ok = len(sys.argv) == 3 and sys.argv[1] == 'origin' and sys.argv[2].rstrip('/') in urls\n"
        "ok = ok and len(lines) == 1\n"
        "fields = lines[0].split() if len(lines) == 1 else []\n"
        "ok = ok and len(fields) == 4 and fields[1] == expected and fields[2] == target and fields[3] == '0' * 40\n"
        "if not ok:\n"
        "    print('Refusing push: exact single new archival ref required', file=sys.stderr)\n"
        "    sys.exit(1)\n"
    )
    hook.write_text(hook_source, encoding="utf-8")
    hook.chmod(0o700)
    result = git("-c", "core.hooksPath=" + str(hook_dir), "push", "--porcelain", "origin",
                 CANDIDATE + ":refs/heads/" + ARCHIVE_BRANCH)
    require(ref(ARCHIVE_BRANCH) == CANDIDATE, "archive publication readback mismatch")
    require(ref(OWNED_BRANCH) == EXPECTED_OWNED, "owned branch changed independently")
    receipt = {"schema": "p196-r95-exact-git-archive-publication-v1", "status": "PASS",
               "candidate": CANDIDATE, "candidate_tree": CANDIDATE_TREE, "archive_branch": ARCHIVE_BRANCH,
               "owned_branch_unchanged": EXPECTED_OWNED, "objects": stats, "changed_paths": changed,
               "source_edits": 0, "lean_calls": 0, "native_proof_calls": 0, "force_pushes": 0,
               "owned_ref_updates": 0, "mathematical_acceptance": None,
               "push_stdout": result.stdout.decode("utf-8", "replace")}
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        receipt_path.write_text(json.dumps({"status": "FAILED", "candidate": CANDIDATE,
            "objects": stats, "error_type": type(error).__name__, "error": str(error),
            "lean_calls": 0, "mathematical_acceptance": None}, indent=2) + "\n")
        raise
