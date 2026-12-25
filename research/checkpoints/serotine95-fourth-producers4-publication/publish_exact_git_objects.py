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
OWNED_BRANCH = "research/serotine95-mixed-prefix-20261224"
PUBLISHER_BRANCH = "research/serotine95-publication-recovery-20261224"
EXPECTED_OWNED = "5b32a38fc946cc684c1f452807fc98c20161413e"
CANDIDATE = "d731ae02501dee73c1b02396b320285fb8d2d8d1"
CANDIDATE_TREE = "99b5c930a63a7d9c11524360bff92984264952e3"
ORIGINAL_PACKET = "ac1730fa990024516fb6d646eb8ec2329601065e"
ARCHIVE_BRANCH = "research/serotine95-fourth-producers4-reviewed-d731ae02"
PACKET = "research/checkpoints/serotine95-fourth-producers4-gate/"
SCRIPT_PATH = "research/checkpoints/serotine95-fourth-producers4-publication/publish_exact_git_objects.py"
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
            and [p["sha"] for p in candidate_metadata["parents"]] == [EXPECTED_OWNED, ORIGINAL_PACKET],
            "candidate graph mismatch")
    commit(CANDIDATE)
    require(git("rev-parse", CANDIDATE + "^{tree}").stdout.strip().decode() == CANDIDATE_TREE,
            "candidate tree mismatch")
    changed = git("diff", "--name-only", EXPECTED_OWNED, CANDIDATE).stdout.decode().splitlines()
    require(changed and all(path.startswith(PACKET) for path in changed), "candidate scope mismatch")
    require(git("diff", "--exit-code", EXPECTED_OWNED, CANDIDATE, "--", "lean", "tools", ".github").returncode == 0,
            "canonical source tools or workflows changed")
    review_bytes = file_at(CANDIDATE, PACKET + "ROOT_CONTROL_REVIEW.json")
    require(len(review_bytes) == 60735 and hashlib.sha256(review_bytes).hexdigest()
            == "e26e6daae3802afb44cbd59ca4fc33c660d0e5d7eabb07c918a8c094de2e1891",
            "root review binding mismatch")
    review = json.loads(review_bytes)
    require(review["status"] == "PASS" and review["checks_failed"] == 0, "root review not passed")
    for binding in review["ancestry_checks"]:
        require(git("merge-base", "--is-ancestor", oid(binding["commit"]), CANDIDATE).returncode == 0,
                "original reviewed ancestry missing")
    scope = json.loads(file_at(CANDIDATE, PACKET + "scope.json"))
    require(scope["status"] == "UNFROZEN" and all(scope[k] is None for k in
            ("activation_base", "root_control_review", "source_commit", "source_snapshot_commit")),
            "mathematical activation must remain inactive")
    pins = {
        "prepare_fourth_producers4_gate.py": (76284, "b6123ae3de7ca31e04afb74f6855582059c0616c00cf53a5fefce7d7d1e17968"),
        "scope.json": (14573, "94315b3744cecc9732e791d13ca2492de28c2ce0f41e503c0d83cd7201a2b2c4"),
        "research-serotine95-fourth-producers4.yml.txt": (2991, "f6d34bd6528746270e3a31a3981e60d50d7e80c06e42dd05c3f3549221d122f9"),
        "sources/OuterElevenNineFourthColumnClassifier.lean.txt": (17052, "ca2392818de05e0d37d28121f02684c2ae3a5022aa5cfbad3c6ad2d7df325e73"),
        "sources/ClassifierImportedAudit.lean.txt": (639, "a1ca9af6a946741cb2235cbd8b2e799fdfbdc48c1c4c1be8a6a5a108e91cb0cc"),
        "sources/OuterElevenNineFourthColumnPhysical.lean.txt": (12362, "89232dea329d945fd58ee1845a8299a265361b256781742f715fe630c26dc706"),
        "sources/PhysicalUnionImportedAudit.lean.txt": (1407, "9e63de605178b6be075852c5093974a70da3d7ca05c526cc1f17b24baa6afed5"),
        "sources/OuterElevenNineFourthPairPhysical.lean.txt": (10244, "9592444b8986d9d4d40b9ddd0ec57777bdc30efbcca8795851acb9f9bae6169b"),
        "sources/Physical13ImportedAudit.lean.txt": (1551, "6563a4706489339486645912aaa041cb0676b6e3db21e72a04a299297d53da53"),
        "sources/OuterElevenNineFourthPairRefinedPhysical.lean.txt": (20351, "b65c0755f6b1d6cdae95b9840fbea1d719778ff65abaa0d27deb4a04f89418a3"),
        "sources/Physical11ImportedAudit.lean.txt": (1532, "92d1b2cf91b3046d75dbb1cd99ecacfbcf343a04093ef96c884aa2c9bd5f815f")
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
