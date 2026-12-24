#!/usr/bin/env python3
"""Restore only exact verified owned files onto current main; no publication."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

PACKET = "reports/research/Direct196NongrowthOverflow/"
CHECKPOINT = "research/checkpoints/serotine8-nongrowth-20261224/"
REGISTRY = "lean/registry.d/Direct196NongrowthOverflow.json"
WORKFLOW = ".github/workflows/research-serotine8-nongrowth-overflow.yml"
GATE12 = "research/checkpoints/serotine26-history010/inherited/Gate12_original_verification.json"
GATE12_ENTRY = ("100644", "blob", "f7a99f802ab47594d1bb6b7e5929c7ff734e2fed")
INPUTS = {"tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
          "lean/lakefile.toml", "lean/registry.json", "lean/lake-manifest.json"}
ROOT = Path.cwd().resolve()
ENV = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1")

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def git(*args, data=None, index=None):
    env = ENV if index is None else dict(ENV, GIT_INDEX_FILE=str(index))
    return subprocess.check_output(["git", *args], cwd=ROOT, env=env, input=data)

def commit(ref):
    value = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    require(re.fullmatch(r"[0-9a-f]{40}", value), "Expected exact commit identity")
    return value

def tree(ref):
    result = {}
    for row in git("ls-tree", "-r", "-z", "--full-tree", ref).split(b"\0"):
        if row:
            header, name = row.split(b"\t", 1)
            result[name.decode()] = tuple(header.decode().split(" "))
    return result

def blob(entries, path):
    entry = entries.get(path)
    require(entry and entry[0] in {"100644", "100755"} and entry[1] == "blob",
            "Missing ordinary file: " + path)
    return git("cat-file", "blob", entry[2])

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def clean():
    git("diff", "--quiet", "--exit-code", "--ignore-submodules=none")
    git("diff", "--cached", "--quiet", "--exit-code", "--ignore-submodules=none")
    require(not git("ls-files", "--unmerged", "-z"), "Unmerged live index")
    for state in ("MERGE_HEAD", "CHERRY_PICK_HEAD", "REVERT_HEAD", "rebase-merge", "rebase-apply"):
        require(not Path(git("rev-parse", "--git-path", state).decode().strip()).exists(),
                "Unfinished Git operation: " + state)

require("GIT_INDEX_FILE" not in ENV, "Refusing an inherited alternate index")
require(Path(git("rev-parse", "--show-toplevel").decode().strip()).resolve() == ROOT,
        "Run this controller from the repository root")
clean()
env_path = Path(os.environ["GITHUB_ENV"]).resolve()
require(not env_path.is_relative_to(ROOT) and env_path.is_file() and os.access(env_path, os.W_OK),
        "GITHUB_ENV must be a writable existing file outside the repository")
head, main = commit("HEAD"), commit("refs/remotes/origin/main")
require(head != main, "No distinct source/main parents to reconcile")
source, live = tree(head), tree(main)
publication = json.loads(blob(source, PACKET + "publication_manifest.json"))
intake = json.loads(blob(source, PACKET + "source_manifest.json"))
report = json.loads(blob(source, PACKET + "verification.json"))
for field in ("modules", "source_count", "audited_endpoint_count",
              "direct_dependency_source_pin", "verification_tool_pins"):
    require(publication[field] == intake[field], "Source/publication mismatch: " + field)
rows = publication["modules"]
count, endpoints = publication["source_count"], publication["audited_endpoint_count"]
require(type(count) is int and count > 0 and len(rows) == count, "Invalid source inventory")
require(report["status"] == "passed" and not report["errors"], "Original receipt did not pass")
phases, hashes = report["phases"], report["source_modules_sha256"]
for phase in ("rules", "build", "kernel_replay", "axioms"):
    require(phases[phase]["status"] == "passed", "Original receipt phase incomplete: " + phase)
require(phases["build"]["selected_module_count"] == count
        and phases["kernel_replay"]["module_count"] == count
        and phases["kernel_replay"]["incomplete_count"] == 0
        and phases["axioms"]["endpoint_entries_checked"] == endpoints, "Receipt scope mismatch")
require(set(phases["kernel_replay"]["accepted_module_keys"]) == {r["module"] for r in rows},
        "Original accepted keys do not cover the exact sources")
proof = commit(report["source_commit"])
git("merge-base", "--is-ancestor", proof, head)
proof_tree = tree(proof)
owned_sources, worktree_pins = set(), {}
for row in rows:
    module = row["module"]
    require(re.fullmatch(r"P196\.Direct196Nongrowth\.[A-Za-z_][A-Za-z0-9_']*", module),
            "Unexpected owned Lean module")
    path = "lean/" + module.replace(".", "/") + ".lean"
    require(row["path"] == path and path not in owned_sources, "Duplicate or wrong source path")
    raw = blob(source, path)
    require(source[path][2] == row["git_blob"] and digest(raw) == row["source_sha256"]
            and len(raw) == row["bytes"] and hashes[module] == row["source_sha256"]
            and proof_tree.get(path) == source[path], "Verified source changed: " + path)
    owned_sources.add(path)
    worktree_pins[path] = row["source_sha256"]
pins = publication["verification_tool_pins"].copy()
require(set(pins) == INPUTS, "Incomplete verification input pins")
require(report["verification_script_sha256"] == pins["tools/verify.py"]
        and report["verification_support_sha256"]["lean_source.py"] == pins["tools/lean_source.py"],
        "Receipt verifier/parser differs from frozen pins")
for module, expected in publication["direct_dependency_source_pin"].items():
    require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_']*)+", module), "Unsafe dependency name")
    require(hashes[module] == expected, "Receipt dependency pin changed: " + module)
    pins["lean/" + module.replace(".", "/") + ".lean"] = expected
for path, expected in pins.items():
    for entries in (source, proof_tree, live):
        require(digest(blob(entries, path)) == expected, "Changed verification input/dependency: " + path)
worktree_pins.update(pins)
require(publication["registry_path"] == REGISTRY and proof_tree.get(REGISTRY) == source.get(REGISTRY)
        and digest(blob(source, REGISTRY)) == publication["registry_sha256"], "Registry pin changed")
worktree_pins[REGISTRY] = publication["registry_sha256"]
require(live.get(GATE12) == GATE12_ENTRY, "Main's distinct inherited Gate12 receipt changed")
previous = publication.get("previous_owned_packet_commit")
baseline = {}
if "previous_owned_packet_commit" in publication:
    require(isinstance(previous, str) and re.fullmatch(r"[0-9a-f]{40}", previous),
            "Previous owned packet must be an exact commit identity")
    require(commit(previous) == previous, "Previous owned packet is not a commit object")
    git("merge-base", "--is-ancestor", previous, head)
    git("merge-base", "--is-ancestor", previous, main)
    baseline = tree(previous)
owned = owned_sources | {REGISTRY, WORKFLOW}
owned.update(p for p in source if p.startswith((PACKET, CHECKPOINT)))
directories = {str(parent) for p in live for parent in PurePosixPath(p).parents}
for path in owned:
    parsed = PurePosixPath(path)
    require(str(parsed) == path and not parsed.is_absolute() and ".." not in parsed.parts
            and ".git" not in parsed.parts and not any(c in path for c in "\0\r\n\t"), "Unsafe owned path")
    require(source[path][0] in {"100644", "100755"} and source[path][1] == "blob", "Non-file owned entry")
    require(path in live or path not in baseline, "Main deleted a baseline-owned file: " + path)
    require(path not in live or live[path] == source[path] or live[path] == baseline.get(path),
            "Conflicting live-main owned file: " + path)
    require(path not in directories and not any(str(p) in live for p in parsed.parents),
            "Owned file conflicts with main directory structure: " + path)
expected = dict(live)
expected.update({path: source[path] for path in owned})
with tempfile.TemporaryDirectory(prefix="p196-owned-reconcile-") as temporary:
    index = Path(temporary) / "index"
    git("read-tree", main, index=index)
    payload = b"".join((" ".join(source[p]) + "\t" + p + "\0").encode() for p in sorted(owned))
    git("update-index", "-z", "--index-info", data=payload, index=index)
    composed = git("write-tree", index=index).decode().strip()
require(tree(composed) == expected and expected[GATE12] == GATE12_ENTRY, "Exact overlay mismatch")
clean()
require(commit("HEAD") == head and commit("refs/remotes/origin/main") == main, "Snapshot changed during preparation")
message = ("Restore verified nongrowth packet by exact owned files\n\n"
           f"Proof source: {proof}\nOriginal report blob: {source[PACKET + 'verification.json'][2]}\n"
           "Other main files and inherited Gate12 bytes are unchanged.\n"
           "Current-main maintenance and canonical verification remain required.\n")
integrated = git("commit-tree", composed, "-p", head, "-p", main, data=message.encode()).decode().strip()
require(git("show", "-s", "--format=%P", integrated).decode().strip().split() == [head, main], "Parent mismatch")
git("checkout", "--detach", "--no-overwrite-ignore", integrated)
require(commit("HEAD") == integrated and tree("HEAD") == expected, "Checkout tree mismatch")
clean()
for path, expected_hash in worktree_pins.items():
    local = ROOT / path
    require(local.is_file() and not local.is_symlink() and digest(local.read_bytes()) == expected_hash,
            "Checkout changed pinned bytes: " + path)
with env_path.open("a", encoding="utf-8") as stream:
    stream.write("P196_MAIN_BASE=" + main + "\n")
print(json.dumps({"status": "tree_reconciled_pending_existing_gates", "head": integrated,
                  "parents": [head, main], "owned_file_count": len(owned), "proof_source": proof,
                  "source_count": count, "endpoint_count": endpoints,
                  "previous_owned_packet_commit": previous,
                  "gate12_blob": GATE12_ENTRY[2], "new_verification_claimed": False,
                  "remote_publication_performed": False}, sort_keys=True))
