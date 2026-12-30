"""Compact completed empty runtime outputs using the existing Git reuse schema."""
import csv
import hashlib
import json
from pathlib import Path
import posixpath
import subprocess
import sys

import audit_checkpoints
import git_evidence_reuse as evidence

root = Path.cwd()
selection = json.loads(Path(sys.argv[1]).read_bytes())
proof = Path("docs/audit/history/subject_organization_snapshot_bindings.json")
bindings = json.loads(proof.read_bytes())
snapshot = bindings["snapshot"]
keys = {(row["manifest"], row["declared_path"], row["role"]) for row in bindings["bindings"]}
source_commit = "0d83341252c10cd8648628beb419f62e83c37ae7"
source_ref = "refs/tags/p196-cp434-exact-retained-snapshot-20261230T023300Z"
empty_blob = "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
empty_sha = hashlib.sha256(b"").hexdigest()

def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args], stderr=subprocess.DEVNULL)

with Path("docs/audit/original-tree.tsv").open(newline="") as stream:
    baseline = {row["original_path"] for row in csv.DictReader(stream, delimiter="\t")}
curated = Path("docs/catalog/coverage_annotations.json").read_text()
archive_tree = git("ls-tree", "-r", "-z", source_commit).split(b"\0")
archive_entries = set(archive_tree)
tracked = set(git("ls-files", "-z").decode().split("\0"))
paths = {p for p in selection if p in tracked and p not in baseline and p not in curated
         and ("100644 blob " + empty_blob + "\t" + p).encode() in archive_entries
         and not Path(p).is_symlink() and Path(p).read_bytes() == b""}
pending = {p: [] for p in paths}
raw_manifests = {}
for row in audit_checkpoints.run()["records"]:
    current = posixpath.normpath(row.get("resolved_path", ""))
    if current not in paths:
        continue
    name = row["manifest"]
    expected = row.get("expected_sha256") or row.get("expected_git_blob_sha1")
    if expected not in {empty_sha, empty_blob}:
        paths.remove(current)
        continue
    if name not in raw_manifests:
        try:
            old = git("show", snapshot + ":" + name)
        except subprocess.CalledProcessError:
            old = None
        actual = Path(name).read_bytes()
        raw_manifests[name] = (actual == old, hashlib.sha256(actual).hexdigest())
    same, identity = raw_manifests[name]
    if not same:
        paths.remove(current)
        continue
    pending[current].append(dict(manifest=name, manifest_sha256=identity,
        declared_path=row["declared_path"], role=row["role"], snapshot_path=current,
        sha256=empty_sha, git_blob=empty_blob, bytes=0))
assert paths, "No exact, recoverable duplicate runtime outputs"
for p in sorted(paths):
    original = ("100644 blob " + empty_blob + "\t" + p + "\n").encode()
    if pending[p] and git("ls-tree", snapshot, "--", p) != original:
        raise ValueError("A declared original is absent from the pinned snapshot: " + p)
    for row in pending[p]:
        key = row["manifest"], row["declared_path"], row["role"]
        if key not in keys:
            bindings["bindings"].append(row)
            keys.add(key)

archive = Path("docs/history/research/runtime-evidence/frozen-empty-output-manifest.json")
archive.parent.mkdir(parents=True, exist_ok=True)
manifest = dict(schema=evidence.SCHEMA, repository=evidence.REPOSITORY,
    source_ref=source_ref, source_commit=source_commit,
    command="Restore exact original zero-byte runtime output receipts in an isolated external directory.",
    toolchain="Historical Git byte identity for empty computation outputs.",
    entries=[dict(path=p, source_path=p, mode="100644", git_blob=empty_blob, sha256=empty_sha,
                  bytes=0, role="archived exact empty runtime output") for p in sorted(paths)])
evidence.validate(manifest)
proof.write_text(json.dumps(bindings, indent=2) + "\n")
archive.write_text(json.dumps(manifest, indent=2) + "\n")
for p in paths:
    Path(p).unlink()
readme = archive.parent / "README.md"
readme.write_text(
    "# Historical computation outputs\n\n"
    f"The [Git restoration manifest]({archive.name}) records {len(paths)} empty output files. "
    "Each entry binds the original path and mode to the same exact zero-byte Git blob. "
    "Copy the complete original paths into an empty directory outside the checkout with:\n\n"
    "```sh\n"
    "python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing\n"
    f"python3 -B tools/git_evidence_reuse.py --repo . restore {archive} /tmp/p196-runtime-evidence\n"
    "```\n")
print(f"Physically removed {len(paths)} exact empty paths and retained {len(selection)-len(paths)} live or unbound receipts.")
