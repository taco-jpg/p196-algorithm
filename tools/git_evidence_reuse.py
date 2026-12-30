#!/usr/bin/env python3
"""Verify or restore new evidence references to immutable, retained Git blobs.

This opt-in format records byte custody, never compiler acceptance. It does not
modify the source checkout, fetch objects, create refs, or delete old evidence.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path, PurePosixPath

SCHEMA = "p196-git-evidence-reuse-v1"
REPOSITORY = "taco-jpg/p196-algorithm"
BLOCK = 1 << 20
MAX_MANIFEST = 2 << 20
SHA1 = re.compile(r"[0-9a-f]{40}")
SHA256 = re.compile(r"[0-9a-f]{64}")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def exact_fields(value, fields):
    require(isinstance(value, dict) and set(value) == set(fields.split()),
            "unexpected manifest fields")


def unique_object(pairs):
    value = dict(pairs)
    require(len(value) == len(pairs), "duplicate JSON key")
    return value


def safe_path(value):
    require(isinstance(value, str) and value
            and not value.startswith("/") and not re.search(r'[:\\\x00-\x1f\x7f]', value)
            and all(part.casefold() not in ("", ".", "..", ".git") for part in value.split("/")),
            "unsafe relative path")
    return value


def git_env():
    env = {key: val for key, val in os.environ.items() if not key.startswith("GIT_")}
    return dict(env, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="",
                GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                GIT_LITERAL_PATHSPECS="1", GIT_TERMINAL_PROMPT="0")


def git(root, *args):
    return subprocess.check_output(["git", "--no-replace-objects", *args],
                                   cwd=root, env=git_env(), stderr=subprocess.PIPE)


def validate(manifest):
    exact_fields(manifest, "schema repository source_ref source_commit command toolchain entries")
    require(manifest["schema"] == SCHEMA and manifest["repository"] == REPOSITORY,
            "unknown schema or repository")
    ref = manifest["source_ref"]
    commit = manifest["source_commit"]
    require(isinstance(ref, str) and ref.startswith("refs/tags/"), "a retained Git tag is required")
    require(isinstance(commit, str) and SHA1.fullmatch(commit), "exact source commit required")
    for key in ("command", "toolchain"):
        require(isinstance(manifest[key], str) and manifest[key].strip(), "missing " + key)
    entries = manifest["entries"]
    require(isinstance(entries, list) and entries, "empty evidence list")
    paths = set()
    for row in entries:
        exact_fields(row, "path source_path mode git_blob sha256 bytes role")
        dest = PurePosixPath(safe_path(row["path"]).casefold())
        require(dest not in paths, "duplicate logical path")
        paths.add(dest)
        safe_path(row["source_path"])
        require(row["mode"] in ("100644", "100755"), "regular Git file required")
        require(isinstance(row["git_blob"], str) and SHA1.fullmatch(row["git_blob"]),
                "invalid Git blob")
        require(isinstance(row["sha256"], str) and SHA256.fullmatch(row["sha256"]),
                "invalid SHA-256")
        require(type(row["bytes"]) is int and row["bytes"] >= 0, "invalid byte length")
        require(isinstance(row["role"], str) and row["role"].strip(), "missing role")
    require(not any(parent in paths for p in paths for parent in p.parents), "file/path collision")


def read_manifest(path):
    with Path(path).open("rb") as stream:
        data = stream.read(MAX_MANIFEST + 1)
    require(len(data) <= MAX_MANIFEST, "manifest too large")
    value = json.loads(data, object_pairs_hook=unique_object)
    validate(value)
    return value


def check_source(root, manifest):
    ref = manifest["source_ref"]
    git(root, "check-ref-format", ref)
    result = git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    require(result == manifest["source_commit"], "retained tag does not resolve to pinned commit")


def lookup(root, commit, path):
    safe_path(path)
    result = git(root, "ls-tree", "-z", commit, "--", path).split(b"\0")
    require(len(result) == 2 and not result[-1], "missing or ambiguous source path")
    meta, name = result[0].split(b"\t", 1)
    mode, kind, blob = meta.decode("ascii").split()
    require(name.decode("utf-8") == path and kind == "blob" and mode in ("100644", "100755"),
            "source path is not an exact regular blob")
    return mode, blob


def payload(root, blob, output=None):
    size = int(git(root, "cat-file", "-s", blob))
    sha = hashlib.sha256()
    git_sha = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    remaining = size
    with subprocess.Popen(["git", "--no-replace-objects", "cat-file", "blob", blob],
                          cwd=root, env=git_env(), stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as proc:
        try:
            while remaining:
                data = proc.stdout.read(min(BLOCK, remaining))
                require(data, "short Git blob")
                sha.update(data)
                git_sha.update(data)
                if output is not None:
                    output.write(data)
                remaining -= len(data)
            require(not proc.stdout.read(1), "oversized Git blob")
            require(proc.wait() == 0, "Git blob read failed")
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
    require(git_sha.hexdigest() == blob, "Git blob bytes mismatch")
    return size, sha.hexdigest()


def verify(root, manifest, destination=None):
    validate(manifest)
    check_source(root, manifest)
    records = []
    cache = {}
    for row in manifest["entries"]:
        mode, blob = lookup(root, manifest["source_commit"], row["source_path"])
        require((mode, blob) == (row["mode"], row["git_blob"]), "Git source identity differs")
        if destination is None:
            if blob not in cache:
                cache[blob] = payload(root, blob)
            actual = cache[blob]
        else:
            path = destination / row["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                actual = payload(root, blob, output)
            path.chmod(0o755 if mode == "100755" else 0o644)
        require(actual == (row["bytes"], row["sha256"]), "payload byte identity differs")
        records.append(dict(row))
    return records


def existing_identity(root, name):
    path = root / safe_path(name)
    require(path.resolve() == path and path.is_file(), "completed input must be a regular file")
    before = path.stat()
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        while data := stream.read(BLOCK):
            sha.update(data)
    after = path.stat()
    require((before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_ino, after.st_size, after.st_mtime_ns), "completed input changed")
    return after.st_size, sha.hexdigest(), ("100755" if after.st_mode & 0o111 else "100644")


def plan(root, input_root, source_ref, source_commit, command, toolchain, requests):
    root, input_root = Path(root).resolve(), Path(input_root).resolve()
    manifest = dict(schema=SCHEMA, repository=REPOSITORY, source_ref=source_ref,
                    source_commit=source_commit, command=command, toolchain=toolchain, entries=[])
    require(isinstance(source_ref, str) and source_ref.startswith("refs/tags/")
            and isinstance(source_commit, str) and SHA1.fullmatch(source_commit), "pinned tag required")
    check_source(root, manifest)
    require(isinstance(requests, list) and requests, "no requested paths")
    for request in requests:
        exact_fields(request, "path source_path role")
        logical, source = safe_path(request["path"]), safe_path(request["source_path"])
        mode, blob = lookup(root, source_commit, source)
        size, sha = payload(root, blob)
        require(existing_identity(input_root, logical) == (size, sha, mode),
                "completed run bytes do not match retained source")
        manifest["entries"].append(dict(path=logical, source_path=source, role=request["role"],
                                        mode=mode, git_blob=blob, sha256=sha, bytes=size))
    validate(manifest)
    return manifest


def restore(root, manifest, destination):
    root, destination = Path(root).resolve(), Path(destination).absolute()
    require(not destination.resolve().is_relative_to(root), "restore outside source repository")
    require(not os.path.lexists(destination), "restore destination exists")
    with tempfile.TemporaryDirectory(dir=destination.parent) as work:
        stage = Path(work) / "stage"
        stage.mkdir(mode=0o700)
        records = verify(root, manifest, stage)
        require(not os.path.lexists(destination), "restore destination exists")
        stage.rename(destination)
    return records


def inspect(name, value, rows, *, root):
    """Narrow opt-in dispatcher hook for audit_checkpoints.py."""
    if not isinstance(value, dict) or value.get("schema") != SCHEMA:
        return None
    result = {"path": name, "schema": SCHEMA, "status": "needs-schema-review",
              "compiler_acceptance_claimed": False}
    try:
        path = Path(root).resolve() / safe_path(name)
        require(path.resolve() == path and path.is_file(), "expected regular manifest file")
        strict_value = read_manifest(path)
        require(strict_value == value, "manifest changed during audit")
        checked = verify(root, strict_value)
        for entry in checked:
            rows.append({"manifest": name, "declared_path": entry["path"],
                         "resolved_path": value["source_commit"] + ":" + entry["source_path"],
                         "snapshot_commit": value["source_commit"], "snapshot_path": entry["source_path"],
                         "bytes": entry["bytes"], "expected_bytes": entry["bytes"],
                         "expected_sha256": entry["sha256"], "actual_sha256": entry["sha256"],
                         "expected_git_blob_sha1": entry["git_blob"], "actual_git_blob_sha1": entry["git_blob"],
                         "role": "git-pinned-evidence:" + entry["role"],
                         "status": "verified-historical-git", "compiler_acceptance_claimed": False,
                         "snapshot_sha256": entry["sha256"], "snapshot_bytes": entry["bytes"],
                         "snapshot_git_blob_sha1": entry["git_blob"]})
        result.update(status="inspected", verified_file_count=len(checked))
    except (ValueError, TypeError, KeyError, OSError, subprocess.SubprocessError) as error:
        result["error"] = str(error)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="local source Git repository")
    sub = parser.add_subparsers(dest="action", required=True)
    create = sub.add_parser("plan")
    create.add_argument("--input-root", type=Path, required=True)
    create.add_argument("--requests", type=Path, required=True)
    for arg in ("source-ref", "source-commit", "command", "toolchain"):
        create.add_argument("--" + arg, required=True)
    for name in ("verify", "restore"):
        check = sub.add_parser(name)
        check.add_argument("manifest", type=Path)
        if name == "restore":
            check.add_argument("destination", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "plan":
            requests = json.loads(args.requests.read_text(), object_pairs_hook=unique_object)
            document = plan(args.repo, args.input_root, args.source_ref, args.source_commit,
                            args.command, args.toolchain, requests)
            encoded = json.dumps(document, indent=2, sort_keys=True) + "\n"
            require(len(encoded.encode()) <= MAX_MANIFEST, "manifest too large")
            print(encoded, end="")
        else:
            document = read_manifest(args.manifest)
            records = (restore(args.repo, document, args.destination) if args.action == "restore"
                       else verify(args.repo, document))
            print(json.dumps({"status": "verified-byte-identity", "files": len(records),
                              "source_commit": document["source_commit"],
                              "compiler_acceptance_claimed": False}, sort_keys=True))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
