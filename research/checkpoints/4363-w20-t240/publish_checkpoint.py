#!/usr/bin/env python3
"""Hash-checked snapshot transport, without solver or proof interpretation.

Uses only the checkout's existing Git authentication. No token argument,
environment-variable lookup, or credential-file read is implemented.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

BRANCH = "research/4363-w20-cloud-progress"
PREFIX = "research/checkpoints/4363-w20-cloud-progress/runs/"
OID = re.compile(r"[0-9a-f]{40}")
SHA = re.compile(r"[0-9a-f]{64}")
RUN = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}")
CHUNK = 1024 * 1024

class PublishError(Exception):
    def __init__(self, code: str, **details):
        super().__init__(code)
        self.code, self.details = code, details

def require(ok: bool, code: str, **details):
    if not ok:
        raise PublishError(code, **details)

def relative_parts(value: str) -> tuple[str, ...]:
    require(isinstance(value, str) and bool(value), "invalid_relative_path")
    require(not value.startswith("/") and "\\" not in value, "invalid_relative_path")
    parts = tuple(value.split("/"))
    require(all(p not in ("", ".", "..") and p.casefold() != ".git" for p in parts),
            "unsafe_path_component")
    require(all(not any(ord(c) < 32 or ord(c) == 127 for c in p)
                and not p.endswith((" ", ".")) for p in parts), "unsafe_filename")
    return parts

def absolute_path(value: str) -> Path:
    require(isinstance(value, str) and value.startswith("/"), "absolute_path_required")
    if value != "/":
        relative_parts(value[1:])
    return Path(value)

def open_directory(path: Path) -> int:
    fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        for part in path.parts[1:]:
            nxt = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW |
                          os.O_CLOEXEC, dir_fd=fd)
            os.close(fd)
            fd = nxt
        return fd
    except BaseException:
        os.close(fd)
        raise

def open_source(root: Path, source: str) -> int:
    path = absolute_path(source)
    require(path != root and path.is_relative_to(root), "source_outside_snapshot_root")
    parts = relative_parts(path.relative_to(root).as_posix())
    fd = open_directory(root)
    try:
        for part in parts[:-1]:
            nxt = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW |
                          os.O_CLOEXEC, dir_fd=fd)
            os.close(fd)
            fd = nxt
        out = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK |
                      os.O_CLOEXEC, dir_fd=fd)
        try:
            require(stat.S_ISREG(os.fstat(out).st_mode), "source_not_regular")
            return out
        except BaseException:
            os.close(out)
            raise
    finally:
        os.close(fd)

def signature(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "duplicate_json_key")
        out[key] = value
    return out

def git_command(repo: Path, args: list[str], hooks: Path):
    return ["git", "--literal-pathspecs", "-C", str(repo),
            "-c", "core.hooksPath=" + str(hooks),
            "-c", "core.autocrlf=false", *args]

def git(repo: Path, args: list[str], *, hooks: Path, check=True, input_bytes=None):
    try:
        result = subprocess.run(git_command(repo, args, hooks), input=input_bytes,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    except subprocess.TimeoutExpired:
        raise PublishError("git_timeout", operation=args[0]) from None
    if check and result.returncode:
        raise PublishError("git_command_failed", operation=args[0],
                           returncode=result.returncode)
    return result

def remote_head(repo, remote, ref, hooks):
    output = git(repo, ["ls-remote", "--refs", remote, ref], hooks=hooks).stdout
    rows = output.decode("ascii").splitlines()
    require(len(rows) <= 1, "ambiguous_remote_ref")
    if not rows:
        return None
    fields = rows[0].split()
    require(len(fields) == 2 and fields[1] == ref and OID.fullmatch(fields[0]),
            "invalid_remote_advertisement")
    return fields[0]

def read_manifest(root: Path, path: str):
    with os.fdopen(open_source(root, path), "rb") as stream:
        before = os.fstat(stream.fileno())
        require(before.st_size <= 16 * CHUNK, "manifest_too_large")
        raw = stream.read()
        require(signature(before) == signature(os.fstat(stream.fileno())),
                "manifest_changed_while_reading")
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
        parse_constant=lambda _: (_ for _ in ()).throw(PublishError("nonfinite_json")))
    require(isinstance(value, dict), "manifest_not_object")
    run = value.get("run_id")
    require(isinstance(run, str) and RUN.fullmatch(run), "invalid_run_id")
    require(isinstance(value.get("source_commit"), str) and
            OID.fullmatch(value["source_commit"]), "invalid_source_commit")
    entries = value.get("files")
    require(isinstance(entries, list) and bool(entries), "empty_file_manifest")
    prefix = PREFIX + run + "/"
    seen = set()
    for entry in entries:
        require(isinstance(entry, dict), "invalid_file_entry")
        source, destination = entry.get("source"), entry.get("destination")
        absolute_path(source)
        relative_parts(destination)
        require(destination.startswith(prefix), "destination_outside_run")
        require(destination[len(prefix):].split("/")[0] != "_publisher_manifests",
                "reserved_manifest_destination")
        require(destination not in seen, "duplicate_destination")
        seen.add(destination)
        require(isinstance(entry.get("sha256"), str) and SHA.fullmatch(entry["sha256"]),
                "invalid_file_hash")
        require(type(entry.get("bytes")) is int and entry["bytes"] >= 0, "invalid_file_size")
    return value, raw

def stage_sources(root, entries, staging):
    staged = []
    for number, entry in enumerate(entries):
        target = staging / str(number)
        digest = hashlib.sha256()
        size = 0
        with os.fdopen(open_source(root, entry["source"]), "rb") as inp, target.open("xb") as out:
            before = os.fstat(inp.fileno())
            require(before.st_size == entry["bytes"], "file_size_mismatch")
            while chunk := inp.read(CHUNK):
                out.write(chunk)
                digest.update(chunk)
                size += len(chunk)
            require(signature(before) == signature(os.fstat(inp.fileno())),
                    "source_changed_while_reading")
            out.flush()
            os.fsync(out.fileno())
        require(size == entry["bytes"], "file_size_mismatch")
        require(digest.hexdigest() == entry["sha256"], "file_hash_mismatch")
        staged.append((entry["destination"], target, entry["sha256"], size))
    return staged

def copy_new(worktree, relative, source, expected_hash, expected_size):
    parts = relative_parts(relative)
    fd = open_directory(worktree)
    try:
        for part in parts[:-1]:
            try:
                os.mkdir(part, mode=0o755, dir_fd=fd)
            except FileExistsError:
                pass
            nxt = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW |
                          os.O_CLOEXEC, dir_fd=fd)
            os.close(fd)
            fd = nxt
        outfd = os.open(parts[-1], os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                        os.O_NOFOLLOW | os.O_CLOEXEC, 0o644, dir_fd=fd)
        digest, size = hashlib.sha256(), 0
        with os.fdopen(outfd, "wb") as out, source.open("rb") as inp:
            while chunk := inp.read(CHUNK):
                out.write(chunk)
                digest.update(chunk)
                size += len(chunk)
            out.flush()
            os.fsync(out.fileno())
        require(size == expected_size and digest.hexdigest() == expected_hash,
                "worktree_copy_mismatch")
    finally:
        os.close(fd)

def blob_digest(repo, oid, hooks):
    proc = subprocess.Popen(git_command(repo, ["cat-file", "blob", oid], hooks),
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    digest, size = hashlib.sha256(), 0
    assert proc.stdout is not None
    with proc.stdout:
        while chunk := proc.stdout.read(CHUNK):
            digest.update(chunk)
            size += len(chunk)
    require(proc.wait(timeout=60) == 0, "index_blob_read_failed")
    return digest.hexdigest(), size

def verify_index(worktree, staged, hooks):
    paths = [row[0] for row in staged]
    raw = git(worktree, ["diff", "--cached", "--name-status", "--no-renames", "-z"],
              hooks=hooks).stdout.split(b"\0")
    require(raw[-1] == b"", "invalid_staged_diff")
    raw.pop()
    require(len(raw) == 2 * len(paths), "unexpected_staged_changes")
    changes = [(raw[i], raw[i+1].decode("utf-8")) for i in range(0, len(raw), 2)]
    require(all(kind == b"A" for kind, _ in changes) and
            {path for _, path in changes} == set(paths), "unexpected_staged_changes")
    records = git(worktree, ["ls-files", "--stage", "-z", "--", *paths],
                  hooks=hooks).stdout.split(b"\0")
    require(records[-1] == b"", "invalid_index_inventory")
    records.pop()
    expected = {name: (sha, size) for name, _, sha, size in staged}
    found = set()
    for record in records:
        metadata, raw_path = record.split(b"\t", 1)
        mode, oid, stage = metadata.decode("ascii").split()
        name = raw_path.decode("utf-8")
        require(mode == "100644" and stage == "0" and name in expected and
                name not in found and OID.fullmatch(oid), "invalid_index_entry")
        require(blob_digest(worktree, oid, hooks) == expected[name], "index_blob_mismatch")
        found.add(name)
    require(found == set(expected), "missing_index_entry")

HOOK_BODY = """import sys
rows = sys.stdin.read().splitlines()
ok = len(rows) == 1
if ok:
    fields = rows[0].split()
    ok = (len(fields) == 4 and fields[1] == expected["new"]
          and fields[2] == expected["ref"] and fields[3] == expected["old"])
if not ok:
    sys.stderr.write("checkpoint expected-head guard rejected push\\n")
    raise SystemExit(1)
"""

def make_push_hook(directory, ref, expected_head, new_head):
    directory.mkdir()
    target = directory / "pre-push"
    config = {"ref": ref, "old": expected_head or "0" * 40, "new": new_head}
    target.write_text("#!/usr/bin/env python3\nexpected = " + repr(config) + "\n" +
                      HOOK_BODY, encoding="utf-8")
    target.chmod(0o700)

def publish(args):
    require(args.branch == BRANCH, "branch_not_dedicated_checkpoint_branch")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", args.remote) is not None,
            "invalid_remote_name")
    require(args.expected_head == "absent" or OID.fullmatch(args.expected_head),
            "invalid_expected_head")
    require(not any(key in os.environ for key in
        ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
         "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES")),
        "repository_override_environment_present")
    expected = None if args.expected_head == "absent" else args.expected_head
    base = expected or args.base_commit
    require(isinstance(base, str) and OID.fullmatch(base), "base_commit_required")
    repo = absolute_path(args.repo).resolve(strict=True)
    root = absolute_path(args.snapshot_root)
    scratch = Path(args.scratch_root or tempfile.gettempdir()).resolve(strict=True)
    require(not scratch.is_relative_to(repo) and not scratch.is_relative_to(root),
            "scratch_inside_source_tree")
    ref = "refs/heads/" + BRANCH
    manifest, raw_manifest = read_manifest(root, args.manifest)
    manifest_hash = hashlib.sha256(raw_manifest).hexdigest()
    with tempfile.TemporaryDirectory(prefix="p196-checkpoint-", dir=scratch) as temporary:
        temp = Path(temporary)
        empty_hooks, staging, worktree = temp/"empty-hooks", temp/"staging", temp/"worktree"
        empty_hooks.mkdir()
        staging.mkdir()
        staged = stage_sources(root, manifest["files"], staging)
        saved_manifest = staging/"manifest"
        saved_manifest.write_bytes(raw_manifest)
        manifest_destination = (PREFIX + manifest["run_id"] +
            "/_publisher_manifests/" + manifest_hash + ".json")
        staged.append((manifest_destination, saved_manifest, manifest_hash, len(raw_manifest)))
        top = git(repo, ["rev-parse", "--show-toplevel"], hooks=empty_hooks).stdout.decode().strip()
        require(Path(top).resolve() == repo, "repo_root_required")
        require(remote_head(repo, args.remote, ref, empty_hooks) == expected,
                "remote_head_mismatch")
        exists = git(repo, ["cat-file", "-e", base+"^{commit}"], hooks=empty_hooks, check=False)
        if exists.returncode:
            fetch_source = ref if expected else base
            git(repo, ["fetch", "--no-tags", "--no-write-fetch-head", "--refmap=",
                       args.remote, fetch_source], hooks=empty_hooks)
            git(repo, ["cat-file", "-e", base+"^{commit}"], hooks=empty_hooks)
            require(remote_head(repo, args.remote, ref, empty_hooks) == expected,
                    "remote_head_changed_during_fetch")
        created, attempted_push = False, False
        new_head = None
        receipt = {}
        try:
            git(repo, ["worktree", "add", "--detach", "--no-checkout", str(worktree), base],
                hooks=empty_hooks)
            created = True
            git(worktree, ["read-tree", "--reset", base], hooks=empty_hooks)
            paths = [item[0] for item in staged]
            occupied = git(worktree, ["ls-files", "-z", "--", *paths], hooks=empty_hooks).stdout
            require(not occupied, "immutable_destination_already_tracked")
            for destination, source, digest, size in staged:
                copy_new(worktree, destination, source, digest, size)
            git(worktree, ["add", "--", *paths], hooks=empty_hooks)
            verify_index(worktree, staged, empty_hooks)
            git(worktree, ["-c", "user.name=P196 checkpoint publisher",
                "-c", "user.email=p196-checkpoint@users.noreply.github.com",
                "-c", "commit.gpgsign=false", "commit", "--quiet", "--no-gpg-sign",
                "-m", "[skip ci] checkpoint " + manifest["run_id"] + " " + manifest_hash[:12]],
                hooks=empty_hooks)
            new_head = git(worktree, ["rev-parse", "HEAD"], hooks=empty_hooks).stdout.decode().strip()
            parents = git(worktree, ["rev-list", "--parents", "-n", "1", new_head],
                          hooks=empty_hooks).stdout.decode().split()
            require(parents == [new_head, base], "unexpected_commit_parent")
            require(remote_head(repo, args.remote, ref, empty_hooks) == expected,
                    "remote_head_changed_before_push")
            push_hooks = temp/"push-hooks"
            make_push_hook(push_hooks, ref, expected, new_head)
            attempted_push = True
            git(worktree, ["push", "--porcelain", args.remote, new_head+":"+ref], hooks=push_hooks)
            require(remote_head(repo, args.remote, ref, empty_hooks) == new_head,
                    "remote_head_changed_after_push")
            receipt.update(status="PUBLISHED", branch=BRANCH, expected_head=expected,
                base_commit=base, new_head=new_head, manifest_sha256=manifest_hash,
                manifest_destination=manifest_destination, source_commit=manifest["source_commit"],
                files=[{"destination": p, "sha256": h, "bytes": n} for p, _, h, n in staged],
                force_push=False, advertised_head_guard=True, native_state_claim=False)
            return receipt
        except PublishError as error:
            if new_head:
                error.details["candidate_commit"] = new_head
            error.details["push_attempted"] = attempted_push
            raise
        finally:
            if created:
                try:
                    clean = git(repo, ["worktree", "remove", "--force", str(worktree)],
                                hooks=empty_hooks, check=False)
                    receipt["worktree_cleanup"] = "REMOVED" if clean.returncode == 0 else "FAILED"
                except Exception:
                    receipt["worktree_cleanup"] = "FAILED"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--snapshot-root", required=True)
    parser.add_argument("--expected-head", required=True, help="Exact SHA1 or absent")
    parser.add_argument("--base-commit", help="Immutable starting commit if branch is absent")
    parser.add_argument("--branch", default=BRANCH, choices=[BRANCH])
    parser.add_argument("--remote", default="origin")
    parser.add_argument("--scratch-root")
    args = parser.parse_args()
    try:
        result = publish(args)
    except PublishError as error:
        print(json.dumps({"status": "PUBLICATION_ERROR", "error": error.code,
                          **error.details}, sort_keys=True), flush=True)
        return 1
    except (OSError, ValueError, TypeError) as error:
        print(json.dumps({"status": "PUBLICATION_ERROR", "error": type(error).__name__,
                          "errno": getattr(error, "errno", None)}, sort_keys=True), flush=True)
        return 1
    print(json.dumps(result, sort_keys=True), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
