#!/usr/bin/env python3
"""Install the pinned Completion36 runtime without executing a runtime tool."""
from __future__ import annotations
import argparse
import gzip
import hashlib
import json
import os
import posixpath
import shutil
import stat
import sys
import tarfile
import zipfile
from pathlib import Path, PurePosixPath

BLOCK = 1024 * 1024
ARTIFACT_ID = 17860608186
ZIP_BYTES = 560416578
ZIP_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
TAR_BYTES = 559328022
TAR_SHA = "0abff6b8f27b89fd44f5274dadc1f7fb4ac37cad1da065569d1ed94a5a1090a7"
MANIFEST_BYTES = 1087448
MANIFEST_SHA = "5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0"
ROW_COUNT, FILE_COUNT, LINK_COUNT, DIR_COUNT = 5116, 4648, 12, 456
FILE_BYTES = 1829387837
MAX_TAR_BYTES = FILE_BYTES + 64 * BLOCK
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
ROOT = Path("/dev/shm/p196-native-runtime36")
MANIFEST_OUTPUT = Path("/dev/shm/p196-native-runtime36-files_manifest.json")
RECEIPT_OUTPUT = Path("/dev/shm/p196-native-runtime36-install-receipt.json")
IMPLICIT_DIRS = {"checker": 0o755, "checker/.lake": 0o755}
ZIP_NAMES = {"runtime.tar.gz", "files_manifest.json", "export_receipt.json"}
CHECKER_LEAVES = {"checker/lean-toolchain", "checker/lakefile.lean",
                  "checker/lakefile.toml", "checker/lake-manifest.json"}
TOOLS = {"lean4/bin/lean": LEAN_SHA,
         "checker/.lake/build/bin/lean4checker": CHECKER_SHA}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_pairs)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def state_tuple(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)


def hash_stream(stream, expected):
    digest, total = hashlib.sha256(), 0
    for block in iter(lambda: stream.read(BLOCK), b""):
        total += len(block)
        require(total <= expected, "File exceeds exact size")
        digest.update(block)
    require(total == expected, "File is shorter than exact size")
    return digest.hexdigest()


def write_new(path, raw):
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    with os.fdopen(os.open(path, flags, 0o600), "wb") as target:
        target.write(raw)
        target.flush()
        os.fsync(target.fileno())


def clean_path(path):
    name = str(path)
    require(path.is_absolute() and os.path.abspath(name) == name and
            "\\" not in name and "\x00" not in name, "Absolute normalized path required")
    return path


def fresh_output(path):
    require(not os.path.lexists(path), "Prior output is retained; fresh path required: " + str(path))
    for parent in (path.parent, *path.parent.parents):
        mode = parent.lstat().st_mode
        require(stat.S_ISDIR(mode) and not stat.S_ISLNK(mode),
                "Output ancestor must be a real directory: " + str(parent))


def safe_member(name):
    require(isinstance(name, str) and 0 < len(name) <= 4096 and
            "\\" not in name and all(ord(c) >= 32 and ord(c) != 127 for c in name),
            "Invalid archive member name")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name and
            all(x not in ("", ".", "..") for x in name.split("/")),
            "Traversal or noncanonical member: " + name)
    require(name == "lean4" or name.startswith("lean4/") or
            name == "checker/.lake/build" or name.startswith("checker/.lake/build/") or
            name in CHECKER_LEAVES, "Member outside exported roots: " + name)
    return name


def link_scope(name):
    if name == "lean4" or name.startswith("lean4/"):
        return "lean4"
    if name == "checker/.lake/build" or name.startswith("checker/.lake/build/"):
        return "checker/.lake/build"
    return "checker"


def internal_target(name, target):
    require(isinstance(target, str) and 0 < len(target) <= 4096 and
            "\\" not in target and all(ord(c) >= 32 and ord(c) != 127 for c in target) and
            not PurePosixPath(target).is_absolute(), "Only internal relative links are permitted")
    resolved = posixpath.normpath(posixpath.join(posixpath.dirname(name), target))
    scope = link_scope(name)
    require(resolved == scope or resolved.startswith(scope + "/"),
            "Link escapes exported root: " + name)
    return resolved


def resolve_virtual(name, rows, directories):
    todo, parts, count = name.split("/"), [], 0
    while todo:
        part = todo.pop(0)
        if part == ".":
            continue
        if part == "..":
            require(parts, "Link traverses above runtime root")
            parts.pop()
            continue
        parts.append(part)
        current = "/".join(parts)
        row = rows.get(current)
        if row and row["kind"] == "symlink":
            count += 1
            require(count <= LINK_COUNT + 1, "Cyclic or excessive link chain")
            todo = internal_target(current, row["archived_target"]).split("/") + todo
            parts = []
        elif todo:
            require(current in directories, "Link traverses a non-directory: " + current)
    result = "/".join(parts)
    require(result in rows or result in directories, "Link target is absent from manifest closure")
    return result


def validate_manifest(raw):
    require(len(raw) == MANIFEST_BYTES and sha(raw) == MANIFEST_SHA, "Manifest pin differs")
    data = parse_json(raw)
    require(data["schema"] == "p196-pinned-runtime-file-manifest/v1", "Manifest schema differs")
    require(data["toolchain"] == "leanprover/lean4:v4.19.0" and
            data["lean_sha256"] == LEAN_SHA and data["checker_sha256"] == CHECKER_SHA and
            data["checker_commit"] == CHECKER_COMMIT, "Manifest tool identity differs")
    require(data["run"]["GITHUB_RUN_ID"] == "51818078399" and
            data["run"]["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm", "Run context differs")
    require(data["builds"] == data["proof_calls"] == data["tool_executions"] == 0,
            "Export scope is not zero execution")
    require(data["source_gate_status"] in {"PASSED", "FAILED_INDIVIDUAL_RESULTS_PRESERVED",
            "ABORTED_NOT_WHOLE_GATE_ACCEPTED"}, "Original gate was not terminal")
    require(isinstance(data["files"], list) and len(data["files"]) == ROW_COUNT,
            "Manifest count differs")
    rows, counts, total = {}, {"file": 0, "directory": 0, "symlink": 0}, 0
    for row in data["files"]:
        require(isinstance(row, dict), "Manifest row must be an object")
        name = safe_member(row["path"])
        require(name not in rows and name not in IMPLICIT_DIRS, "Duplicate or implicit manifest row")
        kind, mode = row["kind"], row["mode"]
        require(kind in counts and type(mode) is int and 0 <= mode <= 0o777, "Invalid kind or mode")
        keys = {"path", "kind", "mode"}
        if kind == "file":
            require(set(row) == keys | {"bytes", "sha256"}, "Unexpected file fields")
            require(type(row["bytes"]) is int and 0 <= row["bytes"] <= FILE_BYTES, "Invalid size")
            require(isinstance(row["sha256"], str) and len(row["sha256"]) == 64 and
                    all(c in "0123456789abcdef" for c in row["sha256"]), "Invalid digest")
            total += row["bytes"]
        elif kind == "directory":
            require(set(row) == keys, "Unexpected directory fields")
        else:
            require(set(row) == keys | {"source_target", "archived_target"},
                    "Unexpected link fields")
            require(mode == 0o777 and isinstance(row["source_target"], str), "Unsupported link mode")
            internal_target(name, row["archived_target"])
        rows[name] = row
        counts[kind] += 1
    require(counts == {"file": FILE_COUNT, "directory": DIR_COUNT, "symlink": LINK_COUNT}
            and total == FILE_BYTES, "Manifest type counts or bytes differ")
    directories = {name for name, row in rows.items() if row["kind"] == "directory"} | set(IMPLICIT_DIRS)
    for name in rows:
        parent = posixpath.dirname(name)
        while parent:
            require(parent in directories, "Unlisted or non-directory ancestor: " + parent)
            parent = posixpath.dirname(parent)
    for name, row in rows.items():
        if row["kind"] == "symlink":
            target = resolve_virtual(internal_target(name, row["archived_target"]), rows, directories)
            scope = link_scope(name)
            require(target == scope or target.startswith(scope + "/"), "Link chain escapes root")
    for name, digest in TOOLS.items():
        require(name in rows and rows[name]["kind"] == "file" and
                rows[name]["sha256"] == digest and rows[name]["mode"] & 0o111,
                "Pinned executable is absent or differs")
    return data, rows, directories


def zip_entries(archive):
    infos = archive.infolist()
    require(len(infos) == len(ZIP_NAMES) and {x.filename for x in infos} == ZIP_NAMES,
            "Outer ZIP inventory differs or contains duplicates")
    result = {}
    for info in infos:
        require(not info.is_dir() and not (info.flag_bits & 1), "Encrypted or directory ZIP member")
        require(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG), "Special ZIP member")
        require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                "Unexpected ZIP compression")
        result[info.filename] = info
    require(result["runtime.tar.gz"].file_size == TAR_BYTES and
            result["files_manifest.json"].file_size == MANIFEST_BYTES and
            0 < result["export_receipt.json"].file_size <= 65536, "Inner ZIP sizes differ")
    return result


def read_small(archive, info, limit):
    require(info.file_size <= limit, "Small ZIP member exceeds bound")
    with archive.open(info, "r") as stream:
        raw = stream.read(limit + 1)
        require(len(raw) == info.file_size and len(raw) <= limit and stream.read(1) == b"",
                "ZIP size or CRC completion differs")
    return raw


class HashingReader:
    def __init__(self, stream):
        self.stream, self.count, self.digest = stream, 0, hashlib.sha256()

    def read(self, size=-1):
        require(size >= 0, "Unbounded compressed read is forbidden")
        block = self.stream.read(size)
        self.count += len(block)
        require(self.count <= TAR_BYTES, "Compressed runtime exceeds exact size")
        self.digest.update(block)
        return block


class BoundedReader:
    def __init__(self, stream):
        self.stream, self.count = stream, 0

    def read(self, size=-1):
        require(size >= 0, "Unbounded decompressed read is forbidden")
        block = self.stream.read(size)
        self.count += len(block)
        require(self.count <= MAX_TAR_BYTES, "Decompressed tar resource limit exceeded")
        return block


def check_tar_member(member, row):
    kind = {"file": tarfile.REGTYPE, "directory": tarfile.DIRTYPE, "symlink": tarfile.SYMTYPE}[row["kind"]]
    require(member.type == kind and not member.issparse(),
            "Special, sparse, hardlink or mismatched tar member: " + member.name)
    require(member.mode == row["mode"] and member.uid == member.gid == member.mtime == 0 and
            member.uname == member.gname == "", "Tar metadata differs")
    require(set(member.pax_headers) <= {"path", "linkpath"}, "Unexpected extended tar metadata")
    if row["kind"] == "file":
        require(member.size == row["bytes"] and not member.linkname, "Tar file metadata differs")
    elif row["kind"] == "symlink":
        require(member.size == 0 and member.linkname == row["archived_target"], "Tar link differs")
    else:
        require(member.size == 0 and not member.linkname, "Tar directory metadata differs")


def chmod_directory(path, mode):
    descriptor = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        require(stat.S_ISDIR(os.fstat(descriptor).st_mode), "Mode target is not a directory")
        os.fchmod(descriptor, mode)
    finally:
        os.close(descriptor)


def install_tar(archive, info, root, rows, directories, report):
    for name in sorted(directories, key=lambda p: (p.count("/"), p)):
        root.joinpath(*name.split("/")).mkdir(mode=0o700)
    seen, links, file_bytes = set(), [], 0
    with archive.open(info, "r") as stream:
        hashed = HashingReader(stream)
        with gzip.GzipFile(fileobj=hashed, mode="rb") as expanded:
            bounded = BoundedReader(expanded)
            with tarfile.open(fileobj=bounded, mode="r|") as tape:
                for member in tape:
                    require(len(seen) < ROW_COUNT, "Extra tar entry")
                    name = safe_member(member.name)
                    require(name in rows and name not in seen, "Extra or duplicate tar member: " + name)
                    row = rows[name]
                    check_tar_member(member, row)
                    report["current_member"] = name
                    target = root.joinpath(*name.split("/"))
                    if row["kind"] == "file":
                        data = tape.extractfile(member)
                        require(data is not None, "Tar file has no content")
                        digest, count = hashlib.sha256(), 0
                        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
                        with data, os.fdopen(os.open(target, flags, 0o600), "wb") as output:
                            for block in iter(lambda: data.read(BLOCK), b""):
                                count += len(block)
                                require(count <= row["bytes"], "Tar file exceeds manifest size")
                                output.write(block)
                                digest.update(block)
                            require(count == row["bytes"] and digest.hexdigest() == row["sha256"],
                                    "Tar file content differs: " + name)
                            output.flush()
                            os.fchmod(output.fileno(), row["mode"])
                            os.fsync(output.fileno())
                        file_bytes += count
                        require(file_bytes <= FILE_BYTES, "Installed regular-byte limit exceeded")
                    elif row["kind"] == "symlink":
                        links.append((name, row["archived_target"]))
                    seen.add(name)
                    report["processed_manifest_entries"] = len(seen)
                    report["written_regular_bytes"] = file_bytes
            for block in iter(lambda: bounded.read(BLOCK), b""):
                require(not any(block), "Nonzero trailing data after tar termination")
            report["decompressed_tar_bytes"] = bounded.count
        require(hashed.read(1) == b"" and hashed.count == TAR_BYTES and
                hashed.digest.hexdigest() == TAR_SHA, "Runtime gzip digest or size differs")
        report["runtime_tar_sha256"] = hashed.digest.hexdigest()
    require(seen == set(rows) and file_bytes == FILE_BYTES, "Missing tar members or regular bytes")
    for name, target in links:
        os.symlink(target, root.joinpath(*name.split("/")))
    for name in sorted(directories, key=lambda p: (-p.count("/"), p)):
        mode = rows[name]["mode"] if name in rows else IMPLICIT_DIRS[name]
        chmod_directory(root.joinpath(*name.split("/")), mode)
    chmod_directory(root, 0o755)


def inspect_tree(root, rows, directories):
    actual, stack = {}, [(root, "")]
    while stack:
        parent, prefix = stack.pop()
        with os.scandir(parent) as entries:
            for entry in entries:
                name = prefix + entry.name
                require(name not in actual and len(actual) < ROW_COUNT + 2,
                        "Duplicate or extra installed entry")
                state = entry.stat(follow_symlinks=False)
                mode, path = stat.S_IMODE(state.st_mode), Path(entry.path)
                if stat.S_ISDIR(state.st_mode):
                    require(name in directories, "Unexpected installed directory: " + name)
                    expected = rows[name]["mode"] if name in rows else IMPLICIT_DIRS[name]
                    require(mode == expected, "Installed directory mode differs")
                    actual[name] = {"path": name, "kind": "directory", "mode": mode,
                                    "implicit": name in IMPLICIT_DIRS}
                    stack.append((path, name + "/"))
                elif stat.S_ISREG(state.st_mode):
                    require(name in rows and rows[name]["kind"] == "file", "Unexpected installed file")
                    row = rows[name]
                    require(mode == row["mode"] and state.st_size == row["bytes"],
                            "Installed file mode or size differs")
                    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
                        before = os.fstat(stream.fileno())
                        require(state_tuple(before) == state_tuple(state), "File changed before verification")
                        digest = hash_stream(stream, row["bytes"])
                        require(state_tuple(before) == state_tuple(os.fstat(stream.fileno())),
                                "File changed during verification")
                    require(digest == row["sha256"], "Installed file digest differs: " + name)
                    actual[name] = {"path": name, "kind": "file", "mode": mode,
                                    "bytes": row["bytes"], "sha256": digest}
                elif stat.S_ISLNK(state.st_mode):
                    require(name in rows and rows[name]["kind"] == "symlink", "Unexpected installed link")
                    row, target = rows[name], os.readlink(path)
                    require(mode == row["mode"] and target == row["archived_target"],
                            "Installed link target or mode differs")
                    resolved = path.resolve(strict=True)
                    scope = root.joinpath(*link_scope(name).split("/"))
                    require(resolved == scope or resolved.is_relative_to(scope),
                            "Installed link escapes its exported root")
                    actual[name] = {"path": name, "kind": "symlink", "mode": mode,
                                    "archived_target": target,
                                    "resolved_path": resolved.relative_to(root).as_posix()}
                else:
                    raise ValueError("Special installed filesystem entry: " + name)
    require(set(actual) == set(rows) | set(IMPLICIT_DIRS), "Installed tree has extra or missing entries")
    for name, digest in TOOLS.items():
        require(actual[name]["kind"] == "file" and actual[name]["sha256"] == digest,
                "Installed executable digest differs")
    return [actual[name] for name in sorted(actual)]


def install(args, report):
    source = clean_path(args.runtime_zip)
    root = clean_path(args.output)
    manifest_output = clean_path(args.manifest_output)
    receipt = clean_path(args.receipt)
    require(root == ROOT, "Runtime root must be the reviewed /dev/shm path")
    require(len({str(p) for p in (source, root, manifest_output, receipt)}) == 4,
            "Installer paths must be distinct")
    require(not source.is_relative_to(root) and not manifest_output.is_relative_to(root) and
            not receipt.is_relative_to(root), "Input and metadata must be outside runtime tree")
    for path in (root, manifest_output, receipt):
        fresh_output(path)
    report["receipt_path_validated"] = True
    report.update(output=str(root), manifest_output=str(manifest_output),
                  input_zip=str(source), stage="VERIFY_OUTER_ZIP")
    with os.fdopen(os.open(source, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        original = os.fstat(stream.fileno())
        require(stat.S_ISREG(original.st_mode) and original.st_size == ZIP_BYTES,
                "Runtime input must be the exact regular ZIP")
        require(hash_stream(stream, ZIP_BYTES) == ZIP_SHA, "Outer runtime ZIP digest differs")
        stream.seek(0)
        with zipfile.ZipFile(stream, "r") as archive:
            infos = zip_entries(archive)
            raw_manifest = read_small(archive, infos["files_manifest.json"], MANIFEST_BYTES)
            manifest, rows, directories = validate_manifest(raw_manifest)
            exported = parse_json(read_small(archive, infos["export_receipt.json"], 65536))
            require(exported["schema"] == "p196-optional-runtime-export/v1" and
                    exported["status"] == "EXPORTED_EXISTING_PINNED_RUNTIME_ONLY" and
                    exported["archive_sha256"] == TAR_SHA and exported["archive_bytes"] == TAR_BYTES and
                    exported["files_manifest_sha256"] == MANIFEST_SHA and
                    exported["file_count"] == ROW_COUNT, "Original export receipt differs")
            require(exported["proof_execution"] is False and
                    exported["builds"] == exported["tool_executions"] ==
                    exported["intake_imports"] == exported["p196_accepted_object_reads"] == 0,
                    "Original exporter execution scope differs")
            require(shutil.disk_usage(root.parent).free >= FILE_BYTES + MANIFEST_BYTES + 32 * BLOCK,
                    "Insufficient space for exact runtime and retained evidence")
            report["stage"] = "INSTALL_EXACT_MANIFEST_MEMBERS"
            root.mkdir(mode=0o700)
            write_new(manifest_output, raw_manifest)
            report.update(files_manifest_sha256=sha(raw_manifest),
                          files_manifest_bytes=len(raw_manifest))
            install_tar(archive, infos["runtime.tar.gz"], root, rows, directories, report)
        require(state_tuple(original) == state_tuple(os.fstat(stream.fileno())),
                "Input ZIP changed during installation")
    report["stage"] = "VERIFY_INSTALLED_TREE"
    installed = inspect_tree(root, rows, directories)
    report.update(
        installed_entries=installed, installed_tree_sha256=sha(encoded(installed)),
        installed_entry_count=len(installed), manifest_entry_count=len(rows),
        implicit_directories=IMPLICIT_DIRS, regular_file_count=FILE_COUNT,
        symlink_count=LINK_COUNT, manifest_directory_count=DIR_COUNT,
        regular_file_bytes=FILE_BYTES,
        lean={"path": str(root / "lean4/bin/lean"), "sha256": LEAN_SHA},
        checker={"path": str(root / "checker/.lake/build/bin/lean4checker"), "sha256": CHECKER_SHA},
        source_run=manifest["run"], source_gate_sha256=manifest["source_gate_sha256"],
        source_plan_sha256=manifest["source_plan_sha256"], stage="COMPLETE",
        installation_verified=True,
        status="PASS_EXACT_PINNED_RUNTIME_INSTALLED_WITHOUT_EXECUTION",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runtime-zip", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=ROOT)
    parser.add_argument("--manifest-output", type=Path, default=MANIFEST_OUTPUT)
    parser.add_argument("--receipt", type=Path, default=RECEIPT_OUTPUT)
    args = parser.parse_args()
    report = {
        "schema": "p196-runtime36-exact-installation/v1",
        "status": "INITIALIZING", "stage": "PREFLIGHT",
        "runtime_artifact_id": ARTIFACT_ID,
        "runtime_zip_bytes": ZIP_BYTES, "runtime_zip_sha256": ZIP_SHA,
        "expected_runtime_tar_bytes": TAR_BYTES, "expected_runtime_tar_sha256": TAR_SHA,
        "expected_files_manifest_bytes": MANIFEST_BYTES, "expected_files_manifest_sha256": MANIFEST_SHA,
        "processed_manifest_entries": 0, "written_regular_bytes": 0,
        "tool_executions": 0, "tool_builds": 0, "proof_calls": 0, "intake_calls": 0,
        "p196_accepted_object_reads": 0, "network_calls": 0,
        "partial_failure_output_preserved": True, "automatic_restart": False,
        "accepted_count_changed": False, "installation_verified": False,
    }
    code = 0
    try:
        install(args, report)
    except BaseException as error:
        report.update(status="FAILED_PARTIAL_INSTALLATION_PRESERVED",
                      error_class=type(error).__name__, error=str(error))
        code = 1
    if report.get("receipt_path_validated"):
        try:
            write_new(args.receipt, encoded(report))
        except BaseException as error:
            report.update(status="FAILED_RECEIPT_WRITE_OUTPUT_PRESERVED",
                          receipt_write_error_class=type(error).__name__,
                          receipt_write_error=str(error))
            code = 1
    print(json.dumps({k: v for k, v in report.items() if k != "installed_entries"}, sort_keys=True))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
