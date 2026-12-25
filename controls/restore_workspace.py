#!/usr/bin/env python3
"""Restore one exact new source-preparation workspace exported by eaaa.

Only verified local checkpoint files are consumed. No download, fetch, checkout,
index regeneration, component application, or native verification is performed.
"""
from __future__ import annotations
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import types

ROOT = Path("/workspace/library-files/.p196-review104")
REPOSITORY = ROOT / "final_union"
EXPORTER = {"git_blob": "eaaa2afa07fce8a7742d45f59418edcff9843356", "bytes": 23550,
            "sha256": "81da48946bf8bcf9e410307348fec3327f76dfa68570e49a278b5e739d601c8b"}
HELPERS = {"git_blob": "81ef9011b7010ac3558b26ac6e7a9583000f0403", "bytes": 69623,
           "sha256": "759bcd8f64ef8d4a711180c912dd4e627900090470e51fd6eecfd9654a3b6454"}
HEAD = "f1456b7c541ac609c61e2124121ae82f9aeb8712"
HEAD_TREE = "442a418d6d6c27117a04800db6d00dfcf32f2279"
SOURCE_TREE = "89f8e643cce4ff8a71b8b151a4cd8b390686ca9b"
SOURCE_SPEC = "f2fe5139d5f2e2919a6edb922c9fd10a1f9dfb6d"
MAP = "docs/history/physical_migration.json"
MAP_ID = {"git_blob": "68520373f2a5ef34561654eb4d65b8aec4a71b91", "bytes": 56438118,
          "sha256": "51408907cfdc47fe6f87fc357d72425f7bf26fda6c07e4d489dbf78c6f14f5f2"}
MATERIALIZATION_RECEIPT = "continuation_preparation_01/materialization/materialization-receipt.json"
EXPORTER_PATH = "continuation_preparation_01/controls/export_workspace.py"
MAX_MEMBERS = 200000
MAX_BYTES = 10 * 1024**3
MAX_ARCHIVE = 4 * 1024**3
MAX_JSON = 128 * 1024**2
MAX_COMMAND = 16 * 1024**2
WORK_SECONDS = 1740
CLEANUP_SECONDS = 60
CHUNK = 1024 * 1024

def need(value, message):
    if not value:
        raise RuntimeError(message)

def identity(raw, kind="blob"):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(kind.encode("ascii") + b" " +
                                     str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def bootstrap_source(descriptor, expected, name):
    need(type(descriptor) is dict and set(descriptor) == {"path", "bytes", "sha256", "git_blob"},
         "Exact helper descriptor required")
    path = Path(descriptor["path"])
    need(path.is_absolute() and path.resolve(strict=True) == path
         and not path.is_relative_to(ROOT), "Helper must be outside the absent workspace")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        info = os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and info.st_size == expected["bytes"], "Helper size/type differs")
        raw = stream.read(expected["bytes"] + 1)
    need(identity(raw) == expected == {key: descriptor[key] for key in expected}, "Helper source bytes differ")
    need(name not in sys.modules, "Verified helper module name is occupied")
    module = types.ModuleType(name)
    module.__file__, module.__package__, module.__loader__ = str(path), "", None
    module.__spec__ = importlib.util.spec_from_loader(name, loader=None, origin=str(path))
    sys.modules[name] = module
    exec(compile(raw, str(path), "exec", dont_inherit=True), module.__dict__)
    return module, raw

def workspace_path(value):
    need(type(value) is str and value and len(value.encode("utf-8")) <= 4096, "Invalid workspace path")
    path = PurePosixPath(value)
    need(not path.is_absolute() and path.as_posix() == value and value != "."
         and ".." not in path.parts and "\\" not in value
         and all(ord(c) >= 32 and ord(c) != 127 for c in value), "Unsafe workspace member path")
    return value

class BoundedTarInfo(tarfile.TarInfo):
    @classmethod
    def frombuf(cls, buf, encoding, errors):
        info = super().frombuf(buf, encoding, errors)
        need(info.type in (tarfile.REGTYPE, tarfile.AREGTYPE, tarfile.DIRTYPE,
                           tarfile.SYMTYPE, tarfile.XHDTYPE), "Unsupported archive header type")
        if info.type == tarfile.XHDTYPE:
            need(0 <= info.size <= 65536, "PAX metadata exceeds the bounded exporter format")
        else:
            need(0 <= info.size <= MAX_BYTES, "Archive member size exceeds workspace bound")
        return info

class RestoreInterrupted(BaseException):
    pass

def interrupted(_signum, _frame):
    raise RestoreInterrupted("Workspace restoration deadline or interruption")

class Restore:
    def __init__(self, M, E, output, request_path, request_raw, request, own_raw, helper_raw, exporter_raw):
        self.M, self.E, self.output = M, E, output
        self.request_path, self.request_raw, self.request = request_path, request_raw, request
        self.started = time.monotonic()
        self.deadline = self.started + WORK_SECONDS
        self.active = None
        self.root_inode = None
        self.input_states = {}
        self.commands = []
        self.receipt_attempt = 0
        self.receipt = {
            "schema": "p196.new-source-preparation-workspace-restoration.v1",
            "status": "STARTED", "executed": True, "root": str(ROOT),
            "request": {"path": str(request_path), **identity(request_raw)},
            "restorer_source": identity(own_raw), "original_exporter": EXPORTER,
            "verified_safety_helpers": HELPERS, "commands": self.commands,
            "maximum_seconds": WORK_SECONDS + CLEANUP_SECONDS,
            "work_seconds": WORK_SECONDS, "cleanup_seconds": CLEANUP_SECONDS,
            "new_workspace_created": False, "component_applications": 0,
            "artifact_downloads": 0, "git_fetches": 0, "index_regenerations": 0,
            "native_verification": "not-run", "final_acceptance": False,
            "remote_ref_writes": 0, "main_updated": False,
            "old_dd7_index_identity_claimed": False, "historical_receipts_recreated": False}
        output.mkdir(mode=0o700)
        self.output_inode = self.inode(output)
        self.save("sources/restore_workspace.py", own_raw)
        self.save("sources/exporter-eaaa.py", exporter_raw)
        self.save("sources/materializer-safety-81ef.py", helper_raw)
        self.save("request.json", request_raw)
        self.save_receipt()

    @staticmethod
    def inode(path):
        info = path.lstat()
        return (info.st_dev, info.st_ino)

    def budget(self):
        need(time.monotonic() < self.deadline, "Workspace restoration work deadline reached")
        need(self.inode(self.output) == self.output_inode and self.output.resolve(strict=True) == self.output,
             "Owned evidence directory changed")
        if self.root_inode is not None:
            need(self.inode(ROOT) == self.root_inode and ROOT.resolve(strict=True) == ROOT
                 and stat.S_ISDIR(ROOT.lstat().st_mode), "Owned workspace root changed")

    def save(self, name, raw):
        self.budget()
        name = workspace_path(name)
        path = self.output / name
        need(path.resolve(strict=False) == path, "Redirected evidence output")
        path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        self.M.real_ancestry(path.parent)
        with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        need(self.M.read_file(path, len(raw), True)[1] == raw, "Evidence readback differs")
        return {"path": name, **identity(raw)}

    def save_receipt(self):
        need(self.inode(self.output) == self.output_inode and self.output.resolve(strict=True) == self.output,
             "Owned evidence output changed before receipt write")
        self.receipt["seconds"] = time.monotonic() - self.started
        raw = self.M.json_bytes(self.receipt)
        self.receipt_attempt += 1
        temporary = self.output / f"restoration-receipt-{self.receipt_attempt:06d}.pending"
        with os.fdopen(os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, self.output / "restoration-receipt.json")

    def pin(self, value, maximum):
        need(type(value) is dict, "Exact identity object required")
        result = {key: value[key] for key in ("git_blob", "bytes", "sha256")}
        self.M.oid(result["git_blob"])
        self.M.sha256(result["sha256"])
        need(type(result["bytes"]) is int and 0 <= result["bytes"] <= maximum, "Identity byte bound differs")
        return result

    def input(self, name, maximum, collect):
        value = self.request["files"][name]
        need(set(value) == {"path", "git_blob", "bytes", "sha256"}, "Input descriptor differs")
        path = self.M.absolute(value["path"])
        need(not self.M.overlaps(path, ROOT) and not self.M.overlaps(path, self.output), "Input overlaps restoration output")
        expected = self.pin(value, maximum)
        observed, raw, state = self.M.read_file(path, expected["bytes"], collect)
        need(observed == expected, "Genuine input body differs: " + name)
        self.input_states[name] = {"path": path, "identity": observed, "state": state}
        return raw

    def writer_gate(self, stage):
        self.budget()
        observed = self.E.preparation_writer_observation()
        self.receipt.setdefault("writer_observations", []).append({"stage": stage, **observed})
        self.save_receipt()
        need(not observed["live_root_processes"] and not observed["unreadable_live_processes"],
             "Workspace restoration blocked by another live or unobservable root process")

    def validate_inputs(self):
        q = self.request
        need(set(q["files"]) == {"archive", "manifest", "export_receipt", "provider_custody"},
             "Exactly the genuine archive, manifest, export receipt, and acquisition custody are required")
        self.input("archive", MAX_ARCHIVE, False)
        manifest_raw = self.input("manifest", MAX_JSON, True)
        export_raw = self.input("export_receipt", MAX_JSON, True)
        custody_raw = self.input("provider_custody", MAX_JSON, True)
        manifest = self.M.decode_json(manifest_raw)
        exported = self.M.decode_json(export_raw)
        custody = self.M.decode_json(custody_raw)
        self.manifest, self.exported = manifest, exported
        self.save("original/workspace-members.json", manifest_raw)
        self.save("original/export-receipt.json", export_raw)
        self.save("original/provider-custody.json", custody_raw)
        fixed = {
            "repository": "taco-jpg/p196-algorithm", "job": "final_prepare",
            "run_status": "completed", "exporter_step_conclusion": "success",
            "authenticated_acquisition": True, "safe_extraction": True,
            "workspace_archive_sha256": self.input_states["archive"]["identity"]["sha256"],
            "workspace_manifest_sha256": self.input_states["manifest"]["identity"]["sha256"],
            "export_receipt_sha256": self.input_states["export_receipt"]["identity"]["sha256"]}
        dynamic = {"run_id", "run_attempt", "controller_commit", "job_id", "artifact_id",
                   "artifact_bytes", "artifact_sha256"}
        need(type(q["provider_fields"]) is dict and set(q["provider_fields"]) == set(fixed) | dynamic,
             "Complete explicit original provider selectors required")
        provider = {}
        for name, field in q["provider_fields"].items():
            need(type(field) is dict and set(field) == {"pointer", "expected"}, "Provider selector shape differs")
            expected = field["expected"]
            if name in fixed:
                self.M.same_type_equal(expected, fixed[name], "provider expected." + name)
            elif name == "controller_commit":
                self.M.oid(expected)
            elif name == "artifact_sha256":
                self.M.sha256(expected)
            else:
                need(type(expected) is int and expected > 0, "Actual positive provider identity required")
            self.M.same_type_equal(self.M.at(custody, field["pointer"]), expected, "provider observed." + name)
            provider[name] = expected
        self.provider = provider
        need(exported["schema"] == "p196.source-preparation-workspace-export.v1"
             and exported["status"] == "SOURCE_WORKSPACE_RETAINED_NOT_ACCEPTED"
             and exported["executed"] is True and exported["source_root"] == str(ROOT),
             "Original exporter did not retain a complete workspace")
        need(exported["controller_commit"] == provider["controller_commit"]
             and exported["run_id"] == str(provider["run_id"])
             and exported["run_attempt"] == str(provider["run_attempt"]), "Original execution binding differs")
        for name, expected in {"native_verification": "not-run", "final_acceptance": False,
                               "canonical_applications": 0, "main_updated": False,
                               "original_historical_receipts_recreated": False,
                               "all_archived_members_verified": True}.items():
            self.M.same_type_equal(exported[name], expected, "original exporter." + name)
        need(exported["archive"]["path"] == "source-preparation-workspace.tar.gz"
             and self.pin(exported["archive"], MAX_ARCHIVE) == self.input_states["archive"]["identity"]
             and exported["manifest"]["path"] == "workspace-members.json"
             and self.pin(exported["manifest"], MAX_JSON) == self.input_states["manifest"]["identity"],
             "Original export archive or manifest identity differs")
        guards = exported["process_guards"]
        need([row["stage"] for row in guards] == ["before_inventory", "before_sealing"]
             and all(row["live_root_processes"] == [] and row["unreadable_live_processes"] == []
                     and row["processes_signalled_or_killed"] == 0 for row in guards),
             "Original exporter writer gates did not pass")
        need(manifest["schema"] == "p196.actual-source-preparation-workspace-files.v1"
             and manifest["root"] == str(ROOT) and manifest["original_raw_index_identity_claimed"] is False,
             "Original workspace manifest differs")
        rows = manifest["files"]
        need(type(rows) is list and 0 < len(rows) <= MAX_MEMBERS
             and type(manifest["member_count"]) is int and manifest["member_count"] == len(rows)
             and exported["member_count"] == len(rows), "Original member census differs")
        self.rows, self.lookup = rows, {}
        total = 0
        for row in rows:
            self.budget()
            name = workspace_path(row["path"])
            need(name not in self.lookup and row["kind"] in {"file", "directory", "symlink"},
                 "Duplicate or unsupported workspace member")
            required = {"path", "mode", "mtime_ns", "kind"}
            if row["kind"] != "directory":
                required.add("identity")
            if row["kind"] == "symlink":
                required.add("target")
            need(set(row) == required and type(row["mode"]) is int and 0 <= row["mode"] <= 0o777
                 and type(row["mtime_ns"]) is int and row["mtime_ns"] >= 0, "Workspace metadata shape differs")
            if row["kind"] == "file":
                need(row["mode"] & 0o400, "Original regular file is not owner-readable")
                total += self.pin(row["identity"], MAX_BYTES)["bytes"]
                need(total <= MAX_BYTES, "Original workspace exceeds byte bound")
            elif row["kind"] == "directory":
                need(row["mode"] & 0o500 == 0o500, "Original directory cannot be verified by its owner")
            else:
                need(row["mode"] == 0o777 and type(row["target"]) is str
                     and row["target"] and "\0" not in row["target"]
                     and len(row["target"].encode("utf-8")) <= 4096, "Invalid original symbolic link")
                need(identity(row["target"].encode("utf-8")) == self.pin(row["identity"], 4096),
                     "Original link identity differs")
            self.lookup[name] = row
        need([row["path"] for row in rows] == sorted(self.lookup), "Original member order differs")
        for name in self.lookup:
            parent = PurePosixPath(name).parent
            if parent != PurePosixPath("."):
                need(str(parent) in self.lookup and self.lookup[str(parent)]["kind"] == "directory",
                     "Archive parent is missing, a file, or a symbolic link")
        need(type(manifest["regular_file_bytes"]) is int and total == manifest["regular_file_bytes"]
             == exported["regular_file_bytes"], "Original regular-byte census differs")
        index = self.lookup.get("final_union/.git/index")
        need(index is not None and index["kind"] == "file"
             and manifest["new_materializer_index"] == index, "Actual new materializer index is not bound")
        need(self.lookup.get(EXPORTER_PATH, {}).get("identity") == EXPORTER,
             "Archive contains a different exporter implementation")
        self.validate_links()
        self.receipt.update(original_export={"provider": provider, "receipt": q["files"]["export_receipt"]},
                            source_archive=q["files"]["archive"], source_manifest=q["files"]["manifest"],
                            expected_members=len(rows), expected_regular_bytes=total,
                            exported_new_index=index["identity"], original_index_claim="NEW_MATERIALIZER_INDEX_ONLY")
        self.save_receipt()

    def validate_links(self):
        root_parts = PurePosixPath(str(ROOT)).parts
        for name, row in self.lookup.items():
            if row["kind"] != "symlink":
                continue
            pending = list(PurePosixPath(name).parent.parts) + list(PurePosixPath(row["target"]).parts)
            if PurePosixPath(row["target"]).is_absolute():
                target = PurePosixPath(row["target"]).parts
                need(target[:len(root_parts)] == root_parts, "Absolute symbolic link escapes workspace")
                pending = list(target[len(root_parts):])
            stack, seen, expansions = [], set(), 0
            while pending:
                self.budget()
                part = pending.pop(0)
                if part in ("", "."):
                    continue
                if part == "..":
                    need(stack, "Symbolic link escapes workspace through parent traversal")
                    stack.pop()
                    continue
                stack.append(part)
                key = "/".join(stack)
                target_row = self.lookup.get(key)
                if target_row is not None and target_row["kind"] == "symlink":
                    state = (tuple(stack), tuple(pending))
                    need(state not in seen and expansions < 256, "Cyclic or excessive symbolic-link expansion")
                    seen.add(state); expansions += 1
                    target = PurePosixPath(target_row["target"])
                    if target.is_absolute():
                        need(target.parts[:len(root_parts)] == root_parts, "Linked absolute target escapes workspace")
                        stack = []
                        parts = list(target.parts[len(root_parts):])
                    else:
                        stack.pop()
                        parts = list(target.parts)
                    pending = parts + pending
            row_target = ROOT.joinpath(*stack)
            need(row_target == ROOT or row_target.is_relative_to(ROOT), "Resolved symbolic link escapes workspace")

    def create_workspace(self):
        self.writer_gate("before_restoration")
        self.M.absent(ROOT)
        free = shutil.disk_usage(ROOT.parent).free
        needed = self.manifest["regular_file_bytes"] + 256 * 1024**2
        need(free >= needed, "Insufficient space for exact workspace restoration and evidence")
        self.receipt["storage"] = {"free_before": free, "required_free": needed}
        ROOT.mkdir(mode=0o700)
        self.root_inode = self.inode(ROOT)
        self.receipt["new_workspace_created"] = True
        self.receipt["root_inode"] = list(self.root_inode)
        self.save_receipt()
        pending_links = []
        verified = []
        archive_state = self.input_states["archive"]
        archive_fd = os.open(archive_state["path"], os.O_RDONLY | os.O_NOFOLLOW)
        try:
            need(self.M.stat_key(os.fstat(archive_fd)) == archive_state["state"], "Archive filesystem identity changed")
            with os.fdopen(archive_fd, "rb", closefd=False) as original:
                with gzip.GzipFile(fileobj=original, mode="rb") as decoded:
                    limited = LimitedDecodedReader(decoded, self.manifest["regular_file_bytes"]
                                                   + len(self.rows) * (65536 + 1536) + 65536, self.budget)
                    with tarfile.open(fileobj=limited, mode="r|", tarinfo=BoundedTarInfo,
                                      encoding="utf-8", errors="strict", ignore_zeros=True) as packed:
                        for member in packed:
                            self.budget()
                            need(len(verified) < len(self.rows), "Archive contains extra members")
                            row = self.rows[len(verified)]
                            need(member.name == row["path"] and member.mode == row["mode"]
                                 and member.uid == 0 and member.gid == 0
                                 and member.uname == "" and member.gname == "",
                                 "Original archive path/order/mode/owner fields differ")
                            need(set(member.pax_headers) <= {"path", "linkpath", "mtime"}
                                 and all(type(value) is str and len(value.encode("utf-8")) <= 8192
                                         for value in member.pax_headers.values()),
                                 "Unexpected exporter PAX metadata")
                            path = ROOT / row["path"]
                            self.M.real_ancestry(path.parent)
                            need(not os.path.lexists(path), "Workspace destination appeared before owned write")
                            if row["kind"] == "directory":
                                need(member.isdir() and member.size == 0, "Original directory archive type differs")
                                path.mkdir(mode=0o700)
                            elif row["kind"] == "symlink":
                                need(member.issym() and member.size == 0 and member.linkname == row["target"],
                                     "Original symbolic-link archive payload differs")
                                pending_links.append(row)
                            else:
                                need(member.isreg() and member.size == row["identity"]["bytes"],
                                     "Original regular-file archive shape differs")
                                stream = packed.extractfile(member)
                                need(stream is not None, "Original archive file stream is absent")
                                sha = hashlib.sha256()
                                git = hashlib.sha1(b"blob " + str(member.size).encode() + b"\0")
                                size = 0
                                with stream, os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                                                               os.O_NOFOLLOW, 0o600), "wb") as target:
                                    while block := stream.read(CHUNK):
                                        self.budget()
                                        size += len(block)
                                        need(size <= member.size, "Archive body exceeds declared size")
                                        target.write(block); sha.update(block); git.update(block)
                                    target.flush(); os.fsync(target.fileno())
                                    os.fchmod(target.fileno(), row["mode"])
                                need({"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
                                     == row["identity"], "Original archive file bytes differ")
                                os.utime(path, ns=(row["mtime_ns"], row["mtime_ns"]), follow_symlinks=False)
                            verified.append(row["path"])
                    # Reading the gzip stream through EOF also checks its CRC/trailer.
                    while tail := limited.read(CHUNK):
                        need(not any(tail), "Unexpected nonzero bytes after the complete tar stream")
                    self.receipt["decompressed_tar_bytes"] = limited.count
            need(self.M.stat_key(os.fstat(archive_fd)) == archive_state["state"], "Open archive changed during extraction")
        finally:
            os.close(archive_fd)
        need(verified == [row["path"] for row in self.rows], "Archive omits original workspace members")
        for row in pending_links:
            self.budget()
            path = ROOT / row["path"]
            self.M.real_ancestry(path.parent)
            need(not os.path.lexists(path), "Symbolic-link destination appeared")
            os.symlink(row["target"], path)
            need(path.resolve(strict=False).is_relative_to(ROOT), "Actual restored symbolic link escapes workspace")
            os.utime(path, ns=(row["mtime_ns"], row["mtime_ns"]), follow_symlinks=False)
        for row in reversed(self.rows):
            if row["kind"] == "directory":
                path = ROOT / row["path"]
                self.M.real_ancestry(path)
                path.chmod(row["mode"])
                os.utime(path, ns=(row["mtime_ns"], row["mtime_ns"]), follow_symlinks=False)
        self.receipt["archive_members_restored"] = len(verified)
        self.receipt["regular_bytes_restored"] = self.manifest["regular_file_bytes"]
        self.receipt["raw_exported_index_copied_without_regeneration"] = True
        self.save_receipt()

    def verify_workspace(self, full_hashes):
        self.budget()
        names, metadata, identities = set(), {}, {}
        for directory, dirs, files in os.walk(ROOT, followlinks=False):
            parent = Path(directory)
            real = []
            for name in dirs:
                path = parent / name
                if path.is_symlink():
                    files.append(name)
                else:
                    real.append(name)
                    relative = path.relative_to(ROOT).as_posix()
                    names.add(relative)
            dirs[:] = real
            for name in files:
                names.add((parent / name).relative_to(ROOT).as_posix())
        need(names == set(self.lookup), "Restored workspace membership differs")
        for row in self.rows:
            self.budget()
            path = ROOT / row["path"]
            info = path.lstat()
            need(info.st_uid == os.geteuid() and stat.S_IMODE(info.st_mode) == row["mode"]
                 and info.st_mtime_ns == row["mtime_ns"], "Restored ownership/mode/mtime differs")
            if row["kind"] == "file":
                need(stat.S_ISREG(info.st_mode) and info.st_nlink == 1
                     and info.st_size == row["identity"]["bytes"], "Restored file type/link/size differs")
                if full_hashes:
                    observed = self.M.read_file(path, row["identity"]["bytes"])[0]
                    need(observed == row["identity"], "Complete restored file readback differs")
                    identities[row["path"]] = observed
            elif row["kind"] == "directory":
                need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode), "Restored directory type differs")
            else:
                need(stat.S_ISLNK(info.st_mode) and os.readlink(path) == row["target"]
                     and path.resolve(strict=False).is_relative_to(ROOT), "Restored symbolic link differs")
                observed = identity(os.readlink(path).encode("utf-8"))
                need(observed == row["identity"], "Restored link-byte identity differs")
                identities[row["path"]] = observed
            metadata[row["path"]] = list(self.M.stat_key(info))
        return metadata, identities

    def git_environment(self):
        return {"PATH": "/usr/bin:/bin", "LANG": "C", "LC_ALL": "C",
                "GIT_DIR": str(REPOSITORY / ".git"), "GIT_WORK_TREE": str(REPOSITORY),
                "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null",
                "GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1",
                "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "",
                "GIT_CONFIG_COUNT": "2", "GIT_CONFIG_KEY_0": "core.hooksPath", "GIT_CONFIG_VALUE_0": "/dev/null",
                "GIT_CONFIG_KEY_1": "core.fsmonitor", "GIT_CONFIG_VALUE_1": "false"}

    def stop_active(self):
        process = self.active
        if process is None:
            return
        if process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait(timeout=10)
        self.active = None

    def git(self, label, *arguments, limit=MAX_COMMAND):
        self.budget()
        sequence = len(self.commands) + 1
        folder = self.output / "commands"
        folder.mkdir(mode=0o700, exist_ok=True)
        self.M.real_ancestry(folder)
        prefix = f"{sequence:02d}-{label}"
        stdout_path, stderr_path = folder / (prefix + ".stdout"), folder / (prefix + ".stderr")
        argv = [str(self.git_path), "--literal-pathspecs", "-c", "core.fsmonitor=false",
                "-C", str(REPOSITORY), *arguments]
        command = {"sequence": sequence, "argv": argv, "cwd": str(REPOSITORY),
                   "timeout_seconds": 120, "network_disabled": True, "status": "STARTED"}
        self.commands.append(command)
        self.save_receipt()
        started = time.monotonic()
        try:
            with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
                self.active = subprocess.Popen(argv, cwd=REPOSITORY, env=self.git_environment(),
                                               stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                               start_new_session=True)
                while self.active.poll() is None:
                    self.budget()
                    need(time.monotonic() - started <= 120, "Read-only Git command timed out")
                    need(stdout_path.stat().st_size <= limit
                         and stderr_path.stat().st_size <= 1024**2, "Git command output exceeds bound")
                    time.sleep(0.05)
                code = self.active.returncode
                self.active = None
                out.flush(); os.fsync(out.fileno()); err.flush(); os.fsync(err.fileno())
            stdout_path.chmod(0o600); stderr_path.chmod(0o600)
            stdout_id, stdout, _ = self.M.read_file(stdout_path, limit, True)
            stderr_id, _stderr, _ = self.M.read_file(stderr_path, 1024**2, False)
            command.update(status="passed" if code == 0 else "failed", returncode=code,
                           stdout={"path": stdout_path.relative_to(self.output).as_posix(), **stdout_id},
                           stderr={"path": stderr_path.relative_to(self.output).as_posix(), **stderr_id},
                           elapsed_seconds=time.monotonic() - started)
            self.save_receipt()
            need(code == 0, "Read-only Git command failed: " + label)
            return stdout
        except BaseException as error:
            self.stop_active()
            command.update(status="failed", error_type=type(error).__name__,
                           error=str(error)[:1024], elapsed_seconds=time.monotonic() - started)
            for key, path in (("stdout", stdout_path), ("stderr", stderr_path)):
                if path.is_file() and not path.is_symlink():
                    observed = self.M.read_file(path)[0]
                    command[key] = {"path": path.relative_to(self.output).as_posix(), **observed}
            self.save_receipt()
            raise

    def verify_git_and_native(self, restored_identities):
        self.budget()
        self.M.real_ancestry(REPOSITORY / ".git")
        need(stat.S_ISDIR((REPOSITORY / ".git").lstat().st_mode), "Restored canonical .git is not a real directory")
        for name in ("index.lock", "commondir", "info/grafts", "objects/info/alternates", "refs/replace"):
            need(not os.path.lexists(REPOSITORY / ".git" / name), "Unsupported restored Git indirection or live lock")
        executable = shutil.which("git", path="/usr/bin:/bin")
        need(executable is not None, "System Git executable is unavailable")
        self.git_path = Path(executable).resolve(strict=True)
        git_id = self.M.read_file(self.git_path, 64 * 1024**2)[0]
        version = self.git("version", "--version", limit=4096).decode("utf-8").strip()
        self.receipt["runtime"] = {"python": sys.version, "isolated": sys.flags.isolated,
                                   "optimization": sys.flags.optimize, "git_version": version,
                                   "git_executable": {"path": str(self.git_path), **git_id}}
        need(self.git("object-format", "rev-parse", "--show-object-format").strip() == b"sha1",
             "Restored Git object format differs")
        need(self.git("top-level", "rev-parse", "--show-toplevel").decode().strip() == str(REPOSITORY)
             and self.git("git-directory", "rev-parse", "--absolute-git-dir").decode().strip()
             == str(REPOSITORY / ".git"), "Restored Git owner differs")
        head = self.git("head", "rev-parse", "--verify", "HEAD").decode().strip()
        need(head == HEAD, "Restored new source HEAD differs")
        raw_commit = self.git("genuine-head-body", "cat-file", "commit", HEAD, limit=1024**2)
        need(identity(raw_commit, "commit")["git_blob"] == HEAD
             and raw_commit.split(b"\n", 1)[0] == ("tree " + HEAD_TREE).encode(),
             "Genuine original HEAD body or root tree differs")
        need(self.git("head-tree", "rev-parse", "--verify", "HEAD^{tree}").decode().strip() == HEAD_TREE,
             "Actual original HEAD tree differs")
        raw_tree = self.git("staged-root-tree-body", "cat-file", "tree", SOURCE_TREE, limit=1024**2)
        need(identity(raw_tree, "tree")["git_blob"] == SOURCE_TREE, "Genuine staged root tree differs")
        stage = self.git("exact-stage-stream", "ls-files", "--stage", "-z")
        entries = {}
        for item in stage.split(b"\0"):
            if not item:
                continue
            header, name_raw = item.split(b"\t", 1)
            mode, blob, stage_number = header.decode("ascii").split()
            name = self.M.relative(name_raw.decode("utf-8"))
            need(name not in entries and stage_number == "0"
                 and mode in ("100644", "100755", "120000"), "Restored index has an unsupported or duplicate entry")
            entries[name] = (mode, self.M.oid(blob))
        need(len(entries) == 19091, "Restored staged entry count differs")
        tree_listing = self.git("exact-staged-tree-leaves", "ls-tree", "-r", "-z", "--full-tree", SOURCE_TREE)
        tree_entries = {}
        for item in tree_listing.split(b"\0"):
            if not item:
                continue
            header, name_raw = item.split(b"\t", 1)
            mode, kind, blob = header.decode("ascii").split()
            name = self.M.relative(name_raw.decode("utf-8"))
            need(name not in tree_entries and kind == "blob" and mode in ("100644", "100755", "120000"),
                 "Restored staged tree contains an unsupported or duplicate leaf")
            tree_entries[name] = (mode, self.M.oid(blob))
        need(tree_entries == entries, "Raw restored index does not represent the exact staged tree")
        current_files = {}
        for row in self.rows:
            if row["path"].startswith("final_union/") and row["kind"] != "directory":
                name = row["path"][len("final_union/"):]
                if not (name == ".git" or name.startswith(".git/")):
                    current_files[name] = row
        need(set(current_files) == set(entries), "Current canonical file universe differs from the exact index")
        for name, (mode, blob) in entries.items():
            row = current_files[name]
            observed = restored_identities["final_union/" + name]
            wanted_kind = "symlink" if mode == "120000" else "file"
            wanted_mode = 0o777 if mode == "120000" else (0o755 if mode == "100755" else 0o644)
            need(row["kind"] == wanted_kind and row["mode"] == wanted_mode
                 and observed["git_blob"] == blob, "Actual canonical source body/mode differs: " + name)
        materialization_path = ROOT / MATERIALIZATION_RECEIPT
        original_materialization = self.M.decode_json(self.M.read_file(materialization_path, MAX_JSON, True)[1])
        expected = {"schema": "p196.genuine-source-artifact-materialization-receipt.v1",
                    "executed": True, "status": "passed", "source_tree": SOURCE_TREE,
                    "source_spec_git_blob": SOURCE_SPEC, "map_git_blob": MAP_ID["git_blob"],
                    "tracked_entries": 19091, "native_inputs": 7665}
        for name, value in expected.items():
            self.M.same_type_equal(original_materialization[name], value, "original new materializer." + name)
        need(original_materialization["old_raw_index_restored"] is False
             and original_materialization["actual_native_runs"] == 0, "Original materializer scope differs")
        raw_head_id, raw_head, _ = self.M.read_file(REPOSITORY / ".git/HEAD", 4096, True)
        raw_index_id, raw_index, _ = self.M.read_file(REPOSITORY / ".git/index", 16 * 1024**2, True)
        map_id = self.M.read_file(REPOSITORY / MAP, MAP_ID["bytes"])[0]
        current_guards = {"head": raw_head_id, "index": raw_index_id,
                          "stage_stream": identity(stage), "map": map_id}
        need(current_guards == original_materialization["final_source_guards"]
             and raw_index_id == self.manifest["new_materializer_index"]["identity"]
             and map_id == MAP_ID, "Genuine NEW materializer HEAD/index/stage/map byte bindings differ")
        native_descriptor = original_materialization["extracted_input_pins"]["native_inventory"]
        native_path = self.M.absolute(native_descriptor["path"])
        need(native_path.is_relative_to(ROOT), "Original native inventory path is outside restored workspace")
        native_name = native_path.relative_to(ROOT).as_posix()
        need(native_name in self.lookup and self.lookup[native_name]["kind"] == "file"
             and restored_identities[native_name] == self.M.INVENTORY,
             "Actual restored native inventory identity differs")
        _path, native_raw, _state = self.M.checked_file(native_descriptor, 8 * 1024**2, True)
        need(identity(native_raw) == self.M.INVENTORY, "Original exact native inventory bytes differ")
        native = self.M.decode_json(native_raw)
        need(type(native["repository_inputs"]) is list and len(native["repository_inputs"]) == 7665
             and native["native_input_identity_sha256"]
             == "735ac8fe477be29aee2446a8998f81cd6dd1cf9382338073c643222be29db3e5",
             "Original native tuple universe differs")
        native_names = set()
        for row in native["repository_inputs"]:
            name = self.M.relative(row["path"])
            need(name not in native_names and row["type"] == "blob" and row["mode"] in ("100644", "100755"),
                 "Duplicate or unsupported native input")
            native_names.add(name)
            need(entries.get(name) == (row["mode"], row["git_blob"])
                 and restored_identities["final_union/" + name] == self.M.pin(row),
                 "Actual native tuple or complete body differs: " + name)
        refs = self.git("retained-refs", "for-each-ref", "--format=%(refname)%00%(objectname)")
        self.save("observations/new-exported-index.bin", raw_index)
        self.save("observations/new-exported-HEAD.txt", raw_head)
        proof = {"schema": "p196.restored-new-workspace-source-check.v1", "executed": True,
                 "head": HEAD, "head_tree": HEAD_TREE, "staged_tree": SOURCE_TREE,
                 "staged_entries": len(entries), "native_inputs": len(native_names),
                 "source_guards": current_guards, "retained_refs": identity(refs),
                 "original_materializer_receipt": {"path": MATERIALIZATION_RECEIPT,
                                                    **restored_identities[MATERIALIZATION_RECEIPT]},
                 "exported_index": self.manifest["new_materializer_index"]["identity"],
                 "raw_index_restored_byte_identically": True, "old_dd7_index_claimed": False,
                 "index_regenerated": False, "original_commit_parent_lines_preserved": True,
                 "network_or_history_fetch": False, "native_compilation_or_kernel_replay": False,
                 "whole_producer_workflow_acceptance_inferred": False}
        self.receipt["source_check"] = self.save("observations/source-check.json", self.M.json_bytes(proof))
        self.receipt["source_guards"] = current_guards
        self.receipt["retained_materializer_receipt"] = {
            "path": str(materialization_path), **restored_identities[MATERIALIZATION_RECEIPT]}
        self.receipt.update(head=HEAD, head_tree=HEAD_TREE, source_tree=SOURCE_TREE,
                            map_git_blob=MAP_ID["git_blob"], tracked_entries=19091, native_inputs=7665)
        self.receipt["native_inputs_checked"] = 7665
        self.receipt["staged_entries_checked"] = 19091
        self.receipt["staged_tree_checked"] = SOURCE_TREE
        self.receipt["retained_refs_identity"] = identity(refs)
        self.save_receipt()

    def run(self):
        self.validate_inputs()
        self.create_workspace()
        metadata, identities = self.verify_workspace(True)
        self.save("observations/restored-member-verification.json", self.M.json_bytes({
            "schema": "p196.complete-restored-workspace-members.v1", "executed": True,
            "source_manifest": self.request["files"]["manifest"], "member_count": len(self.rows),
            "regular_file_bytes": self.manifest["regular_file_bytes"],
            "members": [{"path": row["path"], "kind": row["kind"], "mode": row["mode"],
                         "mtime_ns": row["mtime_ns"], "restored_stat": metadata[row["path"]],
                         **({"identity": identities[row["path"]]} if row["kind"] != "directory" else {})}
                        for row in self.rows],
            "fresh_filesystem_ownership": "Current runner effective uid; old inode/ctime identities are not claimed."}))
        self.verify_git_and_native(identities)
        final_metadata, _ = self.verify_workspace(False)
        need(final_metadata == metadata, "Workspace changed during read-only source validation")
        for name, old in self.input_states.items():
            observed, _raw, state = self.M.read_file(old["path"], old["identity"]["bytes"], False)
            need(observed == old["identity"] and state == old["state"], "Original input changed: " + name)
        need(self.M.read_file(self.request_path, len(self.request_raw), True)[1] == self.request_raw,
             "Root request changed")
        for name, expected in (("restorer_source", self.request["restorer_source"]),
                               ("materializer_safety", self.request["helper_sources"]["materializer_safety"]),
                               ("exporter", self.request["helper_sources"]["exporter"])):
            _path, _raw, _state = self.M.checked_file(expected, MAX_JSON, False)
        self.writer_gate("before_sealing_restoration")
        final = self.receipt["source_guards"]
        need(self.M.read_file(REPOSITORY / ".git/HEAD", 4096)[0] == final["head"]
             and self.M.read_file(REPOSITORY / ".git/index", 16 * 1024**2)[0] == final["index"]
             and self.M.read_file(REPOSITORY / MAP, MAP_ID["bytes"])[0] == final["map"],
             "Current source guards changed before restoration seal")
        self.receipt.update(
            status="NEW_SOURCE_PREPARATION_WORKSPACE_RESTORED_NOT_ACCEPTED",
            original_export_status=self.exported["status"],
            complete_members_types_modes_bytes_verified=True,
            manifest_mtime_ns_restored=True, fresh_inode_and_ctime_identities=True,
            all_readonly_validation_metadata_unchanged=True,
            new_materializer_index_restored_byte_identically=True,
            original_receipts_preserved_byte_identically=True,
            prepared_component_outcomes_retained_without_reexecution=True,
            partial_or_failed_producer_phases_not_relabelled=True,
            source_only=True, independent_component_review=None, component_application=None,
            native_acceptance=None, main_publication=None, P196="UNRESOLVED")
        self.save_receipt()
        return self.receipt


class LimitedDecodedReader:
    def __init__(self, stream, maximum, budget):
        self.stream, self.maximum, self.budget, self.count = stream, maximum, budget, 0

    def read(self, size=-1):
        self.budget()
        need(type(size) is int and 0 <= size <= CHUNK, "Unbounded tar stream read is forbidden")
        raw = self.stream.read(size)
        self.count += len(raw)
        need(self.count <= self.maximum, "Decompressed tar stream exceeds its manifest-derived bound")
        return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    session = None
    handlers = {}
    try:
        need(sys.platform == "linux" and sys.flags.isolated == 1 and sys.flags.optimize == 0
             and sys.dont_write_bytecode and os.environ.get("PYTHONOPTIMIZE") == "0",
             "Linux with explicit PYTHONOPTIMIZE=0 and -I -B is required")
        need(args.request.is_absolute() and args.request.resolve(strict=True) == args.request
             and not args.request.is_relative_to(ROOT), "Root request must be outside the absent workspace")
        with os.fdopen(os.open(args.request, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
            need(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), "Regular root request required")
            raw = stream.read(262145)
        need(len(raw) <= 262144 and re.fullmatch(r"[0-9a-f]{64}", args.request_sha256)
             and hashlib.sha256(raw).hexdigest() == args.request_sha256, "Actual root request digest differs")
        def pairs(items):
            result = {}
            for key, value in items:
                need(key not in result, "Duplicate root request key")
                result[key] = value
            return result
        def nonfinite(_value):
            raise RuntimeError("Nonfinite root request value")
        q = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=nonfinite)
        need(set(q) == {"schema", "repository", "restorer_source", "helper_sources", "files", "provider_fields"}
             and q["schema"] == "p196.new-source-preparation-workspace-restoration.request.v1"
             and q["repository"] == "taco-jpg/p196-algorithm"
             and set(q["helper_sources"]) == {"materializer_safety", "exporter"}, "Restoration request shape differs")
        M, helper_raw = bootstrap_source(q["helper_sources"]["materializer_safety"], HELPERS,
                                        "_p196_verified_workspace_safety")
        E, exporter_raw = bootstrap_source(q["helper_sources"]["exporter"], EXPORTER,
                                          "_p196_verified_workspace_exporter")
        need(E.ROOT == ROOT and M.ROOT == REPOSITORY
             and E.MAX_FILES == MAX_MEMBERS and E.MAX_BYTES == MAX_BYTES
             and E.MAX_ARCHIVE == MAX_ARCHIVE, "Accepted producer or safety-helper boundaries differ")
        source_path, own_raw, _ = M.checked_file(q["restorer_source"], MAX_JSON, True)
        need(source_path == Path(__file__).resolve(strict=True), "Executed restorer source differs")
        need(not source_path.is_relative_to(ROOT), "Executing source is inside restoration target")
        output = M.absolute(str(args.output))
        M.absent(ROOT)
        M.absent(output)
        need(not M.overlaps(output, ROOT), "Evidence overlaps restoration target")
        for descriptor in [q["restorer_source"], *q["helper_sources"].values(), *q["files"].values()]:
            path = M.absolute(descriptor["path"])
            need(not M.overlaps(path, output) and not M.overlaps(path, ROOT), "Pinned input overlaps output")
        need(not M.overlaps(args.request, output), "Request overlaps its own evidence output")
        for signum in (signal.SIGALRM, signal.SIGINT, signal.SIGTERM):
            handlers[signum] = signal.signal(signum, interrupted)
        signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
        session = Restore(M, E, output, args.request, raw, q, own_raw, helper_raw, exporter_raw)
        result = session.run()
        print(json.dumps({"status": result["status"],
                          "receipt": str(output / "restoration-receipt.json"),
                          "source_tree": SOURCE_TREE, "native_inputs": 7665,
                          "raw_new_index_restored": True, "native_verification": "not-run",
                          "final_acceptance": False}, sort_keys=True))
        return 0
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        def hard_stop(_signum, _frame):
            if session is not None and session.active is not None and session.active.poll() is None:
                try:
                    os.killpg(session.active.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            os.write(2, b"P196_WORKSPACE_RESTORER_CLEANUP_DEADLINE\n")
            os._exit(124)
        signal.signal(signal.SIGALRM, hard_stop)
        signal.setitimer(signal.ITIMER_REAL, CLEANUP_SECONDS)
        if session is not None:
            session.stop_active()
            session.receipt.update(
                status="FAILED_RESTORATION_PRESERVED_FOR_OWNER_REVIEW",
                error={"type": type(error).__name__, "message": session.M.safe_error(error, ())},
                partial_workspace_retained=session.root_inode is not None,
                automatic_cleanup=False, actual_native_runs=0, final_acceptance=False)
            session.save_receipt()
            print(json.dumps({"status": session.receipt["status"],
                              "receipt": str(session.output / "restoration-receipt.json")}), file=sys.stderr)
        else:
            print(json.dumps({"status": "REJECTED_BEFORE_WORKSPACE_CREATION",
                              "error_type": type(error).__name__,
                              "message": str(error)[:2048], "workspace_created": False}), file=sys.stderr)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        for signum, previous in handlers.items():
            signal.signal(signum, previous)

if __name__ == "__main__":
    raise SystemExit(main())
