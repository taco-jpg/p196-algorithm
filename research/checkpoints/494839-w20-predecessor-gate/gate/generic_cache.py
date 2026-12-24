#!/usr/bin/env python3
"""Selective intake of the already accepted MovingNineTail object.

No compiler, checker, solver, arbitrary report path, or bulk ledger restore.
Historical metadata is read from immutable Git objects, never installed as
the old standalone project beside the final CarryBoundary registration.
"""
from __future__ import annotations

from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import secrets
import stat
import subprocess
import sys
import tarfile
import zipfile

PINS = json.loads(r'''{
  "schema": "p196-accepted-generic-cache-v1",
  "module": "P196.W20ScalarT240.MovingNineTail",
  "source_commit": "74a5e2c465e38777949a3bc4257c4ef346445874",
  "receipt_commit": "5eeb4b67140f80438cee2ac2d0ea659f74864573",
  "retention_commit": "d72e85c121e6f15da095c3b18c9411df2d3555f8",
  "run_id": 51606367280,
  "job_id": 159507373080,
  "artifact_id": 17775524596,
  "source_sha256": "798a760cbe3a2e5cd1620ad4ae597889c10d7ed63d11397bb75d110fb7c2d472",
  "source_blob": "bb385ba8e2145f02857fc07674416d952f075e18",
  "standalone_project": "W20MovingNineTail",
  "final_project": "W20Terminal53CarryBoundary",
  "endpoints": [
    "W20ScalarT240.MovingNineTail.moving_nine_tail_impossible",
    "W20ScalarT240.MovingNineTail.moving_nine_tail_dual_impossible"
  ],
  "source_config_path": "research/checkpoints/494839-w20-nine-tail/gate/INPUTS.json",
  "source_config_sha256": "6f3aa15a9f1176ba2ade1c5c0f73ce70aae4941c37cd414b12d0ef4d23f82565",
  "standalone_registry_path": "lean/registry.d/W20MovingNineTail.json",
  "standalone_registry_sha256": "8a990b35b67dfcc44127a11e59a6ce3b491c99b62dbfc1790ce5399bd76e72dd",
  "receipt_root": "reports/research/W20MovingNineTailCanonical",
  "retained_root": "research/checkpoints/494839-w20-nine-tail/accepted-outputs",
  "zip": {
    "name": "artifact17775524596.zip",
    "bytes": 2228734,
    "sha256": "8951e8f2fd0d23e69e0cea4d104773d0e128916cd02004e2781636f08ae98eb2",
    "git_blob": "5afd1fdb284a625bcdd37bee823e588401f5bfcd"
  },
  "archive": {
    "name": "accepted-or-partial-objects.tar.gz",
    "bytes": 1607595,
    "sha256": "80d87bc84bd0a837a4eaa56f5250af2f0cefbde543a23e58d0259057ae5f6048",
    "git_blob": "fd7706c95e4b2cfca57c04ac3d874a4d9579e1b8"
  },
  "ledger": {
    "name": "kernel-replay-ok.json",
    "bytes": 725113,
    "sha256": "5c423b1fe257d713bcc0080fa3da50353fdf4d844cdf03276bbb3d78b3a0c2a0",
    "git_blob": "500ab54bc5bf10c3c644d0037681a8d312aacc88"
  },
  "receipts": {
    "manifest.json": {
      "bytes": 20123,
      "sha256": "34b822a1f35005ad8d1ffc175caab89de32791fe6c475befd804b2a2a13cfcd8"
    },
    "verification.json": {
      "bytes": 796262,
      "sha256": "3a27fcd66dbc8f2c106a57037f5a7588d2abcbc80fc84f989f4f55aa1622bf62"
    },
    "resource.json": {
      "bytes": 8137,
      "sha256": "deba5862e6daf6998aaf72c4d4d28b1ffb108b774d2ee558dabaf4495aaabc9c"
    },
    "acceptance.json": {
      "bytes": 6142,
      "sha256": "e2c829aeb4eacdf7a9dd066187810d98e1b3e4715f128dd643e61b7f002f37ca"
    },
    "inputs.json": {
      "bytes": 5585,
      "sha256": "deb473ce3bd6c4c98299f2ee1cf7438d490928fad3d1296497d616c87c48d8ed"
    },
    "artifact.json": {
      "bytes": 831,
      "sha256": "ed4a6b39737145c4a738fb2ee0a7257e1a31c0ddb70760a867f5e459a957ee1b"
    }
  },
  "accepted_key": "6f182678d338396f830e870a34386ee3b7120be1a26e18c1962fc6b6aa6e0305",
  "compile_replay_seconds": 5.534635463000001,
  "monitor_sha256": "69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04",
  "dependency_modules": [
    "P196.N228OddCellJoin.Basic",
    "P196.N228OddRowSupport.OriginalRow",
    "P196.N228OddRowSupport.Paths",
    "P196.W20ScalarT240.JointPhysical",
    "P196.W20ScalarT240.Spec",
    "P196.W20ScalarT240.Tail"
  ]
}''')
MODULE = PINS["module"]
SOURCE_PATH = "lean/" + MODULE.replace(".", "/") + ".lean"
REPORT_NAME = "w20-generic-cache-intake.json"
RESOURCE_NAME = "w20-generic-cache-prior-resource.json"
LEDGER_PATH = "lean/.lake/kernel-replay-ok.json"
CONFIG_PATHS = (
    "tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
    "lean/lakefile.toml", "lean/lakefile.lean", "lean/lake-manifest.json",
)
TARGET_MEMBERS = (
    ".lake/build/ir/P196/W20ScalarT240/MovingNineTail.c",
    ".lake/build/ir/P196/W20ScalarT240/MovingNineTail.c.hash",
    ".lake/build/lib/lean/P196/W20ScalarT240/MovingNineTail.ilean",
    ".lake/build/lib/lean/P196/W20ScalarT240/MovingNineTail.ilean.hash",
    ".lake/build/lib/lean/P196/W20ScalarT240/MovingNineTail.olean",
    ".lake/build/lib/lean/P196/W20ScalarT240/MovingNineTail.olean.hash",
    ".lake/build/lib/lean/P196/W20ScalarT240/MovingNineTail.trace",
)


class IntakeError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise IntakeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def json_data(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def invalid(value):
        raise IntakeError("Non-finite JSON number: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def check_pin(raw, pin, label):
    require(len(raw) == pin["bytes"] and digest(raw) == pin["sha256"],
            "Byte identity differs: " + label)
    if pin.get("git_blob"):
        require(git_blob(raw) == pin["git_blob"], "Git blob differs: " + label)


def checked_parts(relative):
    require(isinstance(relative, str) and relative, "Empty relative path")
    p = PurePosixPath(relative)
    require(not p.is_absolute() and p.as_posix() == relative
            and all(x not in ("", ".", "..") for x in p.parts),
            "Noncanonical relative path: " + relative)
    return p.parts


@contextmanager
def parent_fd(root, relative, create=False):
    parts = checked_parts(relative)
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(root, flags)
    try:
        for part in parts[:-1]:
            if create:
                try:
                    os.mkdir(part, 0o755, dir_fd=fd)
                except FileExistsError:
                    pass
            next_fd = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = next_fd
        yield fd, parts[-1]
    finally:
        os.close(fd)


def read_at(fd, name, missing=False):
    try:
        leaf = os.open(name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=fd)
    except FileNotFoundError:
        if missing:
            return None
        raise
    try:
        info = os.fstat(leaf)
        require(stat.S_ISREG(info.st_mode), "Expected a regular file: " + name)
        require(info.st_size <= 64 * 1024 * 1024, "Unexpected file size: " + name)
        chunks = []
        size = 0
        while True:
            block = os.read(leaf, 1 << 20)
            if not block:
                break
            size += len(block)
            require(size <= 64 * 1024 * 1024, "File grew beyond the intake bound")
            chunks.append(block)
        result = b"".join(chunks)
        after = os.fstat(leaf)
        require(info.st_size == after.st_size == len(result)
                and info.st_mtime_ns == after.st_mtime_ns,
                "File changed during read: " + name)
        return result
    finally:
        os.close(leaf)


def read_regular(root, relative, missing=False):
    try:
        with parent_fd(root, relative) as (fd, name):
            return read_at(fd, name, missing=missing)
    except FileNotFoundError:
        if missing:
            return None
        raise


def atomic_write(root, relative, raw, expected_old):
    """Confined regular-file write; reject any changed preexisting target."""
    with parent_fd(root, relative, create=True) as (fd, name):
        before = read_at(fd, name, missing=True)
        require(before == expected_old, "Destination changed: " + relative)
        if before == raw:
            return "unchanged"
        temporary = "." + name + ".generic-" + secrets.token_hex(12)
        created = False
        try:
            out = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                          0o644, dir_fd=fd)
            created = True
            with os.fdopen(out, "wb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            require(read_at(fd, name, missing=True) == expected_old,
                    "Destination changed before commit: " + relative)
            if expected_old is None:
                # Creation is exclusive: a concurrent destination is never overwritten.
                os.link(temporary, name, src_dir_fd=fd, dst_dir_fd=fd,
                        follow_symlinks=False)
            else:
                os.replace(temporary, name, src_dir_fd=fd, dst_dir_fd=fd)
            os.fsync(fd)
            require(read_at(fd, name) == raw, "Written bytes differ: " + relative)
            return "created" if expected_old is None else "replaced"
        finally:
            if created:
                try:
                    os.unlink(temporary, dir_fd=fd)
                except FileNotFoundError:
                    pass


class GitReader:
    def __init__(self, root):
        self.root = Path(root)
        self.cache = {}

    def command(self, *args, check=True):
        result = subprocess.run(["git", *args], cwd=self.root, capture_output=True)
        if check:
            require(result.returncode == 0, "Git read failed: " + " ".join(args))
        return result

    def head(self):
        return self.command("rev-parse", "HEAD").stdout.decode().strip()

    def read(self, ref, relative, optional=False):
        require(re.fullmatch(r"[0-9a-f]{40}", ref) is not None, "Incomplete immutable Git ref")
        checked_parts(relative)
        cache_key = (ref, relative)
        if cache_key not in self.cache:
            require(self.command("cat-file", "-e", ref + "^{commit}", check=False).returncode == 0,
                    "Required immutable commit was not fetched: " + ref)
            row = self.command("ls-tree", "-z", ref, "--", relative).stdout
            if not row:
                self.cache[cache_key] = None
            else:
                entries = row.rstrip(b"\0").split(b"\0")
                require(len(entries) == 1, "Ambiguous historical path")
                meta, actual_name = entries[0].split(b"\t", 1)
                mode, kind, object_sha = meta.split()
                require(kind == b"blob" and mode in (b"100644", b"100755")
                        and actual_name.decode() == relative, "Historical path is not a regular blob")
                data = self.command("show", ref + ":" + relative).stdout
                require(git_blob(data) == object_sha.decode(), "Historical Git bytes differ")
                self.cache[cache_key] = data
        data = self.cache[cache_key]
        require(optional or data is not None, "Missing historical path: " + relative)
        return data


def ledger_data(raw):
    value = json_data(raw)
    require(isinstance(value, dict) and all(
        isinstance(k, str) and isinstance(v, str)
        and re.fullmatch(r"[0-9a-f]{64}", v) is not None
        for k, v in value.items()), "Malformed actual replay ledger")
    return value


def object_key(toolchain, olean, trace):
    h = hashlib.sha256(toolchain.strip().encode())
    h.update(olean)
    h.update(trace)
    return h.hexdigest()


def object_info(members, module, toolchain):
    stem = ".lake/build/lib/lean/" + module.replace(".", "/")
    result = {}
    for suffix in (".olean", ".ilean", ".trace"):
        raw = members[stem + suffix]
        result[suffix] = {"bytes": len(raw), "sha256": digest(raw)}
    result["computed_key"] = object_key(toolchain, members[stem + ".olean"], members[stem + ".trace"])
    return result


def read_zip(raw):
    result = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        require(len(entries) == 23, "Unexpected outer archive member count")
        require(len({entry.filename.casefold() for entry in entries}) == len(entries),
                "Duplicate or case-conflicting outer archive member")
        for entry in entries:
            checked_parts(entry.filename)
            kind = (entry.external_attr >> 16) & 0o170000
            require(not entry.is_dir() and kind in (0, stat.S_IFREG)
                    and 0 <= entry.file_size <= 16 * 1024 * 1024,
                    "Unsupported outer archive member")
            data = archive.read(entry)
            require(len(data) == entry.file_size, "Outer archive size differs")
            result[entry.filename] = data
    return result


def read_tar(raw, expected):
    require(isinstance(expected, dict) and len(expected) == 50,
            "Unexpected inner archive manifest")
    result = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        entries = archive.getmembers()
        require(len(entries) == len(expected)
                and {entry.name for entry in entries} == set(expected)
                and len({entry.name.casefold() for entry in entries}) == len(entries),
                "Inner archive member set differs")
        require(sum(entry.size for entry in entries) <= 32 * 1024 * 1024,
                "Unexpected inner archive expansion")
        for entry in entries:
            checked_parts(entry.name)
            require(entry.isfile() and not entry.issym() and not entry.islnk()
                    and entry.size == expected[entry.name]["bytes"],
                    "Inner archive member is not the expected regular file")
            stream = archive.extractfile(entry)
            require(stream is not None, "Missing inner archive bytes")
            with stream:
                data = stream.read()
            check_pin(data, expected[entry.name], entry.name)
            result[entry.name] = data
    return result


def authenticate_bundle(reader):
    """Read and authenticate every retained byte without extraction or execution."""
    raw_receipts = {}
    for name, pin in PINS["receipts"].items():
        raw = reader.read(PINS["receipt_commit"], PINS["receipt_root"] + "/" + name)
        check_pin(raw, pin, "historical " + name)
        raw_receipts[name] = raw
    records = {name: json_data(raw) for name, raw in raw_receipts.items()}
    manifest = records["manifest.json"]
    accepted = records["acceptance.json"]
    verification = records["verification.json"]
    resource = records["resource.json"]
    artifact = records["artifact.json"]
    inputs = records["inputs.json"]

    retained = {}
    for kind in ("zip", "archive", "ledger"):
        pin = PINS[kind]
        raw = reader.read(PINS["retention_commit"], PINS["retained_root"] + "/" + pin["name"])
        check_pin(raw, pin, "retained " + kind)
        retained[kind] = raw
    files = read_zip(retained["zip"])
    require(files["manifest.json"] == raw_receipts["manifest.json"],
            "ZIP manifest differs from immutable published manifest")
    for name in ("verification.json", "resource.json", "acceptance.json", "inputs.json"):
        require(files[name] == raw_receipts[name], "ZIP receipt differs: " + name)
    require(files[PINS["archive"]["name"]] == retained["archive"],
            "Retained inner archive differs from original ZIP")
    config_raw = reader.read(PINS["source_commit"], PINS["source_config_path"])
    require(digest(config_raw) == PINS["source_config_sha256"]
            and files["configuration.json"] == config_raw,
            "Original source configuration differs")
    historical = json_data(config_raw)
    require(historical["module"] == MODULE
            and historical["project"] == PINS["standalone_project"]
            and historical["endpoints"] == PINS["endpoints"]
            and set(historical["dependencies"]) == set(PINS["dependency_modules"]),
            "Original source scope differs")

    source_paths = {SOURCE_PATH, PINS["standalone_registry_path"]} | {
        "lean/" + module.replace(".", "/") + ".lean"
        for module in PINS["dependency_modules"]}
    require(set(manifest["sources"]) == source_paths
            and manifest["source_files"] == manifest["sources"],
            "Historical source closure differs")
    sources = {}
    for path, pin in manifest["sources"].items():
        raw = files["sources/" + path]
        check_pin(raw, pin, path)
        require(raw == reader.read(PINS["source_commit"], path),
                "Archived source differs from historical Git: " + path)
        sources[path] = raw
    require(digest(sources[SOURCE_PATH]) == PINS["source_sha256"]
            and git_blob(sources[SOURCE_PATH]) == PINS["source_blob"],
            "Historical Generic source differs")
    registry_raw = sources[PINS["standalone_registry_path"]]
    require(digest(registry_raw) == PINS["standalone_registry_sha256"],
            "Historical standalone registry differs")
    registry = json_data(registry_raw)
    require(set(registry) == {PINS["standalone_project"]}, "Historical registry scope differs")
    project = registry[PINS["standalone_project"]]
    require(project["modules"] == [MODULE] and project["endpoints"] == PINS["endpoints"],
            "Historical registration differs")

    expected_zip = {"manifest.json", "configuration.json", PINS["archive"]["name"]}
    expected_zip |= set(manifest["evidence"]) | set(historical["support_files"])
    expected_zip |= {"sources/" + path for path in source_paths}
    require(set(files) == expected_zip, "Unaccounted original ZIP member")
    for name, pin in manifest["evidence"].items():
        check_pin(files[name], pin, "archived evidence " + name)
    for name, pin in historical["support_files"].items():
        check_pin(files[name], pin, "historical support " + name)
        require(files[name] == reader.read(PINS["source_commit"],
                                          historical["gate_root"] + "/" + name),
                "Archived support differs from historical Git")
    require(manifest["status"] == "accepted" and not manifest["missing_evidence"]
            and manifest["source_commit"] == PINS["source_commit"]
            and manifest["run_id"] == PINS["run_id"]
            and manifest["inputs_sha256"] == PINS["source_config_sha256"]
            and manifest["acceptance"] == accepted,
            "Historical manifest is not the pinned accepted bundle")
    require(manifest["archive"]["sha256"] == PINS["archive"]["sha256"]
            and manifest["archive"]["bytes"] == PINS["archive"]["bytes"]
            and manifest["archive"]["name"] == PINS["archive"]["name"],
            "Archive identity differs")
    members = read_tar(retained["archive"], manifest["archive"]["members"])
    require(members[".lake/kernel-replay-ok.json"] == retained["ledger"],
            "Original saved ledger differs")
    ledger = ledger_data(retained["ledger"])

    for record in (accepted, verification, resource, artifact, inputs):
        require(record["source_commit"] == PINS["source_commit"],
                "Historical source commit disagreement")
    require(accepted["status"] == verification["status"] == resource["status"] == "passed"
            and verification["errors"] == []
            and resource["violations"] == []
            and resource["canonical_returncode"] == 0,
            "Historical verification or resource receipt did not pass")
    require(verification["requested_build_modules"] == [MODULE]
            and verification["requested_audit_projects"] == [PINS["standalone_project"]]
            and verification["mode"] == "changed",
            "Historical canonical scope differs")
    phases = verification["phases"]
    require(all(phases[name]["status"] == "passed"
                for name in ("build", "kernel_replay", "axioms", "rules"))
            and phases["build"]["returncode"] == 0
            and phases["build"]["selected_module_count"] == 1
            and phases["kernel_replay"]["requested_replay_count"] == 1
            and phases["kernel_replay"]["accepted_unchanged_count"] == 0
            and phases["kernel_replay"]["incomplete_count"] == 0
            and phases["kernel_replay"]["errors"] == []
            and phases["axioms"]["endpoint_entries_checked"] == 2
            and phases["axioms"]["errors"] == [],
            "Historical fresh replay or axiom audit differs")
    audit = verification["endpoint_audits"][PINS["standalone_project"]]
    require(audit == accepted["endpoints"] and audit["requested"] == PINS["endpoints"]
            and set(audit["observed_axioms"]) == set(PINS["endpoints"])
            and all(set(axioms) <= {"propext", "Quot.sound"}
                    for axioms in audit["observed_axioms"].values()),
            "Historical endpoint audit differs")
    require(accepted["module"] == MODULE
            and accepted["source_sha256"] == PINS["source_sha256"]
            and accepted["canonical_receipt_sha256"] == PINS["receipts"]["verification.json"]["sha256"]
            and accepted["resource_receipt_sha256"] == PINS["receipts"]["resource.json"]["sha256"],
            "Acceptance binding differs")
    require(artifact["run_id"] == PINS["run_id"]
            and artifact["artifact_id"] == PINS["artifact_id"]
            and artifact["artifact_digest"] == "sha256:" + PINS["zip"]["sha256"]
            and artifact["artifact_size_in_bytes"] == PINS["zip"]["bytes"]
            and artifact["archive_sha256"] == PINS["archive"]["sha256"]
            and artifact["manifest_sha256"] == PINS["receipts"]["manifest.json"]["sha256"]
            and artifact["canonical_receipt_sha256"] == PINS["receipts"]["verification.json"]["sha256"]
            and artifact["resource_receipt_sha256"] == PINS["receipts"]["resource.json"]["sha256"],
            "Published artifact identity differs")

    toolchain_raw = reader.read(PINS["source_commit"], "lean/lean-toolchain")
    toolchain = toolchain_raw.decode().strip()
    require(verification["toolchain"] == toolchain == "leanprover/lean4:v4.19.0",
            "Historical toolchain differs")
    require(set(accepted["dependencies"]) == set(PINS["dependency_modules"])
            and inputs["dependencies"] == accepted["dependencies"],
            "Historical dependency object scope differs")
    infos = {}
    for module in [MODULE] + PINS["dependency_modules"]:
        info = object_info(members, module, toolchain)
        expectation = accepted["object"] if module == MODULE else accepted["dependencies"][module]
        for suffix in (".olean", ".ilean", ".trace", "computed_key"):
            require(info[suffix] == expectation[suffix], "Historical object identity differs: " + module)
        require(ledger.get(module) == info["computed_key"],
                "Original saved object has no matching actual ledger key: " + module)
        saved_key = accepted["actual_saved_ledger_key"] if module == MODULE else expectation["actual_saved_ledger_key"]
        require(saved_key == ledger[module], "Published saved key differs")
        path = "lean/" + module.replace(".", "/") + ".lean"
        require(verification["source_modules_sha256"][module] == digest(sources[path]),
                "Canonical source digest differs: " + module)
        infos[module] = info
    require(ledger[MODULE] == PINS["accepted_key"]
            == artifact["actual_ledger_key"]
            == phases["kernel_replay"]["accepted_module_keys"][MODULE],
            "Generic accepted key differs")
    cost = resource["module_totals_seconds"][MODULE]
    require(math.isfinite(cost) and cost == PINS["compile_replay_seconds"]
            == accepted["module_compile_replay_seconds"]
            and 0 <= cost <= 1200
            and resource["monitor_sha256"] == PINS["monitor_sha256"]
            and resource["memory_limit_bytes"] == 6442450944
            and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200,
            "Historical object-bound resource cost differs")
    invocations = [entry for entry in resource["invocations"]
                   if entry["module"] == MODULE and entry["kind"] in ("compile", "replay")]
    require({entry["kind"] for entry in invocations} == {"compile", "replay"}
            and math.isclose(sum(entry["elapsed_seconds"] for entry in invocations),
                             cost, rel_tol=0, abs_tol=1e-12),
            "Historical compile/replay cost lacks matching invocations")
    config_bytes = {path: reader.read(PINS["source_commit"], path, optional=True)
                    for path in CONFIG_PATHS}
    require(digest(config_bytes["tools/verify.py"]) == verification["verification_script_sha256"]
            == resource["canonical_verifier_sha256"]
            and digest(config_bytes["tools/lean_source.py"])
            == verification["verification_support_sha256"]["lean_source.py"],
            "Historical canonical tools differ")
    require(set(TARGET_MEMBERS) == {name for name in members
            if "/P196/W20ScalarT240/MovingNineTail." in name},
            "Generic output member set differs")
    return {"manifest": manifest, "accepted": accepted, "verification": verification,
            "resource": resource, "raw_resource": raw_receipts["resource.json"],
            "raw_receipts": raw_receipts, "members": members, "ledger": ledger,
            "sources": sources, "historical_config": historical, "config_bytes": config_bytes,
            "toolchain": toolchain, "objects": infos}



def bind_current_sources(repo, reader, cfg, bundle):
    """Bind the current combined project without installing the historical registry."""
    require(cfg["generic"] == PINS, "Reviewed Generic intake pins differ")
    head = reader.head()
    require(head == os.environ.get("GITHUB_SHA", head), "Current source commit differs")
    require(PINS["standalone_project"] not in cfg["projects"],
            "Do not register the historical standalone project in the combined gate")
    require(read_regular(repo, PINS["standalone_registry_path"], missing=True) is None
            and reader.read(head, PINS["standalone_registry_path"], optional=True) is None,
            "Historical temporary registry must remain outside the combined worktree")
    final_name = PINS["final_project"]
    final_path = "lean/registry.d/" + final_name + ".json"
    final_raw = read_regular(repo, final_path)
    check_pin(final_raw, cfg["registry_files"][final_path], final_path)
    require(final_raw == reader.read(head, final_path), "Current registry is not committed")
    final_registry = json_data(final_raw)
    require(final_registry == {final_name: cfg["projects"][final_name]},
            "Current CarryBoundary registry differs from reviewed configuration")
    project = final_registry[final_name]
    require(project["modules"].count(MODULE) == 1
            and all(project["endpoints"].count(endpoint) == 1 for endpoint in PINS["endpoints"])
            and sum(item["modules"].count(MODULE) for item in cfg["projects"].values()) == 1
            and all(sum(item["endpoints"].count(endpoint) for item in cfg["projects"].values()) == 1
                    for endpoint in PINS["endpoints"]),
            "Generic module or endpoint registration is missing or duplicated")
    source_hashes = {}
    for module in [MODULE] + PINS["dependency_modules"]:
        path = "lean/" + module.replace(".", "/") + ".lean"
        raw = read_regular(repo, path)
        require(raw == bundle["sources"][path] == reader.read(head, path),
                "Current Generic dependency source differs: " + module)
        source_hashes[path] = digest(raw)
    check_pin(read_regular(repo, SOURCE_PATH), cfg["source_files"][SOURCE_PATH], SOURCE_PATH)
    for path, expected in bundle["config_bytes"].items():
        raw = read_regular(repo, path, missing=True)
        require(raw == expected == reader.read(head, path, optional=True),
                "Current canonical tool or build configuration differs: " + path)
    return {"source_commit": head, "source_files": source_hashes,
            "final_registry": {"path": final_path, "sha256": digest(final_raw)},
            "toolchain": bundle["toolchain"]}


def current_dependencies(repo, bundle, ledger):
    records = {}
    for module in PINS["dependency_modules"]:
        stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
        raw = {suffix: read_regular(repo, stem + suffix)
               for suffix in (".olean", ".ilean", ".trace")}
        expected = bundle["objects"][module]
        for suffix, data in raw.items():
            check_pin(data, expected[suffix], module + suffix)
        key = object_key(bundle["toolchain"], raw[".olean"], raw[".trace"])
        require(key == expected["computed_key"] == bundle["ledger"][module]
                == ledger.get(module), "Current dependency actual ledger key differs: " + module)
        records[module] = {"actual_saved_ledger_key": ledger[module],
                           "olean_sha256": digest(raw[".olean"]),
                           "ilean_sha256": digest(raw[".ilean"]),
                           "trace_sha256": digest(raw[".trace"])}
    return records


def reject_extra_target_outputs(repo):
    for sub in ("build/lib/lean", "build/ir"):
        parent = "lean/.lake/" + sub + "/P196/W20ScalarT240"
        probe = parent + "/MovingNineTail.olean"
        try:
            with parent_fd(repo, probe) as (fd, _):
                for name in os.listdir(fd):
                    if name.startswith("MovingNineTail."):
                        relative = parent[len("lean/"):] + "/" + name
                        require(relative in TARGET_MEMBERS,
                                "Unaccounted preexisting Generic output: " + relative)
        except FileNotFoundError:
            pass


def installation_plan(repo, bundle):
    """No writes until the complete current dependency/output/ledger check passes."""
    ledger_raw = read_regular(repo, LEDGER_PATH)
    ledger = ledger_data(ledger_raw)
    dependencies = current_dependencies(repo, bundle, ledger)
    require(MODULE not in ledger or ledger[MODULE] == bundle["ledger"][MODULE],
            "Conflicting current Generic ledger entry")
    reject_extra_target_outputs(repo)
    outputs = {}
    for name in TARGET_MEMBERS:
        current = read_regular(repo, "lean/" + name, missing=True)
        expected = bundle["members"][name]
        require(current is None or current == expected,
                "Conflicting current Generic output: " + name)
        outputs[name] = current
    return {"ledger_raw": ledger_raw, "ledger": ledger,
            "dependencies": dependencies, "outputs": outputs}


def install_selected(repo, bundle, plan):
    """Copy seven exact files and merge one actual saved entry; never restore the old ledger."""
    require(read_regular(repo, LEDGER_PATH) == plan["ledger_raw"],
            "Current ledger changed after intake planning")
    current_dependencies(repo, bundle, plan["ledger"])
    for name, old in plan["outputs"].items():
        require(read_regular(repo, "lean/" + name, missing=True) == old,
                "Current Generic output changed after planning")
    actions = {}
    for name in TARGET_MEMBERS:
        actions[name] = atomic_write(repo, "lean/" + name, bundle["members"][name],
                                     plan["outputs"][name])
    # Abort if another process wrote the ledger. Such an entry is never overwritten.
    require(read_regular(repo, LEDGER_PATH) == plan["ledger_raw"],
            "Current ledger changed before the selective merge")
    merged = dict(plan["ledger"])
    # The only added value is copied verbatim from the authenticated original ledger.
    merged[MODULE] = bundle["ledger"][MODULE]
    old_other = {key: value for key, value in plan["ledger"].items() if key != MODULE}
    require({key: value for key, value in merged.items() if key != MODULE} == old_other,
            "Selective merge changed unrelated entries")
    merged_raw = plan["ledger_raw"] if merged == plan["ledger"] else json_bytes(merged)
    ledger_action = atomic_write(repo, LEDGER_PATH, merged_raw, plan["ledger_raw"])
    for name in TARGET_MEMBERS:
        require(read_regular(repo, "lean/" + name) == bundle["members"][name],
                "Installed Generic output differs")
    require(read_regular(repo, LEDGER_PATH) == merged_raw,
            "Merged ledger bytes differ")
    current_dependencies(repo, bundle, merged)
    return {"outputs": actions, "ledger_action": ledger_action,
            "ledger_before_sha256": digest(plan["ledger_raw"]),
            "ledger_after_sha256": digest(merged_raw),
            "ledger_entries_before": len(plan["ledger"]),
            "ledger_entries_after": len(merged),
            "unrelated_entries_preserved": len(old_other),
            "unrelated_entries_sha256": digest(json_bytes(old_other)),
            "actual_archived_key": bundle["ledger"][MODULE]}


def load_gate():
    require(len(sys.argv) == 1, "This helper accepts no command-line destinations or overrides")
    repo = Path.cwd().resolve(strict=True)
    require(repo == Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True),
            "Run from the GitHub checkout root")
    reader = GitReader(repo)
    require(Path(reader.command("rev-parse", "--show-toplevel").stdout.decode().strip())
            .resolve(strict=True) == repo, "Unexpected Git checkout root")
    require(reader.head() == os.environ["GITHUB_SHA"], "Checkout does not match GITHUB_SHA")
    gate_root = os.environ["GATE_ROOT"]
    checked_parts(gate_root)
    config_path = gate_root + "/INPUTS.json"
    config_raw = read_regular(repo, config_path)
    require(re.fullmatch(r"[0-9a-f]{64}", os.environ["INPUTS_SHA256"]) is not None
            and digest(config_raw) == os.environ["INPUTS_SHA256"]
            and config_raw == reader.read(reader.head(), config_path),
            "Current gate configuration is not the pinned committed input")
    cfg = json_data(config_raw)
    require(cfg["generic"] == PINS, "Current Generic configuration differs")
    require(Path(__file__).absolute() == repo / gate_root / "gate/generic_cache.py",
            "Unexpected helper source path")
    for name in ("gate/gate.py", "gate/generic_cache.py"):
        relative = gate_root + "/" + name
        raw = read_regular(repo, relative)
        check_pin(raw, cfg["support_files"][name], relative)
        require(raw == reader.read(reader.head(), relative), "Uncommitted gate support source")
    # The sibling settings implementation is itself pinned before it is loaded.
    api = runpy.run_path(str(repo / gate_root / "gate/gate.py"))
    checked_cfg, checked_root = api["settings"]()
    require(checked_cfg == cfg and checked_root.as_posix() == gate_root,
            "Reviewed gate settings disagree")
    runner = Path(os.environ["RUNNER_TEMP"])
    require(runner.is_absolute() and runner.exists() and runner.is_dir(),
            "RUNNER_TEMP must be an existing directory")
    runner = runner.resolve(strict=True)
    require(runner != repo and repo not in runner.parents,
            "Fixed intake receipts must be outside the checkout")
    return repo, reader, cfg, runner, digest(config_raw)


def write_receipt(runner, name, value):
    previous = read_regular(runner, name, missing=True)
    return atomic_write(runner, name, json_bytes(value), previous)


def main():
    runner = None
    report = {"schema": "p196-selective-generic-intake-v1", "status": "failed",
              "module": MODULE, "historical_source_commit": PINS["source_commit"],
              "receipt_commit": PINS["receipt_commit"],
              "retention_commit": PINS["retention_commit"],
              "compiler_or_checker_executed": False,
              "combined_canonical_acceptance_claimed": False}
    try:
        repo, reader, cfg, runner, input_hash = load_gate()
        report.update({"source_commit": reader.head(), "inputs_sha256": input_hash,
                       "helper_sha256": digest(read_regular(
                           repo, cfg["gate_root"] + "/gate/generic_cache.py")),
                       "started_at_utc": datetime.now(timezone.utc).isoformat()})
        write_receipt(runner, REPORT_NAME, {**report, "status": "in-progress"})
        bundle = authenticate_bundle(reader)
        source_binding = bind_current_sources(repo, reader, cfg, bundle)
        plan = installation_plan(repo, bundle)
        previous_resource = read_regular(runner, RESOURCE_NAME, missing=True)
        require(previous_resource is None or previous_resource == bundle["raw_resource"],
                "Conflicting fixed prior-resource receipt")
        atomic_write(runner, RESOURCE_NAME, bundle["raw_resource"], previous_resource)
        installed = install_selected(repo, bundle, plan)
        # Bind the final checked source identity again after filesystem writes.
        require(bind_current_sources(repo, reader, cfg, bundle) == source_binding,
                "Sources changed during selective installation")
        prior_pin = {
            "path": str(runner / RESOURCE_NAME),
            **PINS["receipts"]["resource.json"],
            "source_commit": PINS["source_commit"],
            "receipt_commit": PINS["receipt_commit"],
            "run_id": PINS["run_id"], "job_id": PINS["job_id"],
            "monitor_sha256": PINS["monitor_sha256"]}
        prior = {"module": MODULE, "accepted_key": bundle["ledger"][MODULE],
                 "olean_sha256": bundle["objects"][MODULE][".olean"]["sha256"],
                 "trace_sha256": bundle["objects"][MODULE][".trace"]["sha256"],
                 "compile_replay_seconds": bundle["resource"]["module_totals_seconds"][MODULE],
                 "resource_receipt_pin": prior_pin}
        report.update({
            "status": "passed", "source_binding": source_binding,
            "archived_member_count_verified": len(bundle["members"]),
            "installed_member_count": len(TARGET_MEMBERS),
            "installed_members": {name: bundle["manifest"]["archive"]["members"][name]
                                  for name in TARGET_MEMBERS},
            "dependency_objects": plan["dependencies"], "installation": installed,
            "prior_resource": {MODULE: prior},
            "historical_artifact": {"run_id": PINS["run_id"], "job_id": PINS["job_id"],
                                    "artifact_id": PINS["artifact_id"],
                                    "zip": PINS["zip"], "archive": PINS["archive"],
                                    "ledger": PINS["ledger"]},
            "historical_receipts": PINS["receipts"],
            "temporary_registry_installed": False,
            "finished_at_utc": datetime.now(timezone.utc).isoformat()})
        write_receipt(runner, REPORT_NAME, report)
        print(json.dumps({"status": "passed", "module": MODULE,
                          "receipt": str(runner / REPORT_NAME),
                          "prior_compile_replay_seconds": prior["compile_replay_seconds"]}))
        return 0
    except Exception as error:
        report.update({"status": "failed", "error": str(error),
                       "error_type": type(error).__name__,
                       "finished_at_utc": datetime.now(timezone.utc).isoformat()})
        if runner is not None:
            try:
                write_receipt(runner, REPORT_NAME, report)
            except Exception as receipt_error:
                print("Could not persist failure receipt: " + str(receipt_error), file=sys.stderr)
        print("Selective Generic intake failed: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
