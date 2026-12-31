"""Strict identity/coverage binding for one original final FULL verification run.

This module never invokes Lean, repairs evidence, writes reports, or modifies a
repository. Its caller must independently bind the original runtime/phase files,
the invocation environment, the complete native source inventory and replay
cache before/after the native process. The original run_phase.py format does not
itself contain an environment or runtime-receipt digest.

validate_full_report accepts the original runtime receipt as a JSON path or a
mapping already authenticated by the controller. phase_receipt must be the path
to the original canonical-verification.json so its sibling log can be verified.
The native argv must be exactly:
  [sys.executable, '-B', 'tools/verify.py', '--report-json', ABSOLUTE_REPORT_PATH]
The controller uses a separate clean checkout with HEAD=expected_commit and
HEAD^{tree}=expected_tree. No historical archive or synthetic CI receipt is used.
"""
from __future__ import annotations

import builtins
from collections.abc import Mapping
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import types
from typing import Any


TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED_AXIOMS = ("Classical.choice", "Quot.sound", "propext")
PHASE_NAME = "canonical-verification"
MAX_JSON_BYTES = 128 * 1024 * 1024
MAX_LOG_BYTES = 2 * 1024 * 1024 * 1024
VENDOR_PINS = {
    "check_composed_evidence.py": {
        "bytes": 178720,
        "sha256": "ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2",
        "git_blob": "a7a8153479ce84fbe05ee20d6d0dd693ddb132fb",
    },
    "registry_fragments.py": {
        "bytes": 3107,
        "sha256": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790",
        "git_blob": "cd0b524a26a276719bf060535b98af0982169029",
    },
}
VERIFIER_SHA256 = "c042ba8b675226a7cdd56c9ede7d6f6fabd2914597e2681e1854f0179054251c"
SUPPORT_SHA256 = {
    "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "registry_fragments.py": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790",
}


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _object(value: Any, label: str) -> dict:
    _require(type(value) is dict, label + " must be an object")
    _require(all(type(key) is str for key in value), label + " has a non-string key")
    return value


def _integer(value: Any, label: str, minimum: int = 0) -> int:
    _require(type(value) is int and value >= minimum, label + " must be an integer >= " + str(minimum))
    return value


def _strings(value: Any, label: str) -> list[str]:
    _require(type(value) is list and all(type(item) is str and item for item in value),
             label + " must be a list of nonempty strings")
    return value


def _hex(value: Any, length: int, label: str) -> str:
    _require(type(value) is str and re.fullmatch(r"[0-9a-f]{%d}" % length, value) is not None,
             label + " has an invalid hexadecimal identity")
    return value


def _unique_keys(pairs):
    result = {}
    for key, value in pairs:
        _require(key not in result, "Duplicate JSON key: " + repr(key))
        result[key] = value
    return result


def _invalid_constant(value):
    raise ValueError("Non-finite JSON constant: " + value)


def _decode(raw: bytes, label: str) -> dict:
    try:
        value = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_keys,
                           parse_constant=_invalid_constant)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise ValueError(label + " is not valid UTF-8 JSON") from error
    return _object(value, label)


def _path(value: Any, label: str, directory: bool = False) -> Path:
    _require(isinstance(value, (str, os.PathLike)), label + " must be a filesystem path")
    path = Path(value)
    _require(path.is_absolute(), label + " must be absolute")
    _require(not any(char in str(path) for char in "\0\r\n"), label + " has control delimiters")
    _require(path.resolve(strict=True) == path, label + " must not use symlinks or redirected components")
    if directory:
        _require(path.is_dir(), label + " must be a directory")
    return path


def _stat_key(value):
    return (value.st_dev, value.st_ino, value.st_size, value.st_mtime_ns,
            value.st_ctime_ns, stat.S_IMODE(value.st_mode))


def _identity(raw: bytes) -> dict:
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def _read(path: Path, maximum: int = MAX_JSON_BYTES) -> tuple[bytes, dict]:
    before = path.lstat()
    _require(stat.S_ISREG(before.st_mode), "Not a regular file: " + str(path))
    _require(before.st_size <= maximum, "File exceeds validation size limit: " + str(path))
    descriptor = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(descriptor, "rb") as stream:
        opened = os.fstat(stream.fileno())
        _require(_stat_key(opened) == _stat_key(before), "File changed before read: " + str(path))
        raw = stream.read(maximum + 1)
        after_open = os.fstat(stream.fileno())
    after = path.lstat()
    _require(len(raw) == before.st_size <= maximum
             and _stat_key(before) == _stat_key(after_open) == _stat_key(after),
             "File changed during read: " + str(path))
    return raw, {"path": str(path), **_identity(raw), "mode": oct(stat.S_IMODE(after.st_mode))}


def _stream_identity(path: Path, maximum: int = MAX_LOG_BYTES) -> tuple[bytes, dict]:
    """Hash large logs/runtime binaries with bounded memory and retain a tail."""
    before = path.lstat()
    _require(stat.S_ISREG(before.st_mode) and before.st_size <= maximum,
             "Nonregular or oversized retained file: " + str(path))
    sha256 = hashlib.sha256()
    blob = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    length, tail = 0, b""
    descriptor = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(descriptor, "rb") as stream:
        _require(_stat_key(os.fstat(stream.fileno())) == _stat_key(before), "File changed before hashing")
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            length += len(chunk)
            _require(length <= maximum, "Retained file grew beyond validation limit")
            sha256.update(chunk)
            blob.update(chunk)
            tail = (tail + chunk)[-4096:]
        after_open = os.fstat(stream.fileno())
    after = path.lstat()
    _require(length == before.st_size and _stat_key(before) == _stat_key(after_open) == _stat_key(after),
             "Retained file changed while hashing: " + str(path))
    return tail, {"path": str(path), "bytes": length, "sha256": sha256.hexdigest(),
                  "git_blob": blob.hexdigest(), "mode": oct(stat.S_IMODE(after.st_mode))}


def _receipt(value: Any, label: str, mapping_allowed: bool) -> tuple[dict, dict | None, Path | None]:
    if mapping_allowed and isinstance(value, Mapping):
        # A mapping has no original serialization identity. The controller owns
        # authenticating its original file; never label canonicalized bytes raw.
        _object(value, label)
        raw = json.dumps(value, ensure_ascii=False, allow_nan=False).encode()
        return _decode(raw, label), None, None
    path = _path(value, label)
    raw, identity = _read(path)
    return _decode(raw, label), identity, path


def load_pinned_composer(helper_directory):
    """Load exact source bytes with a private pinned registry-fragment import.

    No sys.path/sys.modules mutation or .pyc write occurs. The original source
    bytes are executed unchanged under non-CLI module names. All other imports
    use Python's normal standard-library import mechanism. No helper function,
    snapshot, archive consumer, verifier, or native command runs during loading.
    """
    try:
        directory = _path(helper_directory, "helper_directory", directory=True)
        sources = {}
        for name, pin in VENDOR_PINS.items():
            path = _path(directory / name, "vendor source")
            raw, identity = _read(path)
            _require({key: identity[key] for key in pin} == pin, "Pinned vendor source differs: " + name)
            sources[name] = raw
        registry = types.ModuleType("_p196_full_registry_fragments")
        registry.__file__ = str(directory / "registry_fragments.py")
        exec(compile(sources["registry_fragments.py"], registry.__file__, "exec"), registry.__dict__)
        normal_import = builtins.__import__

        def pinned_import(name, globals=None, locals=None, fromlist=(), level=0):
            if name == "registry_fragments" and level == 0:
                return registry
            return normal_import(name, globals, locals, fromlist, level)

        composer = types.ModuleType("_p196_full_composed_evidence")
        composer.__file__ = str(directory / "check_composed_evidence.py")
        composer.__dict__["__builtins__"] = {**vars(builtins), "__import__": pinned_import}
        exec(compile(sources["check_composed_evidence.py"], composer.__file__, "exec"), composer.__dict__)
        return composer
    except ValueError:
        raise
    except (OSError, TypeError, KeyError, SyntaxError, RuntimeError) as error:
        raise ValueError("Cannot load pinned composer: " + str(error)) from error


def _git_head(root: Path, expected_commit: str, expected_tree: str) -> None:
    environment = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    environment.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    result = subprocess.run(
        ["git", "--no-optional-locks", "-C", str(root), "rev-parse", "--show-toplevel", "HEAD", "HEAD^{tree}"],
        capture_output=True, text=True, env=environment, timeout=30, check=False)
    _require(result.returncode == 0 and result.stdout.splitlines() == [str(root), expected_commit, expected_tree],
             "Actual candidate Git root/HEAD/tree differs")


def _git_mathematical_map(root: Path, expected_tree: str) -> dict[str, str]:
    environment = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    environment.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    result = subprocess.run(
        ["git", "--no-optional-locks", "-C", str(root), "ls-tree", "-rz", "--full-tree", expected_tree, "--", "lean"],
        capture_output=True, env=environment, timeout=30, check=False)
    _require(result.returncode == 0, "Cannot read the exact candidate mathematical Git tree")
    inputs = {}
    for record in result.stdout.split(b"\0"):
        if not record:
            continue
        header, encoded_name = record.split(b"\t", 1)
        mode, kind, blob = header.decode("ascii").split()
        name = encoded_name.decode("utf-8")
        path = Path(name)
        if name.startswith("lean/") and ".lake" not in path.parts and (
                path.suffix in {".lean", ".json", ".toml"} or path.name == "lean-toolchain"):
            _require(kind == "blob" and mode in {"100644", "100755"} and name not in inputs,
                     "Candidate contains a nonregular or duplicate mathematical input")
            inputs[name] = _hex(blob, 40, "candidate mathematical blob")
    return inputs


def _no_mathematical_links(root: Path) -> None:
    lean = _path(root / "lean", "Lean root", directory=True)
    for parent, directories, names in os.walk(lean, followlinks=False):
        directories[:] = [name for name in directories if name != ".lake"]
        for name in directories:
            _require(not (Path(parent) / name).is_symlink(), "Symlinked mathematical directory")
        for name in names:
            if name.endswith((".lean", ".json", ".toml")) or name == "lean-toolchain":
                _require(not (Path(parent) / name).is_symlink(), "Symlinked mathematical input")


def _timestamp(value: Any, label: str) -> datetime:
    _require(type(value) is str, label + " must be a timestamp string")
    result = datetime.fromisoformat(value.replace("Z", "+00:00"))
    _require(result.tzinfo is not None, label + " must include a timezone")
    return result


def _runtime_identity(record: Any, label: str, expected_path: Path | None = None) -> dict:
    record = _object(record, label)
    _require(set(record) == {"path", "bytes", "sha256", "mode"}, label + " identity fields differ")
    path = _path(record["path"], label + " path")
    if expected_path is not None:
        _require(path == expected_path, label + " belongs to another candidate")
    _integer(record["bytes"], label + " bytes")
    _hex(record["sha256"], 64, label + " SHA-256")
    _require(type(record["mode"]) is str and re.fullmatch(r"0o[0-7]{3,4}", record["mode"]),
             label + " file mode is invalid")
    _, current = _stream_identity(path)
    _require({key: current[key] for key in record} == record, label + " current file identity differs")
    return record


def _validate_runtime(runtime: dict, root: Path, report: dict, phase: dict) -> dict:
    _require(type(runtime["schema_version"]) is int and runtime["schema_version"] == 1
             and runtime["status"] == "tools-prepared"
             and runtime["toolchain"] == TOOLCHAIN and runtime["lean_commit"] == LEAN_COMMIT
             and runtime["checker_commit"] == CHECKER_COMMIT
             and runtime["native_verification"] == "not-run" and runtime["main_updated"] is False,
             "Original runtime preparation did not pass with the exact official pins")
    lean = _object(runtime["lean"], "runtime Lean observation")
    _require(type(lean["version"]) is str and "version 4.19.0," in lean["version"]
             and lean["githash"] == LEAN_COMMIT and report["compiler_version"] == lean["version"],
             "Actual compiler version or Git identity differs")
    _runtime_identity(runtime["toolchain_file"], "runtime toolchain", root / "lean/lean-toolchain")
    _runtime_identity(lean["native"], "native Lean")
    _runtime_identity(lean["wrapper"], "Lean wrapper")
    _runtime_identity(runtime["checker_native"], "native checker")
    wrapper = _runtime_identity(runtime["checker_wrapper"], "checker wrapper")
    source = _object(runtime["checker_source"], "checker source observation")
    _require(source["commit"] == CHECKER_COMMIT and source["clean_before_and_after_build"] is True,
             "Official checker source observation differs")
    exports = {
        "LEAN4CHECKER": wrapper["path"], "LEAN_NUM_THREADS": "1", "ELAN_TOOLCHAIN": TOOLCHAIN,
        "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1",
    }
    _require(runtime["exports"] == exports, "Prepared runtime exports differ")
    limits = {"wall_seconds": 1200, "cpu_seconds": 1200,
              "virtual_memory_kib": 8388608, "stack_kib": 65536}
    for key, expected in limits.items():
        _require(type(runtime[key]) is int and runtime[key] == expected, "Runtime limit differs: " + key)
    _require(runtime["checker_smoke_test"] == "Init.Prelude only", "Runtime preparation scope differs")
    selectors = _object(runtime["alternate_lean_selectors"], "alternate compiler selectors")
    _require(selectors["required_absent_at_gate"] == ["LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN"],
             "Required absent compiler selectors differ")
    _require(_timestamp(runtime["finished_at"], "runtime finish")
             <= _timestamp(phase["started_at"], "native phase start"), "Runtime preparation follows the native phase")
    return {"toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT, "checker_commit": CHECKER_COMMIT,
            "compiler_version": lean["version"], "exports": exports, "file_identities_rechecked": True}


def _validate_phase(phase: dict, phase_path: Path, root: Path, raw_path: Path,
                    expected_commit: str, expected_tree: str) -> dict:
    expected_argv = [sys.executable, "-B", "tools/verify.py", "--report-json", str(raw_path)]
    _require(Path(sys.executable).is_absolute(), "Validator interpreter must have an absolute executable path")
    _require(type(phase["schema_version"]) is int and phase["schema_version"] == 1
             and phase["phase"] == PHASE_NAME and phase["status"] == "passed"
             and phase["argv_exact"] is True and phase["argv"] == expected_argv
             and phase["cwd"] == str(root), "Original full native phase/argv/cwd differs")
    _require(type(phase["returncode"]) is int and phase["returncode"] == 0
             and type(phase["runner_exit_code"]) is int and phase["runner_exit_code"] == 0
             and phase.get("interruption_signal") is None
             and not phase.get("evidence_finalization_errors")
             and not phase.get("terminated_remaining_descendants"), "Native phase did not complete successfully")
    _require(phase["native_acceptance"] == "not-assessed", "Phase runner must not infer native acceptance")
    source = _object(phase["source"], "phase source")
    _require(source["status"] == "git-head-identity" and source["commit"] == expected_commit
             and source["tree"] == expected_tree, "Native phase candidate source differs")
    run = _object(phase["run"], "phase run context")
    _require(run["P196_CANDIDATE_COMMIT"] == expected_commit
             and run["P196_CANDIDATE_TREE"] == expected_tree
             and run["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm", "Native phase run/candidate context differs")
    _hex(run["GITHUB_SHA"], 40, "control commit")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        _require(type(run[key]) is str and re.fullmatch(r"[1-9][0-9]*", run[key]), "Invalid original run identity: " + key)
    _require(type(run["GITHUB_JOB"]) is str and bool(run["GITHUB_JOB"]), "Missing original job identity")
    log = _object(phase["log"], "native phase log")
    _require(log["path"] == PHASE_NAME + ".log" and log["finalization"] == "completed"
             and log["file_fsync_succeeded"] is True, "Original native log was not durably finalized")
    log_path = _path(phase_path.parent / log["path"], "native phase log")
    raw_log_tail, identity = _stream_identity(log_path)
    for key in ("bytes", "stream_bytes"):
        _require(type(log[key]) is int and log[key] == identity["bytes"], "Native log byte count differs")
    for key in ("sha256", "stream_sha256"):
        _require(log[key] == identity["sha256"], "Native log or original stream digest differs")
    _require(raw_log_tail.splitlines() and raw_log_tail.splitlines()[-1] == b"ALL CHECKS PASSED",
             "Original native log lacks the exact final full completion marker")
    return identity


def _validate_build_streams(root, raw_path, phase, build):
    capture_path = _path(raw_path.parent / "native-build-capture.json", "native build capture")
    capture_raw, capture_pin = _read(capture_path, 262144)
    capture = _decode(capture_raw, "native build capture")
    _require(capture == build.get("complete_streams")
             and capture.get("schema") == "p196.native-build.complete-streams.v1"
             and capture.get("status") == "COMPLETE_NATIVE_BUILD_STREAMS"
             and capture.get("complete") is True and capture.get("overflow") is False
             and capture.get("errors") == [] and capture.get("process_started") is True
             and capture.get("returncode") == 0 and type(capture.get("returncode")) is int
             and capture.get("argv") == ["lake", "build"] and capture.get("argv_exact") is True
             and capture.get("cwd") == str(root / "lean")
             and capture.get("maximum_combined_bytes") == 16 * 1024 * 1024
             and capture.get("native_acceptance") is False,
             "Complete exact FULL build streams were not retained")
    _require(_timestamp(phase["started_at"], "native start")
             <= _timestamp(capture["started_at"], "build start")
             <= _timestamp(capture["finished_at"], "build finish")
             <= _timestamp(phase["finished_at"], "native finish"),
             "Build stream timing is outside the actual native phase")
    streams = _object(capture.get("streams"), "native build streams")
    _require(set(streams) == {"stdout", "stderr"}, "Native build stream set differs")
    outputs, total = {}, 0
    for name in ("stdout", "stderr"):
        leaf = "native-build." + name
        raw, observed = _read(_path(raw_path.parent / leaf, "native build " + name), 16 * 1024 * 1024)
        _require(streams[name] == {"path": leaf, **_identity(raw)},
                 "Complete native build stream identity differs: " + name)
        outputs[name] = observed
        total += len(raw)
    _require(type(capture.get("retained_bytes")) is int
             and capture["retained_bytes"] == total <= 16 * 1024 * 1024,
             "Native build combined stream bound differs")
    return {"receipt": capture_pin, **outputs, "complete": True,
            "maximum_combined_bytes": 16 * 1024 * 1024}


def validate_full_report(root, raw_report_path, expected_commit, expected_tree,
                         runtime_receipt, phase_receipt, helper_directory):
    """Validate one original FULL report against the exact current clean candidate.

    Returns a structured checked summary; raises ValueError on any failed input,
    binding, coverage, or identity requirement. It only reads original evidence.
    This is not a substitute for the caller's native invocation, full native
    before/after source/cache guards, runtime-environment binding, or provenance.
    """
    try:
        root = _path(root, "candidate root", directory=True)
        raw_path = _path(raw_report_path, "raw report")
        _hex(expected_commit, 40, "expected candidate commit")
        _hex(expected_tree, 40, "expected candidate tree")
        composer = load_pinned_composer(helper_directory)
        raw, raw_identity = _read(raw_path)
        report = _decode(raw, "raw full report")
        runtime, runtime_identity, runtime_path = _receipt(runtime_receipt, "runtime receipt", True)
        phase, phase_identity, phase_path = _receipt(phase_receipt, "phase receipt", False)
        _git_head(root, expected_commit, expected_tree)
        log_identity = _validate_phase(phase, phase_path, root, raw_path, expected_commit, expected_tree)
        _require(type(report["schema"]) is int and report["schema"] == 1
                 and report["status"] == "passed" and report["errors"] == []
                 and report["mode"] == "full" and report["base"] is None
                 and report["source_commit"] == expected_commit, "Raw report is not the original passed full candidate report")
        _no_mathematical_links(root)
        snapshot = composer.snapshot(root)
        _require(snapshot["input_git_blob_sha1"] == _git_mathematical_map(root, expected_tree),
                 "Actual mathematical inputs do not equal the exact candidate Git tree")
        modules, registry = snapshot["source_modules_sha256"], snapshot["registry"]
        projects = _object(registry["projects"], "current registry projects")
        _require(report["source_modules_sha256"] == modules, "Full source universe differs from actual candidate bytes")
        selected = _strings(report["requested_build_modules"], "requested build modules")
        _require(selected == sorted(modules), "Full build scope does not contain every current module exactly once")
        audited = _strings(report["requested_audit_projects"], "requested audit projects")
        _require(audited == sorted(projects), "Full audit scope does not contain every current project exactly once")
        audits = _object(report["endpoint_audits"], "endpoint audits")
        # verify.py requests every project, but intentionally emits no audit
        # record for a project with no endpoints. Preserve that exact behavior.
        endpoint_projects = {name for name, project in projects.items() if project["endpoints"]}
        _require(set(audits) == endpoint_projects, "Full endpoint audits omit or add a nonempty contract")
        endpoint_count = 0
        for name, project in projects.items():
            endpoints = _strings(project["endpoints"], "registered endpoints for " + name)
            if not endpoints:
                continue
            audit = _object(audits[name], "endpoint audit for " + name)
            _require(audit["requested"] == endpoints, "Exact endpoint contract differs for " + name)
            _object(audit["observed_axioms"], "observed endpoint axioms for " + name)
            for observed in audit["observed_axioms"].values():
                _strings(observed, "observed axioms for " + name)
            endpoint_count += len(endpoints)
        _require(_integer(report["registered_projects"], "registered project count") == len(projects)
                 and _integer(report["registered_endpoint_entries"], "registered endpoint count") == endpoint_count,
                 "Full registered project/endpoint counts differ")
        current_axioms = _strings(registry["allowed_axioms"], "current axiom policy")
        _require(sorted(current_axioms) == list(ALLOWED_AXIOMS)
                 and report["allowed_axioms"] == list(ALLOWED_AXIOMS), "Allowed-axiom policy differs")
        _require(report["toolchain"] == snapshot["toolchain"] == TOOLCHAIN, "Full report/current toolchain differs")
        _require(report["registry_sha256"] == composer.sha256(json.dumps(registry, sort_keys=True).encode()),
                 "Full report registry fingerprint differs")
        for name, expected in {"verify.py": VERIFIER_SHA256, **SUPPORT_SHA256}.items():
            _, identity = _read(_path(root / "tools" / name, "current verifier source"))
            _require(identity["sha256"] == expected, "Current pinned verifier/support source differs: " + name)
        _require(report["verification_script_sha256"] == VERIFIER_SHA256
                 and report["verification_support_sha256"] == SUPPORT_SHA256, "Report verifier/support identities differ")
        phases = _object(report["phases"], "report phases")
        _require(set(phases) == {"rules", "build", "kernel_replay", "axioms"}, "Raw report phase set differs")
        for name, value in phases.items():
            _object(value, "report phase " + name)
            _require(value["status"] == "passed" and value.get("errors", []) == [], "Raw report phase did not pass: " + name)
        build, replay, axiom = phases["build"], phases["kernel_replay"], phases["axioms"]
        _require(_integer(build["returncode"], "build return code") == 0
                 and _integer(build["selected_module_count"], "selected module count") == len(modules),
                 "Full build completion/count differs")
        build_streams = _validate_build_streams(root, raw_path, phase, build)
        for key in ("module_count", "accepted_unchanged_count", "requested_replay_count", "incomplete_count"):
            _integer(replay[key], "replay " + key)
        _require(_integer(report["kernel_replay_batch_size"], "report replay batch size", 1) == 1
                 and _integer(replay["batch_size"], "phase replay batch size", 1) == 1,
                 "Replay batch size differs from exact prepared runtime")
        _integer(axiom["endpoint_entries_checked"], "checked endpoint count")
        keys = _object(replay["accepted_module_keys"], "accepted replay keys")
        for key in keys.values():
            _hex(key, 64, "accepted replay key")
        # The historical composer assumes requested projects all have endpoints.
        # Full original project coverage was checked above. Project only this
        # one field for its internal audit-consistency check; original bytes and
        # all actual audit observations remain untouched.
        phase_view = report if endpoint_projects == set(projects) else {
            **report, "requested_audit_projects": sorted(endpoint_projects)}
        composer.validate_phases(phase_view, "original final integrated FULL report")
        runtime_summary = _validate_runtime(runtime, root, report, phase)
        _require(_timestamp(phase["started_at"], "native start")
                 <= _timestamp(report["started_at_utc"], "report start")
                 <= _timestamp(report["updated_at_utc"], "report update")
                 <= _timestamp(phase["finished_at"], "native finish"),
                 "Raw report timestamps do not belong to the native phase")
        _git_head(root, expected_commit, expected_tree)
        _require(_read(raw_path)[1] == raw_identity, "Original raw report changed during validation")
        _require(_read(phase_path)[1] == phase_identity, "Original phase receipt changed during validation")
        _require(_stream_identity(Path(log_identity["path"]))[1] == log_identity,
                 "Original native log changed during validation")
        if runtime_path is not None:
            _require(_read(runtime_path)[1] == runtime_identity, "Original runtime receipt changed during validation")
        return {
            "schema": "p196.final-integrated-full.report-validation.v1", "status": "passed", "mode": "full",
            "candidate": {"root": str(root), "commit": expected_commit, "tree": expected_tree},
            "report": raw_identity, "phase_receipt": phase_identity, "phase_log": log_identity,
            "runtime_receipt": runtime_identity, "runtime": runtime_summary,
            "native_build_streams": build_streams,
            "coverage": {"active_modules": len(modules), "mathematical_inputs": len(snapshot["input_git_blob_sha1"]),
                         "registered_projects": len(projects), "endpoint_entries": endpoint_count},
            "identity": {"source_tree_sha256": report["source_tree_sha256"],
                         "registry_sha256": report["registry_sha256"],
                         "input_fingerprint_sha256": composer.fingerprint(snapshot["input_git_blob_sha1"]),
                         "verification_script_sha256": VERIFIER_SHA256,
                         "verification_support_sha256": dict(SUPPORT_SHA256)},
            "kernel_replay": {key: replay[key] for key in
                              ("module_count", "accepted_unchanged_count", "requested_replay_count", "incomplete_count")},
            "projects_without_endpoints": sorted(set(projects) - endpoint_projects),
            "empty_contract_projection": {
                "applied": endpoint_projects != set(projects),
                "projected_field": "requested_audit_projects",
                "original_requested_project_count": len(projects),
                "validated_nonempty_audit_count": len(endpoint_projects),
                "original_report_modified": False,
            },
            "original_report_untouched": True, "validation_performed_native_execution": False,
            "runtime_invocation_environment_binding": "independently enforced by the calling controller",
        }
    except ValueError:
        raise
    except (OSError, KeyError, TypeError, AttributeError, OverflowError, RuntimeError, subprocess.SubprocessError) as error:
        raise ValueError("Full report validation failed: " + str(error)) from error
