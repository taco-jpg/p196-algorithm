#!/usr/bin/env python3
"""Install the fixed six-custody preparation inputs in a restored source workspace.

This caller invokes only the unchanged preparer's read-only preparation route.
It never invokes the prepared transaction, stages files, or accepts native proof.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import time
import traceback

REPOSITORY = "taco-jpg/p196-algorithm"
ROOT = Path("/workspace/library-files/.p196-review104")
TARGET = ROOT / "final_union"
HERE = ROOT / "operational_custody6_preparation"
OUTPUT = HERE / "caller"
MATERIALIZATION = ROOT / "continuation_preparation_01/materialization/materialization-receipt.json"
RUNNER = ROOT / "continuation_preparation_01/controls/run_phase.py"
MAP = "docs/history/physical_migration.json"
HEAD = "f1456b7c541ac609c61e2124121ae82f9aeb8712"
TREE = "89f8e643cce4ff8a71b8b151a4cd8b390686ca9b"
SPEC = "f2fe5139d5f2e2919a6edb922c9fd10a1f9dfb6d"
MAP_PIN = {"bytes": 56438118, "sha256": "51408907cfdc47fe6f87fc357d72425f7bf26fda6c07e4d489dbf78c6f14f5f2", "git_blob": "68520373f2a5ef34561654eb4d65b8aec4a71b91"}
FRAGMENT_PIN = {"bytes": 13111, "sha256": "2a9788d4f42fd901f3460c47329df3c9a4ebe60ef7e27c3ddf9efc5673cc34be", "git_blob": "9ac4c36b400b5237198d38a23d1b928bb673acab"}
RUNNER_PIN = {"bytes": 15646, "sha256": "f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429", "git_blob": "97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"}
PREPARER_PIN = {"bytes": 18443, "sha256": "84eaa32be8e989e7604ebbf566d75c28e217e5af0780a294542f57b9bd2fb858", "git_blob": "efa8fe013e265900181d666bd5d9c570cdcfe496"}
TEMPLATE_PIN = {"bytes": 512, "sha256": "536657bb5319ccd2b99d198d80b21fb3a013ddf1c41010bef270f50963c63ce5", "git_blob": "7a86493c46e1e03afcf802d61ff51b7d9cdb3942"}
NATIVE_PIN = {"bytes": 3378716, "sha256": "eba7471764c0486024d78e75c852906b095f59526d7a9a111625e403ae9129fd", "git_blob": "010e1675c005b978821313fbdc0481ebec825fc4"}
RESTORER_PIN = {"bytes":52276,"sha256":"9a579971849a1c3caf58fe8e85ad86de7cdbff857bb90e53ffc1ff6b7d5ab490","git_blob":"4dead009193c3f52f6e4dd1b7c9ef10ef17eeae3"}
NATIVE_IDENTITY = "735ac8fe477be29aee2446a8998f81cd6dd1cf9382338073c643222be29db3e5"
PHASE = "prepare-operational-custody-six"
PHASE_SECONDS = 600
MAX_BLOB = 32 * 1024**2
MAX_CONTROLS = 128 * 1024**2
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
OWNED = False
OWNED_ROOT_INODE = None
OWNED_OUTPUT_INODE = None
INSTALLED = []
WATCHED = {}
BEFORE = None
SOURCE_ROWS = None
CONTROLLER_ROOT = None
CONTROLLER_COMMIT = None

class BootstrapError(RuntimeError):
    pass

def need(value, message):
    if not value:
        raise BootstrapError(message)

def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda _: (_ for _ in ()).throw(BootstrapError("Nonfinite JSON")))

def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def file_identity(path):
    size = path.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            h.update(chunk); g.update(chunk); count += len(chunk)
    need(count == size and path.stat().st_size == size, "File changed during identity read")
    return {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

def regular(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, "Noncanonical input path")
    need(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(), "Expected regular input")
    return path.read_bytes()

def fresh(path, raw, mode=0o600):
    need(path.parent.resolve(strict=True) == path.parent, "Redirected output ancestry")
    with path.open("xb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    path.chmod(mode)

def bind(raw, pin):
    need(set(pin) == {"bytes", "sha256", "git_blob"}, "Source identity fields differ")
    need(type(pin["bytes"]) is int and 0 <= pin["bytes"] <= MAX_BLOB
         and HEX40.fullmatch(pin["git_blob"]), "Invalid source identity")
    actual = identity(raw)
    need(actual["bytes"] == pin["bytes"] and actual["git_blob"] == pin["git_blob"],
         "Source bytes or Git identity differ")
    need(pin["sha256"] is None or (HEX64.fullmatch(pin["sha256"]) and actual["sha256"] == pin["sha256"]),
         "Source SHA256 differs")
    return actual

def relative(value):
    path = PurePosixPath(value)
    need(value and not path.is_absolute() and path.parts and path.as_posix() == value
         and all(x not in (".", "..", ".git") for x in path.parts) and "\\" not in value and "\0" not in value,
         "Invalid source-relative path")
    return path

def select(value, pointer):
    need(isinstance(pointer, list), "Pointer must be explicit")
    for key in pointer:
        if isinstance(value, dict):
            need(type(key) is str and key in value, "Missing JSON member")
        elif isinstance(value, list):
            need(type(key) is int and 0 <= key < len(value), "Invalid JSON array offset")
        else:
            raise BootstrapError("Pointer crosses a scalar")
        value = value[key]
    need(type(value) is str, "Selected embedded source must be complete UTF8 text")
    return value.encode("utf-8")


def environment():
    result = {key: value for key, value in os.environ.items()
              if not key.startswith("GIT_")
              and key not in {"GITHUB_TOKEN", "GH_TOKEN", "PYTHONHOME", "PYTHONPATH"}}
    result.update(PYTHONOPTIMIZE="0", PYTHONDONTWRITEBYTECODE="1",
                  GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                  GIT_CONFIG_SYSTEM=os.devnull, GIT_NO_REPLACE_OBJECTS="1",
                  GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0",
                  GIT_TERMINAL_PROMPT="0", GIT_ALLOW_PROTOCOL="")
    return result

def git_at(root, *args):
    need(args and args[0] in {"rev-parse", "status", "show", "ls-tree", "ls-files", "for-each-ref"},
         "Only bounded read-only Git observations are permitted")
    result = subprocess.run(
        ["git", "--no-replace-objects", "--literal-pathspecs",
         "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false", "-C", str(root), *args],
        env=environment(), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, timeout=120, check=False)
    need(result.returncode == 0, "Required local Git observation failed: " + repr(args))
    return result.stdout

def git(*args):
    return git_at(TARGET, *args)

def pin_fields(record):
    need(isinstance(record, dict), "Input descriptor must be an object")
    result = {key: record[key] for key in ("bytes", "sha256", "git_blob")}
    need(type(result["sha256"]) is str and HEX64.fullmatch(result["sha256"]),
         "A complete actual SHA256 is required")
    return result

def watch(path, expected=None):
    raw = regular(path)
    observed = identity(raw)
    if expected is not None:
        bind(raw, pin_fields(expected))
    permissions = stat.S_IMODE(path.lstat().st_mode)
    record = {"path": str(path), **observed, "filesystem_mode": permissions}
    if str(path) in WATCHED:
        need(WATCHED[str(path)] == record, "Bound input changed: " + str(path))
    WATCHED[str(path)] = record
    return raw

def watched_descriptor(path):
    return {key: WATCHED[str(path)][key] for key in ("path", "bytes", "sha256", "git_blob")}

def runtime_input(record, label):
    need(isinstance(record, dict) and set(record) == {"path", "bytes", "sha256", "git_blob"},
         "Unbound runtime descriptor: " + label)
    need(type(record["path"]) is str, "Runtime path remains unbound: " + label)
    path = Path(record["path"])
    need(path.is_absolute() and not path.is_relative_to(HERE)
         and not path.is_relative_to(TARGET), "Runtime input overlaps prepared output or repository")
    raw = watch(path, record)
    return path, raw

def absent(path):
    need(path.resolve(strict=False) == path and not path.exists() and not path.is_symlink(),
         "Output must be absent: " + str(path))

def put(path, raw, mode=0o600):
    need(OWNED and path.is_relative_to(HERE)
         and path.resolve(strict=False) == path
         and (HERE.lstat().st_dev, HERE.lstat().st_ino) == OWNED_ROOT_INODE,
         "Write escaped or lost the new preparation namespace")
    if path.is_relative_to(OUTPUT):
        need(OWNED_OUTPUT_INODE is not None
             and (OUTPUT.lstat().st_dev, OUTPUT.lstat().st_ino) == OWNED_OUTPUT_INODE,
             "Caller evidence directory ownership was lost")
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    fresh(path, raw, mode)
    need(regular(path) == raw and stat.S_IMODE(path.lstat().st_mode) == mode,
         "Output byte or mode readback differs")
    return {"path": str(path), **identity(raw), "filesystem_mode": mode}

def controller_guard():
    need(git_at(CONTROLLER_ROOT, "rev-parse", "HEAD").decode().strip() == CONTROLLER_COMMIT,
         "Controller checkout HEAD changed")
    need(git_at(CONTROLLER_ROOT, "status", "--porcelain=v1", "-z", "--untracked-files=all") == b"",
         "Exact controller checkout is not clean")

def canonical_snapshot():
    lock = TARGET / ".git/index.lock"
    absent(lock)
    need((TARGET / ".git").is_dir() and not (TARGET / ".git").is_symlink()
         and (TARGET / ".git").resolve(strict=True) == TARGET / ".git",
         "Standalone canonical Git directory is required")
    need(git("rev-parse", "--show-toplevel").decode().strip() == str(TARGET)
         and git("rev-parse", "--absolute-git-dir").decode().strip() == str(TARGET / ".git"),
         "Wrong canonical source or index owner")
    result = {
        "head": git("rev-parse", "HEAD"),
        "head_raw": regular(TARGET / ".git/HEAD"),
        "head_mode": stat.S_IMODE((TARGET / ".git/HEAD").lstat().st_mode),
        "index": regular(TARGET / ".git/index"),
        "index_mode": stat.S_IMODE((TARGET / ".git/index").lstat().st_mode),
        "stage_stream": git("ls-files", "--stage", "-z"),
        "map": regular(TARGET / MAP),
        "map_mode": stat.S_IMODE((TARGET / MAP).lstat().st_mode),
        "refs": git("for-each-ref", "--format=%(refname)%00%(objectname)")}
    need(result["head"] == (HEAD + "\n").encode()
         and identity(result["map"]) == MAP_PIN, "Initial restored source cut differs")
    absent(lock)
    return result

def source_guards(value):
    return {"head": identity(value["head_raw"]), "index": identity(value["index"]),
            "stage_stream": identity(value["stage_stream"]), "map": identity(value["map"])}

def disk_source_rows():
    indexed = index_rows()
    need(len(indexed) == 19091 and indexed == tree_rows(TREE),
         "Complete staged inventory differs from genuine restored89f8")
    rows = []
    for name, (mode, blob) in sorted(indexed.items()):
        path = TARGET.joinpath(*relative(name).parts)
        need(path.resolve(strict=True) == path and not path.is_symlink()
             and stat.S_ISREG(path.lstat().st_mode), "Canonical source is not a regular file")
        permissions = stat.S_IMODE(path.lstat().st_mode)
        need(permissions == (0o755 if mode == "100755" else 0o644), "Canonical source mode differs")
        record = file_identity(path)
        need(record["git_blob"] == blob
             and stat.S_IMODE(path.lstat().st_mode) == permissions,
             "Canonical source body or mode differs from restored tree")
        rows.append({"path": name, "mode": mode, **record})
    return rows

def guard(full=False):
    controller_guard()
    for record in WATCHED.values():
        path = Path(record["path"])
        need(path.resolve(strict=True) == path and not path.is_symlink()
             and stat.S_ISREG(path.lstat().st_mode), "Bound input is no longer regular")
        need(file_identity(path) == pin_fields(record)
             and stat.S_IMODE(path.lstat().st_mode) == record["filesystem_mode"],
             "Bound source or runtime evidence changed: " + str(path))
    need(canonical_snapshot() == BEFORE, "Canonical HEAD/index/stage/map/refs changed")
    if full:
        need(disk_source_rows() == SOURCE_ROWS, "Complete canonical source bodies or modes changed")
        need(canonical_snapshot() == BEFORE, "Canonical context changed during source-body guard")

def tree_rows(revision):
    result = {}
    for item in git('ls-tree', '-r', '-z', '--full-tree', revision).split(b'\0'):
        if not item:
            continue
        head, path = item.split(b'\t', 1)
        mode, kind, blob = head.decode('ascii').split()
        name = path.decode('utf-8')
        need(kind == 'blob' and mode in {'100644', '100755'} and name not in result,
             'Unsupported or duplicate source-tree entry')
        result[name] = (mode, blob)
    return result


def index_rows():
    result = {}
    for item in git('ls-files', '--stage', '-z').split(b'\0'):
        if not item:
            continue
        head, path = item.split(b'\t', 1)
        mode, blob, stage = head.decode('ascii').split()
        name = path.decode('utf-8')
        need(stage == '0' and name not in result, 'Unmerged or duplicate index entry')
        result[name] = (mode, blob)
    return result


def run_preparer(request_path, request_raw):
    guard()
    python = str(Path(sys.executable).resolve(strict=True))
    child = [python, "-I", "-B", str(HERE / "prepare_component.py"),
             "--request", str(request_path), "--request-sha256", sha(request_raw)]
    command = ["/usr/bin/timeout", "--signal=TERM", "--kill-after=10s",
               str(PHASE_SECONDS + 30) + "s", python, "-I", "-B", str(RUNNER),
               "--evidence-dir", str(OUTPUT / "phases"), "--timeout", str(PHASE_SECONDS),
               PHASE, "--", *child]
    launch = {"schema": "p196.operational-custody-six.preparer-launch.v1",
              "argv": command, "child_argv": child, "cwd": str(TARGET),
              "python_optimize": sys.flags.optimize, "bytecode_disabled": sys.dont_write_bytecode,
              "phase_seconds": PHASE_SECONDS, "outer_timeout_seconds": PHASE_SECONDS + 30,
              "kill_after_seconds": 10, "python_wait_timeout_seconds": PHASE_SECONDS + 50,
              "returncode": None, "error": None}
    put(OUTPUT / "launcher-start.json", encode(launch))
    stdout_path, stderr_path = OUTPUT / "launcher.stdout", OUTPUT / "launcher.stderr"
    started = time.monotonic()
    result = None
    primary = None
    stdout = stderr = None
    finalization_errors = []
    try:
        stdout = stdout_path.open("xb")
        stderr = stderr_path.open("xb")
        os.fchmod(stdout.fileno(), 0o600)
        os.fchmod(stderr.fileno(), 0o600)
        result = subprocess.run(command, cwd=TARGET, env=environment(),
                                stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                timeout=PHASE_SECONDS + 50, check=False)
        launch["returncode"] = result.returncode
    except BaseException as error:
        primary = error
        launch["error"] = {"type": type(error).__name__, "message": str(error)[:2048]}
    finally:
        for label, stream in (("stdout", stdout), ("stderr", stderr)):
            if stream is None:
                continue
            for operation, action in (("flush", stream.flush),
                                      ("fsync", lambda: os.fsync(stream.fileno())),
                                      ("close", stream.close)):
                try:
                    action()
                except BaseException as error:
                    finalization_errors.append({"stream": label, "operation": operation,
                                                "type": type(error).__name__,
                                                "message": str(error)[:2048]})
    launch["finalization_errors"] = finalization_errors
    launch["elapsed_seconds"] = round(time.monotonic() - started, 6)
    for name, path in (("stdout", stdout_path), ("stderr", stderr_path)):
        launch[name] = {"path": str(path), **file_identity(path)} if path.is_file() and not path.is_symlink() else None
    put(OUTPUT / "launcher-terminal.json", encode(launch))
    need(primary is None and not finalization_errors and result is not None and result.returncode == 0,
         "Unchanged preparer phase did not finish successfully")
    phase_path = OUTPUT / "phases" / (PHASE + ".json")
    phase_raw = watch(phase_path)
    record = parse(phase_raw)
    need(record.get("schema_version") == 1 and record.get("phase") == PHASE
         and record.get("status") == "passed" and record.get("returncode") == 0
         and record.get("runner_exit_code") == 0 and record.get("argv_exact") is True
         and record.get("argv") == child and record.get("cwd") == str(TARGET)
         and record.get("timeout_seconds") == PHASE_SECONDS
         and record.get("interruption_signal") is None,
         "Complete successful phase evidence is absent")
    log_path = OUTPUT / "phases" / (PHASE + ".log")
    observed_log = file_identity(log_path)
    log = record.get("log", {})
    need(log.get("path") == PHASE + ".log" and log.get("bytes") == observed_log["bytes"]
         and log.get("sha256") == observed_log["sha256"]
         and log.get("stream_bytes") == observed_log["bytes"]
         and log.get("stream_sha256") == observed_log["sha256"]
         and log.get("file_fsync_succeeded") is True
         and log.get("finalization") == "completed",
         "Complete phase log differs from terminal evidence")
    watch(log_path, observed_log)
    guard()
    return {"launcher": {"path": str(OUTPUT / "launcher-terminal.json"), **file_identity(OUTPUT / "launcher-terminal.json")},
            "phase": watched_descriptor(phase_path), "log": watched_descriptor(log_path)}

def bound_preparation_receipt(actual_request, materialization_guards):
    path = HERE / "component/preparation-receipt.json"
    raw = watch(path)
    receipt = parse(raw)
    expected = {
        "schema": "p196.operational-custody-six.actual-preparation.v1",
        "executed": True, "status": "PREPARED_UNAPPLIED",
        "component": str(HERE / "component"), "target": str(TARGET),
        "base_commit": "517b895d18591aaa1fb7730d1e016de89cc23153",
        "source_tree_at_preparation": TREE, "payloads": 6, "payload_bytes": 2781421,
        "new_files_appends": 6, "existing_replacements": 0, "native_inputs": 7665,
        "native_input_identity_sha256": NATIVE_IDENTITY,
        "source_pin_substitutions": 3, "source_pin_inverse_equal": True,
        "complete_map_preimages_retained": True, "complete_index_preimage_retained": True,
        "opaque_original_bodies_rewritten": False, "raw_zip_acquisitions": 0,
        "historical_outcomes_relabelled": False, "canonical_writes": 0,
        "canonical_object_imports": 0, "staging_calls": 0, "transaction_calls": 0,
        "native_runs": 0, "tests_run": 0, "remote_refs_changed": 0,
        "actual_independent_component_review": None, "canonical_application": None}
    for key, value in expected.items():
        need(type(receipt.get(key)) is type(value) and receipt.get(key) == value,
             "Actual prepared component receipt differs: " + key)
    need(receipt["source_guards"] == materialization_guards
         and receipt["actual_source_materialization_receipt"] == actual_request["source_materialization_receipt"]
         and receipt["source_preparer"] == PREPARER_PIN,
         "Actual component source or materialization provenance differs")
    watch(HERE / "component/control_v2/apply.py", receipt["applier"])
    watch(HERE / "component/packet/input-identities.json", receipt["input_identities"])
    need(regular(HERE / "component/review/index.before") == BEFORE["index"]
         and regular(HERE / "component/review/map.before") == BEFORE["map"],
         "Actual component did not retain the complete source index/map preimages")
    guard()
    return watched_descriptor(path), receipt


def prepare(args):
    global OWNED, OWNED_ROOT_INODE, OWNED_OUTPUT_INODE, BEFORE, SOURCE_ROWS, CONTROLLER_ROOT, CONTROLLER_COMMIT
    need(sys.platform == "linux" and sys.flags.isolated == 1
         and sys.flags.optimize == 0 and sys.dont_write_bytecode
         and os.environ.get("PYTHONOPTIMIZE") == "0",
         "Explicit nonoptimized Python -B invocation is required")
    CONTROLLER_ROOT = args.controller_root
    CONTROLLER_COMMIT = args.controller_commit
    need(CONTROLLER_ROOT.is_absolute() and CONTROLLER_ROOT.resolve(strict=True) == CONTROLLER_ROOT
         and (CONTROLLER_ROOT / ".git").is_dir() and not (CONTROLLER_ROOT / ".git").is_symlink()
         and not ROOT.is_relative_to(CONTROLLER_ROOT) and not CONTROLLER_ROOT.is_relative_to(ROOT),
         "A separate exact controller checkout is required")
    need(HEX40.fullmatch(CONTROLLER_COMMIT), "Actual controller commit is required")
    need(ROOT.is_dir() and ROOT.resolve(strict=True) == ROOT
         and TARGET.is_dir() and TARGET.resolve(strict=True) == TARGET,
         "A genuinely restored source workspace is required")
    absent(HERE)
    controller_guard()
    self_path = Path(__file__).absolute()
    need(self_path.resolve(strict=True) == self_path and self_path.is_relative_to(CONTROLLER_ROOT),
         "Caller must originate in the exact separate controller checkout")
    self_raw = watch(self_path)
    need(git_at(CONTROLLER_ROOT, "show", CONTROLLER_COMMIT + ":" +
                self_path.relative_to(CONTROLLER_ROOT).as_posix()) == self_raw,
         "Caller differs from its controller commit")
    need(args.fragment.is_absolute() and args.fragment.is_relative_to(CONTROLLER_ROOT),
         "Fragment must originate in the controller checkout")
    fragment_raw = watch(args.fragment, FRAGMENT_PIN)
    need(git_at(CONTROLLER_ROOT, "show", CONTROLLER_COMMIT + ":" +
                args.fragment.relative_to(CONTROLLER_ROOT).as_posix()) == fragment_raw,
         "Fragment differs from its controller commit")
    fragment = parse(fragment_raw)
    need(fragment["schema"] == "p196.operational-custody-six.bootstrap-fragment.v1"
         and fragment["status"] == "PREPARED_NOT_ACTIVATED"
         and fragment["execution_owner"] == "agent:99"
         and fragment["controller_binding"] is None,
         "Fixed operational source fragment differs")
    need(args.request.is_absolute() and not args.request.is_relative_to(ROOT)
         and not args.request.is_relative_to(CONTROLLER_ROOT),
         "Bound caller request must be outside source and controller trees")
    request_raw = watch(args.request)
    need(len(request_raw) <= 262144 and HEX64.fullmatch(args.request_sha256)
         and sha(request_raw) == args.request_sha256, "Actual caller request digest differs")
    request = parse(request_raw)
    need(set(request) == {"schema", "restoration_receipt", "source_materialization_receipt"}
         and request["schema"] == "p196.operational-custody-six.restored-caller-request.v1",
         "Caller request fields differ")
    restoration_path, restoration_raw = runtime_input(request["restoration_receipt"], "restoration receipt")
    need(not restoration_path.is_relative_to(ROOT)
         and not restoration_path.is_relative_to(CONTROLLER_ROOT),
         "Distinct restoration evidence must remain outside both source trees")
    materialization_path, materialization_raw = runtime_input(
        request["source_materialization_receipt"], "original actual materialization receipt")
    need(materialization_path == MATERIALIZATION, "Original materialization receipt location differs")
    restoration = parse(restoration_raw)
    restore_expected = {
        "schema": "p196.new-source-preparation-workspace-restoration.v1",
        "status": "NEW_SOURCE_PREPARATION_WORKSPACE_RESTORED_NOT_ACCEPTED",
        "executed": True, "root": str(ROOT), "head": HEAD,
        "head_tree": "442a418d6d6c27117a04800db6d00dfcf32f2279",
        "source_tree": TREE, "map_git_blob": MAP_PIN["git_blob"],
        "tracked_entries": 19091, "native_inputs": 7665,
        "new_workspace_created": True, "component_applications": 0, "artifact_downloads": 0,
        "git_fetches": 0, "index_regenerations": 0, "native_verification": "not-run",
        "final_acceptance": False, "remote_ref_writes": 0, "main_updated": False,
        "old_dd7_index_identity_claimed": False, "historical_receipts_recreated": False,
        "complete_members_types_modes_bytes_verified": True,
        "all_readonly_validation_metadata_unchanged": True,
        "new_materializer_index_restored_byte_identically": True,
        "original_receipts_preserved_byte_identically": True,
        "prepared_component_outcomes_retained_without_reexecution": True,
        "partial_or_failed_producer_phases_not_relabelled": True,
        "source_only": True, "independent_component_review": None,
        "component_application": None, "native_acceptance": None, "main_publication": None}
    for key, value in restore_expected.items():
        need(type(restoration.get(key)) is type(value) and restoration.get(key) == value,
             "Actual workspace restoration result differs: " + key)
    need(restoration["restorer_source"] == RESTORER_PIN
         and restoration["retained_materializer_receipt"] == request["source_materialization_receipt"],
         "Original materializer custody or exact restorer source differs")
    materialization = parse(materialization_raw)
    expected = {"schema": "p196.genuine-source-artifact-materialization-receipt.v1",
                "executed": True, "status": "passed", "source_tree": TREE,
                "source_spec_git_blob": SPEC, "map_git_blob": MAP_PIN["git_blob"],
                "tracked_entries": 19091, "native_inputs": 7665,
                "old_raw_index_restored": False, "actual_native_runs": 0}
    for key, value in expected.items():
        need(type(materialization.get(key)) is type(value) and materialization.get(key) == value,
             "Original materialization result differs: " + key)
    need(restoration["source_guards"] == materialization["final_source_guards"],
         "Restoration guards differ from the preserved genuine materializer guards")
    native_record = materialization["extracted_input_pins"]["native_inventory"]
    native_path, native_raw = runtime_input(native_record, "native inventory")
    need(native_path.is_relative_to(ROOT), "Native inventory is outside the restored workspace")
    bind(native_raw, NATIVE_PIN)
    native = parse(native_raw)
    need(len(native["repository_inputs"]) == 7665
         and native["native_input_identity_sha256"] == NATIVE_IDENTITY,
         "Unchanged native inventory differs")
    watch(RUNNER, RUNNER_PIN)
    need(stat.S_IMODE(RUNNER.lstat().st_mode) == 0o644, "Unchanged phase runner mode differs")


    files = fragment["files"]
    need(isinstance(files, list) and len(files) == 14, "Exactly fourteen fixed source records are required")
    destinations = set()
    prepared, outer_cache, total = [], {}, 0
    for item in files:
        need(set(item) == {"destination", "mode", "source", "identity"}, "Source record fields differ")
        destination = ROOT.joinpath(*relative(item["destination"]).parts)
        need(destination.is_relative_to(HERE) and destination != HERE
             and not destination.is_relative_to(OUTPUT) and destination not in destinations,
             "Source destination overlaps protected or duplicate path")
        destinations.add(destination)
        need(type(item["mode"]) is int and item["mode"] == 0o644, "Unexpected fixed control-file mode")
        spec = item["source"]
        need(set(spec) == {"path", "identity", "pointer"}, "Source locator fields differ")
        source_path = CONTROLLER_ROOT.joinpath(*relative(spec["path"]).parts)
        if source_path not in outer_cache:
            need(source_path.stat().st_size <= MAX_BLOB, "Source container exceeds bound")
            body = watch(source_path, spec["identity"])
            need(git_at(CONTROLLER_ROOT, "show", CONTROLLER_COMMIT + ":" + spec["path"]) == body,
                 "Source differs from controller commit")
            outer_cache[source_path] = body
            need(sum(len(x) for x in outer_cache.values()) <= MAX_CONTROLS, "Source containers exceed aggregate bound")
        body = outer_cache[source_path]
        bind(body, spec["identity"])
        selected = body if spec["pointer"] is None else select(parse(body), spec["pointer"])
        actual = bind(selected, item["identity"])
        total += len(selected)
        need(total <= MAX_CONTROLS, "Selected control bytes exceed aggregate bound")
        absent(destination)
        prepared.append((destination, selected, item["mode"], actual))
    need(len(outer_cache) == 7, "Fixed source container and six alias census differs")
    selected_bodies = {path: raw for path, raw, _mode, _pin in prepared}
    bind(selected_bodies[HERE / "prepare_component.py"], PREPARER_PIN)
    template_raw = selected_bodies[HERE / "runtime-request-template.json"]
    bind(template_raw, TEMPLATE_PIN)
    template = parse(template_raw)
    need(template == {
        "schema": "p196.operational-custody-six.preparation-request.v1",
        "source_materialization_receipt": {"path": str(MATERIALIZATION),
                                          "git_blob": None, "bytes": None, "sha256": None},
        "native_inventory": {"path": None, **NATIVE_PIN}},
        "Original runtime template or its unbound fields differ")
    bound_request = parse(template_raw)
    bound_request["source_materialization_receipt"] = watched_descriptor(MATERIALIZATION)
    bound_request["native_inventory"] = dict(native_record)
    need(bound_request["source_materialization_receipt"] == request["source_materialization_receipt"]
         and bound_request["native_inventory"] == watched_descriptor(native_path),
         "Actual runtime descriptor correspondence differs")
    inverse_request = parse(encode(bound_request))
    inverse_request["source_materialization_receipt"] = template["source_materialization_receipt"]
    inverse_request["native_inventory"] = template["native_inventory"]
    need(inverse_request == template, "Runtime binding changed an unrelated template field")

    BEFORE = canonical_snapshot()
    materialization_guards = materialization["final_source_guards"]
    need(source_guards(BEFORE) == materialization_guards
         and restoration["retained_refs_identity"] == identity(BEFORE["refs"]),
         "Source/index/map/refs changed since genuine materialization and restoration")
    SOURCE_ROWS = disk_source_rows()
    need(canonical_snapshot() == BEFORE, "Canonical source changed during initial full-source guard")
    guard()
    HERE.mkdir(mode=0o700)
    OWNED = True
    OWNED_ROOT_INODE = (HERE.lstat().st_dev, HERE.lstat().st_ino)
    OUTPUT.mkdir(mode=0o700)
    OWNED_OUTPUT_INODE = (OUTPUT.lstat().st_dev, OUTPUT.lstat().st_ino)
    put(OUTPUT / "started.json", encode({
        "schema": "p196.operational-custody-six.restored-caller-start.v1",
        "status": "STARTED_NOT_ACCEPTED", "executed": True,
        "caller": identity(self_raw), "controller_commit": CONTROLLER_COMMIT,
        "fragment": identity(fragment_raw), "source_guards": source_guards(BEFORE),
        "restoration_receipt": request["restoration_receipt"],
        "source_materialization_receipt": request["source_materialization_receipt"],
        "canonical_application": None, "actual_component_review": None}))
    put(OUTPUT / "bound-caller-request.json", request_raw)
    put(OUTPUT / "source-worktree.before.json", encode(SOURCE_ROWS))
    put(OUTPUT / "before/HEAD", BEFORE["head_raw"])
    put(OUTPUT / "before/index", BEFORE["index"])
    put(OUTPUT / "before/stage-stream", BEFORE["stage_stream"])
    put(OUTPUT / "before/refs", BEFORE["refs"])
    put(OUTPUT / "restoration-receipt.original.json", restoration_raw)
    put(OUTPUT / "materialization-receipt.original.json", materialization_raw)
    for number, (path, body, mode, observed) in enumerate(prepared):
        guard()
        put(path, body, mode)
        watch(path, observed)
        entry = {"path": str(path), "mode": mode, **observed}
        INSTALLED.append(entry)
        put(OUTPUT / "installation" / (str(number).zfill(2) + ".json"), encode(entry))
    bound_path = OUTPUT / "preparation-request.json"
    bound_raw = encode(bound_request)
    put(bound_path, bound_raw)
    watch(bound_path)
    put(OUTPUT / "runtime-bindings.json", encode({
        "original_template": TEMPLATE_PIN, "actual_request": identity(bound_raw),
        "binding_scope": ["source_materialization_receipt identity", "native_inventory absolute path"],
        "original_template_preserved": True, "decoded_inverse_equal": True,
        "restoration_receipt": request["restoration_receipt"],
        "actual_materialization_receipt": bound_request["source_materialization_receipt"],
        "actual_native_inventory": bound_request["native_inventory"]}))
    phase = run_preparer(bound_path, bound_raw)
    actual_preparation, preparation = bound_preparation_receipt(bound_request, materialization_guards)
    guard(full=True)
    receipt = {
        "schema": "p196.operational-custody-six.restored-caller.v1",
        "status": "PREPARED_UNAPPLIED_PENDING_ACTUAL_COMPONENT_REVIEW", "executed": True,
        "caller": identity(self_raw), "controller_commit": CONTROLLER_COMMIT,
        "controller_root": str(CONTROLLER_ROOT), "fragment": identity(fragment_raw),
        "installed_records": INSTALLED, "installed_count": len(INSTALLED),
        "selected_source_bytes": total, "source_container_count": len(outer_cache),
        "source_tree": TREE, "tracked_entries": 19091, "native_inputs": 7665,
        "source_guards_before": source_guards(BEFORE), "source_guards_after": source_guards(BEFORE),
        "complete_source_files_before": {"path": str(OUTPUT / "source-worktree.before.json"),
                                         **file_identity(OUTPUT / "source-worktree.before.json")},
        "complete_source_file_rows_equal_after": True,
        "raw_index_and_refs_unchanged": True, "installed_bytes_and_modes_unchanged": True,
        "restoration_receipt": request["restoration_receipt"],
        "preserved_original_materialization_receipt": bound_request["source_materialization_receipt"],
        "native_inventory": bound_request["native_inventory"], "phase": phase,
        "actual_preparation_receipt": actual_preparation,
        "actual_prepared_applier": preparation["applier"],
        "actual_prepared_input_manifest": preparation["input_identities"],
        "full_map_preimage": str(HERE / "component/review/map.before"),
        "full_index_preimage": str(HERE / "component/review/index.before"),
        "canonical_writes": 0, "canonical_object_imports": 0, "staging_calls": 0,
        "transaction_calls": 0, "native_runs": 0, "tests_run": 0,
        "artifact_acquisitions": 0, "remote_ref_writes": 0,
        "actual_independent_component_review": None, "canonical_application": None,
        "P196": "UNRESOLVED"}
    put(OUTPUT / "receipt.json", encode(receipt))
    print(json.dumps({"status": receipt["status"], "receipt": str(OUTPUT / "receipt.json"),
                      "actual_preparation_receipt": actual_preparation,
                      "canonical_writes": 0, "native_runs": 0}, sort_keys=True))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controller-root", type=Path, required=True)
    parser.add_argument("--controller-commit", required=True)
    parser.add_argument("--fragment", type=Path, required=True)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    try:
        return prepare(args)
    except BaseException as error:
        failure = {"schema": "p196.operational-custody-six.restored-caller-failure.v1",
                   "status": "FAILED_WITHOUT_CANONICAL_APPLICATION", "executed": True,
                   "error": {"type": type(error).__name__, "message": str(error)[:2048]},
                   "traceback": traceback.format_exc(), "owned_preparation_namespace": OWNED,
                   "installed_records": INSTALLED, "canonical_guard_after_failure": None,
                   "canonical_writes": 0, "transaction_calls": 0, "native_runs": 0,
                   "actual_independent_component_review": None, "canonical_application": None}
        if BEFORE is not None:
            try:
                guard(full=True)
                failure["canonical_guard_after_failure"] = {"status": "unchanged"}
            except BaseException as guard_error:
                failure["canonical_guard_after_failure"] = {
                    "status": "not-established", "type": type(guard_error).__name__,
                    "message": str(guard_error)[:2048]}
        if OWNED:
            try:
                put(OUTPUT / "failure.json", encode(failure))
            except BaseException as evidence_error:
                failure["failure_receipt_error"] = {
                    "type": type(evidence_error).__name__, "message": str(evidence_error)[:2048]}
        print(json.dumps(failure, ensure_ascii=False, sort_keys=True), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
