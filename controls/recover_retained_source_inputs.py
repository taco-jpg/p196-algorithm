#!/usr/bin/env python3
"""Recover exact retained source-workspace inputs; never invoke restoration."""
from __future__ import annotations
import argparse
import ctypes
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import sys
import time
import traceback
import types

REPOSITORY = "taco-jpg/p196-algorithm"
ROOT = Path("/workspace/library-files/.p196-review104")
EXTERNAL = Path("/workspace/library-files/.p196-continuation104")
WORK = EXTERNAL / "continuation_preparation_01"
OUTPUT = EXTERNAL / "retained_source_recovery"
WRAPPER = EXTERNAL / "retained_source_wrapper_intake"
WRAPPER_FOLDER = WRAPPER / "retained-source-workspace-wrapper"
ALIASES = WORK / "retained_source_originals"
PACKET_PATH = WORK / "inputs/retained-source-diagnostic-custody.json"
SELF_PATH = WORK / "controls/recover_retained_source_inputs.py"
HELPER_PATH = WORK / "controls/intake_retained_source_wrapper.py"
PACKET_PIN = {"bytes": 973389, "sha256": "1b3629dff7eaf9b6545f5c129b28bb0178350eb680f540a88d75ae7f8a64584f",
              "git_blob": "bb3ea00dbc362cd169e41878e0a301d812b48a98"}
HELPER_PIN = {"bytes": 24360, "sha256": "bfc0039d40c495a2f7db308923f7b043fd0252a20dc2b839df4a8bcb0a6b8bf8",
              "git_blob": "c074af114d2284857cbb3c52e55a509bba34de4d"}
INNER_PIN = {"bytes": 1335380336, "sha256": "a2b96353f9d362281e6a33d87e93872ba47f427416b52501b4c43ca392e9b6cf",
             "git_blob": "1f610b443c3d486fa0b17248550225dbd3e2b1e3"}
MANIFEST_PIN = {"bytes": 10609, "sha256": "038247b124d31377782020fefc9061c2fc6e60a2e4208986cc66196a3fba0aaa",
                "git_blob": "60f803e191871f39cddc665a6b599ae99badaf53"}
RESTORER_REQUEST_PIN = {"bytes": 4860, "sha256": "0f1986912b4db4dc733c777d09889b9b31ab4b3187dbd90ce7c675651aaa883d",
                       "git_blob": "0900e8edcc007f8104595313eb8e045c22ffe3f1"}
COPY_PATHS = [
  "intake/request.json",
  "intake/receipt.json",
  "intake/source-workspace/provider-run.json",
  "intake/source-workspace/provider-job.json",
  "intake/source-workspace/provider-jobs.json",
  "intake/source-workspace/provider-artifact.json",
  "intake/source-workspace/extracted-members.json",
  "workspace_restoration_bindings/root-request.json",
  "workspace_restoration_bindings/binding-receipt.json",
  "workspace_restoration_bindings/restorer-request.json",
  "workspace_restoration_bindings/derived-provider-custody.json",
  "workspace_restoration_bindings/original-export-receipt.json",
  "caller_requests/restoration/request.json"
]
MAX_SECONDS = 900
CLEANUP_SECONDS = 15
MAX_METADATA = 8 * 1024 * 1024
BRANCH = "refs/heads/maintenance/subject-migration-final-continuation-20261225"
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
PREFIX = "external-evidence/files/"
START = time.monotonic()
CLEANUP_UNTIL = None

class RecoveryError(RuntimeError):
    pass

def need(condition, message):
    if not condition:
        raise RecoveryError(message)

def same(value, expected, message):
    need(type(value) is type(expected) and value == expected, message)

def remaining():
    value = (CLEANUP_UNTIL - time.monotonic()) if CLEANUP_UNTIL is not None else MAX_SECONDS - (time.monotonic() - START)
    need(value > 0, "Recovery deadline reached")
    return value

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def pin(row):
    need(type(row) is dict, "Identity object required")
    value = {key: row[key] for key in ("bytes", "sha256", "git_blob")}
    need(type(value["bytes"]) is int and value["bytes"] >= 0
         and HEX64.fullmatch(value["sha256"] or "")
         and HEX40.fullmatch(value["git_blob"] or ""), "Invalid identity")
    return value

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique,
                      parse_constant=lambda _: (_ for _ in ()).throw(RecoveryError("Nonfinite JSON")))

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def safe_relative(value):
    need(type(value) is str and value and "\x00" not in value and "\\" not in value,
         "Invalid relative path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and p.parts and p.as_posix() == value
         and all(part not in ("", ".", "..") for part in p.parts), "Noncanonical relative path")
    return p

def real_ancestry(path):
    need(path.is_absolute(), "Absolute path required")
    for parent in reversed((path, *path.parents)):
        need(not parent.is_symlink(), "Symlink in fixed ancestry")
        if parent.exists():
            need(parent.resolve(strict=True) == parent, "Redirected fixed ancestry")

def absent(path):
    real_ancestry(path)
    need(not path.exists() and not path.is_symlink(), "Expected absent path: " + str(path))

def stamp(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_size, st.st_mtime_ns, st.st_ctime_ns)

def directory_state(path):
    real_ancestry(path)
    st = path.lstat()
    need(stat.S_ISDIR(st.st_mode), "Expected real directory")
    return (st.st_dev, st.st_ino, stat.S_IMODE(st.st_mode))

def file_read(path, expected=None, mode=None, collect=True, maximum=MAX_METADATA):
    remaining()
    real_ancestry(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    chunks = []
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_size <= maximum, "Input type/size bound differs")
        if mode is not None:
            same(stat.S_IMODE(before.st_mode), mode, "Input filesystem mode differs")
        h = hashlib.sha256()
        g = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
        count = 0
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                remaining()
                chunk = stream.read(1024 * 1024)
                if not chunk:
                    break
                count += len(chunk); h.update(chunk); g.update(chunk)
                need(count <= before.st_size, "Input grew during read")
                if collect:
                    chunks.append(chunk)
        need(count == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), "Input changed during read")
        observed = {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
        if expected is not None:
            same(observed, pin(expected), "Complete input identity differs")
        return observed, b"".join(chunks) if collect else None, stamp(before)
    finally:
        os.close(fd)

def descriptor(path, expected=None, mode=None, collect=False, maximum=MAX_METADATA):
    info, raw, state = file_read(path, expected, mode, collect, maximum)
    return {"path": str(path), **info, "filesystem_mode": stat.S_IMODE(state[2])}, raw, state

def request_descriptor(value, path, expected=None, mode=0o644):
    need(type(value) is dict and set(value) == {"path", "bytes", "sha256", "git_blob", "filesystem_mode"},
         "Exact input descriptor required")
    same(value["path"], str(path), "Fixed descriptor path differs")
    same(value["filesystem_mode"], mode, "Descriptor mode differs")
    actual_pin = pin(value)
    if expected is not None:
        same(actual_pin, expected, "Fixed descriptor identity differs")
    return actual_pin

def load_helper(raw):
    name = "_p196_retained_source_c074"
    need(name not in sys.modules, "Helper module already exists")
    module = types.ModuleType(name)
    module.__file__ = str(HELPER_PATH)
    module.__package__ = ""
    module.__spec__ = importlib.util.spec_from_loader(name, loader=None, origin=str(HELPER_PATH))
    sys.modules[name] = module
    exec(compile(raw, str(HELPER_PATH), "exec", dont_inherit=True), module.__dict__)
    return module

def no_replace_function():
    libc = ctypes.CDLL(None, use_errno=True)
    need(hasattr(libc, "renameat2"), "Linux renameat2 no-replace is required")
    method = libc.renameat2
    method.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
    method.restype = ctypes.c_int
    def move(source, destination):
        result = method(-100, os.fsencode(source), -100, os.fsencode(destination), 1)
        if result != 0:
            code = ctypes.get_errno()
            raise RecoveryError("No-replace promotion failed with errno " + str(code))
    return move

class Recovery:
    def __init__(self, q, request_raw, request_path, self_raw, helper_raw, packet_raw, execution, move):
        self.q, self.execution, self.move = q, execution, move
        self.inputs = []
        self.dirs = {}
        self.output_owned = False
        self.receipt_serial = 0
        self.aliases = {}
        self.legacy_copies = []
        self.observed_members = []
        self.M = None
        self.external_state = directory_state(EXTERNAL)
        self.receipt = {
            "schema": "p196.retained-source-recovery.v1", "status": "STARTED",
            "executed": True, "started_at": dt.datetime.now(dt.timezone.utc).isoformat(),
            "maximum_seconds": MAX_SECONDS, "failure_receipt_seconds": CLEANUP_SECONDS,
            "current_execution": execution, "request": {"path": str(request_path), **identity(request_raw), "filesystem_mode": 0o600},
            "source": {"path": str(SELF_PATH), **identity(self_raw), "filesystem_mode": 0o644},
            "current_wrapper": None, "original_diagnostic": None,
            "original_metadata": [], "preserved_original_aliases": [],
            "inner_zip": None, "inner_extraction": None, "legacy_inputs": None,
            "events": [], "promotions": [], "canonical_root_absent": True,
            "network_calls": 0, "original_source_downloads": 0, "original_binder_invocations": 0,
            "restorer_invocations": 0, "native_runs": 0, "canonical_writes": 0,
            "remote_ref_writes": 0, "original_receipts_rewritten": False,
            "old_execution_relabelled": False, "automatic_cleanup": False,
            "scope": "Current recovery of exact historical inputs only; source workspace is not restored."}

    def start(self, request_raw, self_raw, helper_raw, packet_raw):
        self.guard_root()
        OUTPUT.mkdir(mode=0o700)
        self.output_owned = True
        self.dirs[str(OUTPUT)] = directory_state(OUTPUT)
        self.write(OUTPUT / "request.json", request_raw)
        self.write(OUTPUT / "executed-source.py", self_raw)
        self.write(OUTPUT / "verified-extraction-source.py", helper_raw)
        self.write(OUTPUT / "original-diagnostic-custody.json", packet_raw)
        self.save_receipt()
        self.M = load_helper(helper_raw)
        same(self.M.ROOT, ROOT, "Accepted helper canonical root differs")
        same(self.M.OUTPUT, WRAPPER, "Accepted helper wrapper namespace differs")

    def guard_root(self):
        remaining()
        same(directory_state(EXTERNAL), self.external_state, "External parent ownership changed")
        absent(ROOT)

    def own(self, folder):
        same(directory_state(EXTERNAL), self.external_state, "External parent ownership changed")
        need(str(folder) in self.dirs, "Directory is not owned by this recovery")
        same(directory_state(folder), self.dirs[str(folder)], "Owned directory changed")

    def mkdir(self, path):
        need(path.is_relative_to(OUTPUT), "New staging directory outside owned output")
        if path == OUTPUT:
            self.own(path); return
        self.mkdir(path.parent)
        if str(path) not in self.dirs:
            absent(path); path.mkdir(mode=0o700)
            self.dirs[str(path)] = directory_state(path)
        self.own(path)

    def write(self, path, raw):
        self.mkdir(path.parent)
        self.own(path.parent)
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "wb") as stream:
            os.fchmod(stream.fileno(), 0o600)
            stream.write(raw); stream.flush(); os.fsync(stream.fileno())
        observed, check, _ = descriptor(path, identity(raw), 0o600, True, max(MAX_METADATA, len(raw)))
        same(check, raw, "Owned output readback differs")
        return observed

    def save_receipt(self):
        self.own(OUTPUT)
        self.receipt_serial += 1
        self.receipt["elapsed_seconds"] = time.monotonic() - START
        temporary = OUTPUT / ("receipt.pending.%08d" % self.receipt_serial)
        self.write(temporary, encoded(self.receipt))
        os.replace(temporary, OUTPUT / "receipt.json")

    def event(self, name, **details):
        self.receipt["events"].append({"stage": name, "elapsed_seconds": time.monotonic() - START, **details})
        self.save_receipt()

    def input(self, path, expected, mode=0o644, collect=True, maximum=MAX_METADATA):
        info, raw, state = descriptor(path, expected, mode, collect, maximum)
        self.inputs.append({"path": path, "identity": pin(info), "state": state, "mode": mode})
        return info, raw

    def inputs_unchanged(self):
        for row in self.inputs:
            real_ancestry(row["path"])
            same(stamp(row["path"].lstat()), row["state"], "Input stat/ownership changed")
        self.guard_root()


    def originals(self, packet_raw):
        p = parse(packet_raw)
        same(p["schema"], "p196.original-restoration-failure.actual-diagnostic-intake.v1", "Original diagnostic schema differs")
        same(p["status"], "PASS_ACTUAL_SELECTED_DIAGNOSTIC_INTAKE", "Original diagnostic intake did not pass")
        same(p["whole_job_success_bound_from_original_provider"], True, "Original inspection provider success missing")
        for key in ("original_failed_restoration_accepted", "restoration_reexecution", "original_source178420_reacquired"):
            same(p[key], False, "Original diagnosis status was relabelled")
        run, jobs = p["actual_provider"]["run"], p["actual_provider"]["jobs"]["jobs"]
        same(run["id"], 51778609695, "Original diagnostic run differs")
        same(run["run_attempt"], 1, "Original diagnostic attempt differs")
        same(run["head_sha"], "168592cf4ae2ab5c6336d3c0cc8080b59f16fbe8", "Original diagnostic controller differs")
        same(run["conclusion"], "success", "Original diagnostic run did not succeed")
        need(type(jobs) is list and len(jobs) == 1, "Original diagnostic job count differs")
        same(jobs[0]["id"], 160072515049, "Original diagnostic job differs")
        same(jobs[0]["conclusion"], "success", "Original diagnostic job did not succeed")
        records = p["complete_records"]
        need(type(records) is list and len(records) == p["record_count"] == 27, "Original complete-record count differs")
        originals = {}
        for row in records:
            relative = safe_relative(row["path"])
            need(row["path"] not in originals and row["encoding"] == "utf-8"
                 and type(row["complete_utf8"]) is str, "Original record is duplicate or incomplete")
            raw = row["complete_utf8"].encode("utf-8")
            same(identity(raw), pin(row["identity"]), "Sealed original record identity differs")
            observed, alias_raw = self.input(ALIASES.joinpath(*relative.parts), row["identity"], 0o644)
            same(alias_raw, raw, "Original bootstrap alias bytes differ")
            self.aliases[row["path"]] = {"descriptor": observed, "raw": raw, "record": row}
            self.receipt["preserved_original_aliases"].append({
                "record_path": row["path"], "role": row["role"], "alias": observed,
                "original_identity": pin(row["identity"]), "alias_modified": False})
            originals[row["path"]] = raw
        for path in COPY_PATHS:
            need(PREFIX + path in originals, "Required exact original metadata is absent")
        old_manifest_raw = originals[PREFIX + "intake/source-workspace/extracted-members.json"]
        same(identity(old_manifest_raw), MANIFEST_PIN, "Exact original33 manifest differs")
        old_manifest = parse(old_manifest_raw)
        same(old_manifest["schema"], "p196.original-artifact-extracted-members.v1", "Original extraction schema differs")
        same(old_manifest["artifact_id"], 17842043351, "Original source artifact differs")
        same(old_manifest["file_count"], 33, "Original source member count differs")
        need(type(old_manifest["files"]) is list and len(old_manifest["files"]) == 33, "Original source rows differ")
        same(old_manifest["total_bytes"], 1335374222, "Original source total differs")
        same(old_manifest["original_zip"], {key: INNER_PIN[key] for key in ("bytes", "sha256")}, "Original source ZIP differs")
        same(old_manifest["archived_code_executed"], False, "Original archive execution claim differs")
        old_request_raw = originals[PREFIX + "workspace_restoration_bindings/restorer-request.json"]
        same(identity(old_request_raw), RESTORER_REQUEST_PIN, "Original restorer request changed")
        old_request = parse(old_request_raw)
        same(old_request["schema"], "p196.new-source-preparation-workspace-restoration.request.v1", "Original request schema differs")
        old_intake = parse(originals[PREFIX + "intake/receipt.json"])
        same(old_intake["status"], "passed", "Historical original intake did not pass")
        same(old_intake["controller"]["commit"], "50ed2a97958df442e1ec1ac7b58d901c44ee8513", "Historical intake actor differs")
        same(old_intake["artifacts"][0]["original_zip"], INNER_PIN, "Original inner ZIP identity differs")
        old_binding = parse(originals[PREFIX + "workspace_restoration_bindings/binding-receipt.json"])
        same(old_binding["status"], "BOUND_RESTORER_REQUEST_NOT_EXECUTED", "Original passed binder receipt differs")
        same(pin(old_binding["restorer_request"]), RESTORER_REQUEST_PIN, "Original bound request identity differs")
        failure = parse(originals[PREFIX + "restoration/restoration-receipt.json"])
        same(failure["status"], "FAILED_RESTORATION_PRESERVED_FOR_OWNER_REVIEW", "Original failure status differs")
        same(failure["error"]["type"], "PermissionError", "Original diagnosed error differs")
        same(failure["error"]["message"],
             "PermissionError: [Errno 13] Permission denied: '/workspace/library-files/.p196-review104'",
             "Original diagnosed permission error differs")
        retention = parse(originals["external-evidence/manifest.json"])
        source_modes = {PREFIX + row["source"]["relative_path"]: row["source"]["filesystem_mode"]
                        for row in retention["files"]}
        for relative in COPY_PATHS:
            same(source_modes[PREFIX + relative], 0o600, "Historical metadata mode differs")
        for expected in old_request["helper_sources"].values():
            path = Path(expected["path"])
            need(path.parent == WORK / "controls", "Original helper source escaped fixed controls")
            self.input(path, expected, 0o644)
        same(old_request["restorer_source"]["path"], str(WORK / "controls/restore_workspace.py"), "Original restorer source path differs")
        self.input(Path(old_request["restorer_source"]["path"]), old_request["restorer_source"], 0o644)
        for name, expected in (
            ("bind_workspace_restoration.py", {"bytes": 28239,
             "git_blob": "79673b87cb5a37eabdbbf5454d58cde89f7978cd",
             "sha256": "a14490996bf655602f9c81a987377cb1c0d056bc3773bee7504ff2be93961781"}),
            ("artifact_intake.py", {"bytes": 20551,
             "git_blob": "68022c69bb8725706e5d39816c90d58f84097dc7",
             "sha256": "60a1df0a2f542c91ad166cd888e2ff519cb384aadcc2266bc04ec478be230406"}),
        ):
            self.input(WORK / "controls" / name, expected, 0o644)
        self.receipt["original_diagnostic"] = {
            "packet": {"path": str(PACKET_PATH), **PACKET_PIN, "filesystem_mode": 0o644},
            "inspection_run_id": 51778609695, "inspection_attempt": 1,
            "inspection_job_id": 160072515049,
            "inspection_controller": "168592cf4ae2ab5c6336d3c0cc8080b59f16fbe8",
            "failed_restoration_run_id": 51775395714,
            "failed_restoration_controller": "50ed2a97958df442e1ec1ac7b58d901c44ee8513",
            "original_restorer_request_identity": RESTORER_REQUEST_PIN,
            "original_restorer_request_alias": self.aliases[PREFIX + "workspace_restoration_bindings/restorer-request.json"]["descriptor"],
            "original_restorer_request": None,
            "original_failure": failure["error"], "original_failure_preserved": True,
            "original_source_run_id": 51768800602, "original_source_job_id": 160040977438,
            "original_source_controller": "960bf3fbbc1b4ffe29eeb256422981fbd782e0ad"}
        self.old_manifest, self.old_request, self.originals_raw, self.source_modes = old_manifest, old_request, originals, source_modes
        self.event("COMPLETE27_ORIGINAL_ALIASES_VERIFIED", original_metadata_copies=len(COPY_PATHS), original_source_members=33)



    def member_files(self, root, manifest, limit):
        same(manifest["schema"], "p196.original-artifact-extracted-members.v1", "Member manifest schema differs")
        same(manifest["archived_code_executed"], False, "Archive execution field differs")
        rows = manifest["files"]
        need(type(rows) is list and 0 < len(rows) == manifest["file_count"] <= limit,
             "Member file count differs")
        expected, total = {}, 0
        for row in rows:
            relative = safe_relative(row["path"])
            need(row["path"] not in expected, "Duplicate member row")
            need(set(row) == {"path", "bytes", "sha256", "git_blob", "source_zip_mode", "materialized_mode"},
                 "Member row fields differ")
            same(row["materialized_mode"], "100600", "Member materialization mode differs")
            need(type(row["source_zip_mode"]) is int and 0 <= row["source_zip_mode"] <= 0xffff,
                 "Original ZIP mode differs")
            pin(row); total += row["bytes"]
            expected[row["path"]] = row
        same(total, manifest["total_bytes"], "Member byte total differs")
        same(directory_state(root)[2], 0o700, "Member root mode differs")
        actual = set()
        directory_count = 0
        for here, dirs, files in os.walk(root, topdown=True, followlinks=False):
            remaining()
            directory_count += 1
            need(directory_count <= 100001, "Member directory bound exceeded")
            here_path = Path(here)
            same(directory_state(here_path)[2], 0o700, "Member directory mode differs")
            for name in dirs:
                same(directory_state(here_path / name)[2], 0o700, "Member child directory differs")
            for name in files:
                relative = (here_path / name).relative_to(root).as_posix()
                need(relative in expected and relative not in actual, "Unexpected or duplicate extracted file")
                actual.add(relative)
                need(len(actual) <= limit, "Actual member file bound exceeded")
        same(actual, set(expected), "Extracted file universe differs")
        observed = []
        for row in rows:
            path = root.joinpath(*safe_relative(row["path"]).parts)
            info, _, state = descriptor(path, row, 0o600, False, max(MAX_METADATA, row["bytes"]))
            observed.append({"path": row["path"], "descriptor": info, "stat": state})
        return observed

    def current_wrapper(self):
        request_info, raw = self.input(WRAPPER / "request.json", self.q["wrapper_request"], 0o600)
        current = parse(raw)
        self.M.validate_request(current)
        same(current["controller"], self.q["controller"], "Current wrapper authority differs")
        receipt_info, receipt_raw = self.input(WRAPPER / "receipt.json", self.q["wrapper_receipt"], 0o600)
        receipt = parse(receipt_raw)
        same(receipt["schema"], "p196.retained-source-wrapper-intake.v1", "Current wrapper schema differs")
        same(receipt["status"], "RETAINED_WRAPPER_AUTHENTICATED_EXTRACTED_NOT_SOURCE_RESTORED",
             "Current wrapper intake did not finish")
        same(receipt["executed"], True, "Current wrapper lacks actual execution")
        same(receipt["request"], pin(request_info), "Current wrapper request receipt differs")
        same(receipt["controller"], self.q["controller"], "Current wrapper controller differs")
        same(receipt["execution"], {
            "run_id": self.execution["run_id"], "run_attempt": self.execution["run_attempt"],
            "job": self.execution["job"], "controller_commit": self.execution["controller_commit"]},
            "Wrapper and recovery are not the same current execution")
        for key, value in (
            ("retention_wrapper_download_invocations", 1),
            ("original_source_artifact_download_invocations", 0),
            ("inner_original_zip_selected", False), ("original_source_members_extracted", False),
            ("workspace_restorations", 0), ("canonical_writes", 0), ("native_runs", 0),
            ("remote_ref_writes", 0), ("original_receipts_recreated", False),
            ("main_publication", False), ("expected_parent_conclusion", "failure")):
            same(receipt[key], value, "Current wrapper scope differs: " + key)
        need(type(receipt["artifacts"]) is list and len(receipt["artifacts"]) == 1,
             "Wrapper receipt artifact count differs")
        item, artifact = current["artifacts"][0], receipt["artifacts"][0]
        same(artifact["request"], item, "Wrapper artifact request differs")
        same(artifact["label"], "retained-source-workspace-wrapper", "Wrapper label differs")
        same(artifact["status"], "AUTHENTICATED_BYTES_EXTRACTED_NOT_EXECUTED", "Wrapper artifact was not extracted")
        same(artifact["authenticated_acquisition"], True, "Authenticated wrapper acquisition missing")
        same(artifact["safe_extraction"], True, "Safe wrapper extraction missing")
        names = ("provider-run.json", "provider-job.json", "provider-jobs.json", "provider-artifact.json")
        same(set(artifact["provider_metadata"]), set(names), "Current provider inventory differs")
        provider_descriptors, provider_raw = {}, {}
        for name in names:
            info, body = self.input(WRAPPER_FOLDER / name, artifact["provider_metadata"][name], 0o600)
            provider_descriptors[name], provider_raw[name] = info, body
        routes = {
            "/repos/" + REPOSITORY + "/actions/runs/51775395714": provider_raw["provider-run.json"],
            "/repos/" + REPOSITORY + "/actions/jobs/160062232769": provider_raw["provider-job.json"],
            "/repos/" + REPOSITORY + "/actions/runs/51775395714/attempts/1/jobs": provider_raw["provider-jobs.json"],
            "/repos/" + REPOSITORY + "/actions/artifacts/17845045214": provider_raw["provider-artifact.json"]}
        calls = []
        def replay_api(route, *, redirect=False):
            need(redirect is False and route in routes and route not in calls, "Unexpected offline provider replay route")
            calls.append(route)
            return routes[route]
        replay = types.SimpleNamespace(api=replay_api, receipt={})
        replay_folder = OUTPUT / "provider-replay"
        self.mkdir(replay_folder); self.guard_root(); self.own(replay_folder)
        replay_result = self.M.Intake.bind_provider(replay, item, replay_folder)
        same(replay_result, artifact["provider_metadata"], "Offline provider byte bindings differ")
        same(set(calls), set(routes), "Offline provider replay is incomplete")
        same(replay.receipt["observed_parent_context"], receipt["observed_parent_context"],
             "Original failed50ed/upload observations differ")
        for name in names:
            descriptor(replay_folder / name, artifact["provider_metadata"][name], 0o600)
        self.event("CURRENT_WRAPPER_METADATA_VERIFIED",
                   current_run_id=self.execution["run_id"],
                   provider_check="Exact unchanged c074 predicates replayed on retained raw provider bodies; no network")
        archive_info, _ = self.input(WRAPPER_FOLDER / "original-artifact.zip",
                                     artifact["original_zip"], 0o600, False, self.M.MAX_ZIP)
        same({key: archive_info[key] for key in ("bytes", "sha256")}, item["zip"], "Current wrapper ZIP differs")
        manifest_info, manifest_raw = self.input(WRAPPER_FOLDER / "extracted-members.json",
                                                artifact["extraction"]["manifest"], 0o600)
        manifest = parse(manifest_raw)
        same(manifest["artifact_id"], 17845045214, "Wrapper extracted artifact differs")
        same(manifest["original_zip"], item["zip"], "Wrapper extracted ZIP binding differs")
        same(manifest["file_count"], artifact["extraction"]["file_count"], "Wrapper extraction count differs")
        same(manifest["total_bytes"], artifact["extraction"]["total_bytes"], "Wrapper extraction size differs")
        need(manifest["total_bytes"] <= item["max_uncompressed_bytes"], "Wrapper extraction exceeds bound")
        members = self.member_files(WRAPPER_FOLDER / "members", manifest, item["max_members"])
        candidates = [row for row in members if pin(row["descriptor"]) == INNER_PIN]
        need(len(candidates) == 1, "Exact original source ZIP is absent or ambiguous in the wrapper")
        inner = candidates[0]
        self.inputs.extend({"path": Path(row["descriptor"]["path"]), "identity": pin(row["descriptor"]),
                            "state": row["stat"], "mode": 0o600} for row in members)
        self.inner_path = Path(inner["descriptor"]["path"])
        self.receipt["inner_zip"] = {
            "selected_wrapper_member": inner["path"], "path": str(self.inner_path), "identity": INNER_PIN,
            "selection": "One exact byte/SHA-256/Git identity in the actual wrapper member manifest",
            "original_source_artifact_downloaded": False}
        self.receipt["current_wrapper"] = {
            "source": {"path": str(HELPER_PATH), **HELPER_PIN, "filesystem_mode": 0o644},
            "request": request_info, "receipt": receipt_info, "receipt_status": receipt["status"],
            "provider_files": provider_descriptors, "original_zip": archive_info,
            "extracted_manifest": manifest_info, "actual_member_count": len(members),
            "observed_parent_context": receipt["observed_parent_context"],
            "provider_replay_is_offline": True}
        self.write(OUTPUT / "wrapper-members-verified.json", encoded({
            "schema": "p196.retained-wrapper-members-verified.v1",
            "manifest": manifest_info, "members": members, "selected_original_zip": inner["path"]}))
        self.event("RETAINED_INNER_ZIP_IDENTITY_VERIFIED", member=inner["path"], identity=INNER_PIN)


    def recover_members(self):
        self.inputs_unchanged()
        folder = OUTPUT / "extraction"
        self.mkdir(folder); self.own(folder); self.guard_root()
        extraction = types.SimpleNamespace(remaining=remaining, extracted=0)
        item = {"artifact_id": 17842043351,
                "zip": {key: INNER_PIN[key] for key in ("bytes", "sha256")},
                "max_members": 100000, "max_uncompressed_bytes": self.old_manifest["total_bytes"]}
        self.event("ORIGINAL_MEMBER_EXTRACTION_STARTED", item=item)
        result = self.M.Intake.extract(extraction, item, self.inner_path, folder)
        self.guard_root(); self.own(folder)
        new_info, raw, _ = descriptor(folder / "extracted-members.json", MANIFEST_PIN, 0o600, True)
        same(raw, self.originals_raw[PREFIX + "intake/source-workspace/extracted-members.json"],
             "New extraction is not byte-exactly the complete original33 manifest")
        manifest = parse(raw)
        same(manifest, self.old_manifest, "New extraction row/schema equality differs")
        same(result, {"manifest": MANIFEST_PIN, "file_count": 33, "total_bytes": 1335374222},
             "Accepted extractor result differs from exact original manifest")
        same(extraction.extracted, 1335374222, "Actual extracted byte total differs")
        members = self.member_files(folder / "members", manifest, 33)
        self.observed_members = members
        self.extraction_root_state = directory_state(folder / "members")
        self.receipt["inner_extraction"] = {
            "new_manifest": new_info,
            "original_manifest": self.aliases[PREFIX + "intake/source-workspace/extracted-members.json"]["descriptor"],
            "exact_rows_equal": True, "exact_manifest_bytes_equal": True, "file_count": 33,
            "total_bytes": 1335374222, "legacy_members_root": None,
            "extraction_is_a_new_observation": True, "archived_code_executed": False}
        self.write(OUTPUT / "new-member-verification.json", encoded({
            "schema": "p196.recovered-original-source-members.v1", "manifest": new_info,
            "members": members, "new_execution": self.execution,
            "historical_manifest_rewritten": False}))
        self.inputs_unchanged()
        self.event("ALL33_ORIGINAL_MEMBERS_VERIFIED", total_bytes=1335374222)

    def stage_metadata(self):
        for relative in COPY_PATHS:
            original = self.aliases[PREFIX + relative]
            staged = OUTPUT / "legacy" / relative
            observed = self.write(staged, original["raw"])
            same(pin(observed), pin(original["descriptor"]), "Staged historical metadata differs")
            self.legacy_copies.append({
                "record_path": PREFIX + relative, "legacy_relative_path": relative,
                "original_identity": pin(original["descriptor"]),
                "original_filesystem_mode": self.source_modes[PREFIX + relative],
                "preserved_alias": original["descriptor"], "staged_copy": observed, "legacy_copy": None})
        self.receipt["original_metadata"] = self.legacy_copies
        target = OUTPUT / "legacy/intake/source-workspace/members"
        source = OUTPUT / "extraction/members"
        self.own(source.parent); self.own(target.parent); absent(target)
        same(directory_state(source), self.extraction_root_state, "Verified member root ownership changed")
        self.inputs_unchanged()
        self.receipt["promotions"].append({
            "source": str(source), "destination": str(target), "status": "INTENT",
            "source_directory": list(self.extraction_root_state), "no_replace": True})
        self.save_receipt()
        self.move(source, target)
        same(directory_state(target), self.extraction_root_state, "Staged member root identity changed")
        self.receipt["promotions"][-1]["status"] = "MOVED_VERIFIED_MEMBERS"
        self.save_receipt()
        self.event("ALL13_ORIGINAL_METADATA_COPIES_STAGED", count=len(self.legacy_copies))

    def publish_inputs(self):
        destination_parents = {str(EXTERNAL): self.external_state}
        caller_parent = EXTERNAL / "caller_requests"
        if caller_parent.exists():
            destination_parents[str(caller_parent)] = directory_state(caller_parent)
        else:
            absent(caller_parent); self.guard_root()
            caller_parent.mkdir(mode=0o700)
            destination_parents[str(caller_parent)] = directory_state(caller_parent)
            self.receipt["created_current_caller_parent"] = str(caller_parent)
            self.save_receipt()
        pairs = (
            (OUTPUT / "legacy/intake", EXTERNAL / "intake"),
            (OUTPUT / "legacy/workspace_restoration_bindings", EXTERNAL / "workspace_restoration_bindings"),
            (OUTPUT / "legacy/caller_requests/restoration", caller_parent / "restoration"))
        for source, destination in pairs:
            self.inputs_unchanged()
            self.own(source.parent); self.own(source)
            parent_state = destination_parents[str(destination.parent)]
            same(directory_state(destination.parent), parent_state, "Legacy destination parent changed")
            absent(destination)
            source_state = directory_state(source)
            operation = {"source": str(source), "destination": str(destination), "status": "INTENT",
                         "source_directory": list(source_state), "no_replace": True}
            self.receipt["promotions"].append(operation); self.save_receipt()
            self.guard_root()
            same(directory_state(source), source_state, "Staged metadata ownership changed")
            same(directory_state(destination.parent), parent_state, "Legacy destination parent changed before promotion")
            self.move(source, destination)
            same(directory_state(destination), source_state, "Promoted legacy root identity changed")
            operation["status"] = "PROMOTED"; self.save_receipt()
        for row in self.legacy_copies:
            path = EXTERNAL / row["legacy_relative_path"]
            info, raw, _ = descriptor(path, row["original_identity"], 0o600, True)
            same(raw, self.originals_raw[row["record_path"]], "Published original metadata bytes differ")
            row["legacy_copy"] = info
        members_root = EXTERNAL / "intake/source-workspace/members"
        same(directory_state(members_root), self.extraction_root_state, "Published member root identity differs")
        final_members = self.member_files(members_root, self.old_manifest, 33)
        self.write(OUTPUT / "final-member-verification.json", encoded({
            "schema": "p196.recovered-original-source-members.v1",
            "legacy_members_root": str(members_root), "members": final_members,
            "new_execution": self.execution, "original_member_bytes_unchanged": True}))
        final_inputs = {}
        for name in ("archive", "manifest", "export_receipt", "provider_custody"):
            expected = self.old_request["files"][name]
            path = Path(expected["path"])
            if name == "provider_custody":
                same(path, EXTERNAL / "workspace_restoration_bindings/derived-provider-custody.json",
                     "Original provider-custody path differs")
            else:
                need(path.is_relative_to(members_root / "checkpoint"), "Original checkpoint input escaped fixed root")
            if name == "provider_custody":
                info, _, _ = descriptor(path, expected, 0o600)
            else:
                selected = [row["descriptor"] for row in final_members if row["descriptor"]["path"] == str(path)]
                need(len(selected) == 1, "Verified final checkpoint file is absent or ambiguous")
                info = selected[0]
                same(pin(info), pin(expected), "Verified final checkpoint file identity differs")
            final_inputs[name] = info
        restorer_info, restorer_raw, _ = descriptor(
            EXTERNAL / "workspace_restoration_bindings/restorer-request.json",
            RESTORER_REQUEST_PIN, 0o600, True)
        same(restorer_raw, self.originals_raw[PREFIX + "workspace_restoration_bindings/restorer-request.json"],
             "Published0900 request is not byte-exact")
        final_inputs["restorer_request"] = restorer_info
        self.receipt["legacy_inputs"] = final_inputs
        self.receipt["original_diagnostic"]["original_restorer_request"] = restorer_info
        self.receipt["inner_extraction"]["legacy_members_root"] = str(members_root)
        self.inputs_unchanged()
        for source, destination in pairs:
            same(directory_state(destination), tuple(
                next(row["source_directory"] for row in self.receipt["promotions"]
                     if row["destination"] == str(destination))), "Published directory ownership changed")
        self.receipt.update(
            status="ORIGINAL_SOURCE_WORKSPACE_INPUTS_RECOVERED_NOT_RESTORED",
            canonical_root_absent=True, completed_at=dt.datetime.now(dt.timezone.utc).isoformat(),
            metadata_copy_count=13, verified_original_member_count=33,
            whole_original_zip_reacquired=False, workspace_restored=False,
            all_original_aliases_unchanged=True, all_current_inputs_unchanged=True,
            old_restoration_failure_preserved=True)
        self.event("RECOVERED_EXACT_ORIGINAL_INPUTS_NOT_RESTORED", metadata_count=13, member_count=33)


def validate_request(q):
    need(type(q) is dict and set(q) == {
        "schema", "controller", "self_source", "wrapper_source", "diagnostic_packet",
        "wrapper_request", "wrapper_receipt"}, "Exact recovery request fields required")
    same(q["schema"], "p196.retained-source-recovery.request.v1", "Recovery request schema differs")
    control = q["controller"]
    need(type(control) is dict and set(control) == {
        "repository", "ref", "job", "execution_owner", "commit"}, "Controller fields differ")
    for key, value in (("repository", REPOSITORY), ("ref", BRANCH),
                       ("job", "final_prepare"), ("execution_owner", "agent:99")):
        same(control[key], value, "Current recovery authority differs: " + key)
    need(type(control["commit"]) is str and HEX40.fullmatch(control["commit"]), "Actual controller commit is unbound")
    for key, value in (("GITHUB_REPOSITORY", REPOSITORY), ("GITHUB_REF", BRANCH),
                       ("GITHUB_JOB", "final_prepare"), ("GITHUB_SHA", control["commit"]),
                       ("GITHUB_EVENT_NAME", "push")):
        same(os.environ.get(key), value, "Current execution context differs: " + key)
    values = {}
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        value = os.environ.get(key, "")
        need(value.isdigit() and int(value) > 0, "Actual current provider number is unbound")
        values[key] = int(value)
    request_descriptor(q["self_source"], SELF_PATH)
    request_descriptor(q["wrapper_source"], HELPER_PATH, HELPER_PIN)
    request_descriptor(q["diagnostic_packet"], PACKET_PATH, PACKET_PIN)
    request_descriptor(q["wrapper_request"], WRAPPER / "request.json", mode=0o600)
    request_descriptor(q["wrapper_receipt"], WRAPPER / "receipt.json", mode=0o600)
    return {"repository": REPOSITORY, "controller_commit": control["commit"],
            "run_id": values["GITHUB_RUN_ID"], "run_attempt": values["GITHUB_RUN_ATTEMPT"],
            "ref": BRANCH, "job": "final_prepare"}

def main():
    global CLEANUP_UNTIL
    session = None
    exit_code = 1
    def interrupted(_signum, _frame):
        raise RecoveryError("Recovery interrupted or explicit deadline reached")
    signal.signal(signal.SIGALRM, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    signal.setitimer(signal.ITIMER_REAL, MAX_SECONDS)
    try:
        need(sys.platform.startswith("linux") and sys.flags.optimize == 0
             and sys.flags.isolated == 1 and sys.dont_write_bytecode
             and os.environ.get("PYTHONOPTIMIZE") == "0",
             "Linux isolated nonoptimized -I -B execution is required")
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--request", type=Path, required=True)
        parser.add_argument("--request-sha256", required=True)
        parser.add_argument("--output", type=Path, required=True)
        args = parser.parse_args()
        same(args.request, EXTERNAL / "caller_requests/recovery/request.json", "Recovery caller request path differs")
        same(args.output, OUTPUT, "Recovery output namespace differs")
        same(Path(__file__), SELF_PATH, "Executed source path differs")
        need(type(args.request_sha256) is str and HEX64.fullmatch(args.request_sha256),
             "Root request SHA-256 is unbound")
        request_info, request_raw, request_state = descriptor(args.request, mode=0o600, collect=True)
        same(request_info["sha256"], args.request_sha256, "Root request SHA-256 differs")
        q = parse(request_raw)
        execution = validate_request(q)
        preimages = [(args.request, request_info, request_state, 0o600)]
        loaded = {}
        for key, path in (("self_source", SELF_PATH), ("wrapper_source", HELPER_PATH), ("diagnostic_packet", PACKET_PATH)):
            info, raw, state = descriptor(path, q[key], 0o644, True)
            loaded[key] = raw
            preimages.append((path, info, state, 0o644))
        real_ancestry(EXTERNAL)
        directory_state(EXTERNAL)
        absent(ROOT); absent(OUTPUT)
        absent(EXTERNAL / "intake")
        absent(EXTERNAL / "workspace_restoration_bindings")
        absent(EXTERNAL / "caller_requests/restoration")
        move = no_replace_function()
        os.umask(0o077)
        session = Recovery(q, request_raw, args.request, loaded["self_source"],
                           loaded["wrapper_source"], loaded["diagnostic_packet"], execution, move)
        session.inputs.extend({"path": path, "identity": pin(info), "state": state, "mode": mode}
                              for path, info, state, mode in preimages)
        session.start(request_raw, loaded["self_source"], loaded["wrapper_source"], loaded["diagnostic_packet"])
        session.originals(loaded["diagnostic_packet"])
        session.current_wrapper()
        session.recover_members()
        session.stage_metadata()
        session.publish_inputs()
        exit_code = 0
    except BaseException as error:
        CLEANUP_UNTIL = time.monotonic() + CLEANUP_SECONDS
        signal.setitimer(signal.ITIMER_REAL, CLEANUP_SECONDS)
        failure = {"type": type(error).__name__, "message": str(error)[:4096]}
        if session is not None and session.output_owned:
            session.receipt.update(
                status="FAILED_RETAINED_SOURCE_RECOVERY_PRESERVED_FOR_OWNER_REVIEW",
                error=failure, canonical_root_absent=not ROOT.exists() and not ROOT.is_symlink(),
                partial_owned_outputs_preserved=True, automatic_cleanup=False)
            try:
                session.write(OUTPUT / "failure.json", encoded({
                    "error": failure, "traceback": traceback.format_exc()[-20000:],
                    "current_execution": session.execution,
                    "does_not_authorize_restoration": True}))
                session.save_receipt()
            except BaseException as receipt_error:
                print(json.dumps({"status": "FAILED_RECOVERY_RECEIPT_FINALIZATION",
                                  "error": failure, "receipt_error": type(receipt_error).__name__,
                                  "owned_output": str(OUTPUT)}, sort_keys=True), flush=True)
        else:
            print(json.dumps({"status": "FAILED_RECOVERY_PREFLIGHT", "error": failure,
                              "owned_output_created": False}, sort_keys=True), flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    if session is not None and session.output_owned:
        try:
            CLEANUP_UNTIL = time.monotonic() + CLEANUP_SECONDS
            info, _, _ = descriptor(OUTPUT / "receipt.json", mode=0o600)
            print(json.dumps({"status": session.receipt["status"], "receipt": info,
                              "workspace_restored": False, "exit_code": exit_code},
                             sort_keys=True), flush=True)
        except BaseException as error:
            print(json.dumps({"status": "RECEIPT_READBACK_UNAVAILABLE",
                              "error": type(error).__name__, "exit_code": exit_code}, sort_keys=True), flush=True)
            exit_code = 1
    return exit_code

if __name__ == "__main__":
    raise SystemExit(main())
