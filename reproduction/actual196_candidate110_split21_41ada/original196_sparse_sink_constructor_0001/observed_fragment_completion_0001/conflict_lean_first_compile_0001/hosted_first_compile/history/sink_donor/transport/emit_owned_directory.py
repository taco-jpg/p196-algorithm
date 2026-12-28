#!/usr/bin/env python3
"""Read-only bounded stdout transport for the new Sparse first-compile output."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys

MiB = 1024 * 1024
PROTOCOL = "p196-sparse-safety-sink-0001-first-compile-owned-stdout-v1"
COMPILE_SCOPE = "sparse-safety-sink-0001-first-compile"
OUTPUT_NAME = "p196-sparse-safety-sink-0001-first-compile-output"
MAX_DIRECTORY_BYTES = 64 * MiB
MAX_VIRTUAL_BYTES = MiB
MAX_TOTAL_BYTES = 65 * MiB
MAX_FILE_BYTES = 16 * MiB
MAX_FILES = 128
MAX_ENTRIES = 256
MAX_PATH_BYTES = 512
MAX_ERRORS = 128
CHUNK_BYTES = 3072
MAX_RECORD_BYTES = 8192
MAX_CHUNK_RECORD_BYTES = 4608
MAX_PROTOCOL_BYTES = 112 * MiB
MAX_ORIGINAL_BYTES = 128 * MiB
MAX_CHUNK_FRAMES = 22315
MAX_METADATA_FRAMES = 261
WRITTEN = 0
CHUNK_FRAMES = 0
METADATA_FRAMES = 0
ERRORS_TRUNCATED = False

def packed(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def exact_pin(raw, wanted):
    got = pin(raw)
    return got["bytes"] == wanted["bytes"] and got["sha256"] == wanted["sha256"]

def relative_parts(name):
    if not isinstance(name, str) or not name or len(name.encode("utf-8")) > MAX_PATH_BYTES:
        raise ValueError("Relative path bound")
    p = PurePosixPath(name)
    if p.is_absolute() or str(p) != name or any(x in ("", ".", "..") for x in name.split("/")):
        raise ValueError("Noncanonical relative path")
    if any(ord(c) < 32 or ord(c) > 126 for c in name) or "\\" in name:
        raise ValueError("Only exact printable ASCII output names are admitted")
    return p.parts

def stat_key(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_size, st.st_mtime_ns, st.st_ctime_ns)

def read_regular(root, name, cap, expected_stat=None):
    parts = relative_parts(name)
    directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    fd = None
    try:
        for part in parts[:-1]:
            next_directory = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory)
            os.close(directory)
            directory = next_directory
        fd = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory)
        opened = os.fstat(fd)
        if not stat.S_ISREG(opened.st_mode) or opened.st_size > cap:
            raise ValueError("Nonregular or oversized file")
        if expected_stat is not None and stat_key(opened) != expected_stat:
            raise ValueError("File changed before read")
        pieces = []
        total = 0
        while total <= cap:
            part = os.read(fd, min(65536, cap + 1 - total))
            if not part:
                break
            pieces.append(part)
            total += len(part)
        closed = os.fstat(fd)
        if total > cap or total != opened.st_size or stat_key(opened) != stat_key(closed):
            raise ValueError("File changed during read or exceeded bound")
        return b"".join(pieces)
    finally:
        if fd is not None:
            os.close(fd)
        os.close(directory)

def add_error(errors, path, code, exc=None):
    global ERRORS_TRUNCATED
    if len(errors) < MAX_ERRORS:
        errors.append({"path": path[:MAX_PATH_BYTES], "code": code,
                       "detail": "" if exc is None else (type(exc).__name__ + ": " + str(exc))[:512]})
    else:
        ERRORS_TRUNCATED = True

def snapshot(root):
    entries = []
    states = {}
    errors = []
    complete = True
    try:
        root_st = root.lstat()
    except FileNotFoundError:
        return {"state": "ABSENT", "complete": True, "entries": [], "states": {}, "errors": []}
    if not stat.S_ISDIR(root_st.st_mode) or stat.S_ISLNK(root_st.st_mode):
        return {"state": "REFUSED_ROOT", "complete": False, "entries": [], "states": {},
                "errors": [{"path": "", "code": "ROOT_NOT_OWNED_DIRECTORY", "detail": ""}]}
    root_fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    if stat_key(os.fstat(root_fd)) != stat_key(root_st):
        os.close(root_fd)
        raise ValueError("Output root changed before snapshot")
    states[""] = stat_key(root_st)
    pending = [("", root_fd)]
    try:
        while pending:
            rel_parent, directory = pending.pop()
            try:
                children = []
                with os.scandir(directory) as iterator:
                    for child in iterator:
                        if len(entries) + len(children) >= MAX_ENTRIES:
                            raise ValueError("Directory entry bound exceeded")
                        children.append((child.name, child.stat(follow_symlinks=False)))
                children.sort(key=lambda e: e[0])
                for name, st in children:
                    rel = name if not rel_parent else rel_parent + "/" + name
                    try:
                        relative_parts(rel)
                        kind = ("DIRECTORY" if stat.S_ISDIR(st.st_mode) else
                                "REGULAR" if stat.S_ISREG(st.st_mode) else
                                "SYMLINK" if stat.S_ISLNK(st.st_mode) else "NONREGULAR")
                        entries.append({"path": rel, "type": kind,
                                        "observed_bytes_decimal": str(st.st_size)})
                        states[rel] = stat_key(st)
                        if kind == "DIRECTORY":
                            child_fd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory)
                            if stat_key(os.fstat(child_fd)) != stat_key(st):
                                os.close(child_fd)
                                raise ValueError("Directory changed before descent")
                            pending.append((rel, child_fd))
                        elif kind != "REGULAR":
                            complete = False
                            add_error(errors, rel, "REFUSED_" + kind)
                    except Exception as exc:
                        complete = False
                        add_error(errors, rel, "ENTRY_NOT_CAPTURED", exc)
            except Exception as exc:
                complete = False
                add_error(errors, rel_parent, "DIRECTORY_SCAN_INCOMPLETE", exc)
                if len(entries) >= MAX_ENTRIES or "entry bound" in str(exc):
                    break
            finally:
                os.close(directory)
    finally:
        for _, fd in pending:
            os.close(fd)
    entries.sort(key=lambda e: e["path"])
    return {"state": "PRESENT", "complete": complete, "entries": entries, "states": states, "errors": errors}

def actual_environment():
    return {"candidate_sha": os.environ.get("GITHUB_SHA"),
            "run_id": os.environ.get("GITHUB_RUN_ID"),
            "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "event": os.environ.get("GITHUB_EVENT_NAME"),
            "branch": os.environ.get("GITHUB_REF_NAME"),
            "repository": os.environ.get("GITHUB_REPOSITORY"),
            "logical_job": os.environ.get("GITHUB_JOB")}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def valid_hex(value, digits):
    return isinstance(value, str) and len(value) == digits and all(c in "0123456789abcdef" for c in value)

def validate_controls(workspace, plan_name, auth_name, actual):
    plan_raw = read_regular(workspace, plan_name, MiB)
    require(hashlib.sha256(plan_raw).hexdigest() == os.environ.get("P196_SPARSE_SAFETY_SINK_TRANSPORT_PLAN_SHA256"),
            "Frozen transport plan hash")
    plan = json.loads(plan_raw)
    require(plan["schema"] == "p196.sparse_safety_sink0001.first_compile.transport_plan.v1" and
            plan["protocol"] == PROTOCOL and plan["compile_scope_id"] == COMPILE_SCOPE,
            "Exact Sparse first-compile transport plan")
    wanted_limits = {
        "directory_bytes": MAX_DIRECTORY_BYTES, "virtual_inventory_bytes": MAX_VIRTUAL_BYTES,
        "total_transport_raw_bytes": MAX_TOTAL_BYTES, "file_bytes": MAX_FILE_BYTES,
        "directory_files": MAX_FILES, "directory_entries": MAX_ENTRIES, "path_bytes": MAX_PATH_BYTES,
        "error_records": MAX_ERRORS, "chunk_bytes": CHUNK_BYTES, "record_bytes": MAX_RECORD_BYTES,
        "chunk_record_bytes": MAX_CHUNK_RECORD_BYTES, "protocol_bytes": MAX_PROTOCOL_BYTES,
        "original_bytes": MAX_ORIGINAL_BYTES, "chunk_frames": MAX_CHUNK_FRAMES,
        "metadata_frames": MAX_METADATA_FRAMES}
    require(plan["limits"] == wanted_limits and
            all(type(v) is int for v in plan["limits"].values()), "Exact typed transport limits")
    expected = plan["expected_output_paths"]
    require(isinstance(expected, list) and len(expected) == 35 and expected == sorted(set(expected)),
            "Exact expected output inventory")
    for name in expected:
        relative_parts(name)
    own_path = Path(__file__).absolute().relative_to(workspace).as_posix()
    require(own_path == plan["producer"]["path"] and
            exact_pin(read_regular(workspace, own_path, MiB), plan["producer"]), "Producer source identity")
    for key in ("coordinator", "compile_plan", "import_inventory", "Root_source_API",
                "partial_import_adoption", "current_context_FULL", "current_sparse_FULL", "dependency_gate"):
        raw = read_regular(workspace, plan[key]["path"], MiB)
        require(exact_pin(raw, plan[key]), "Frozen Sparse control " + key)
    inventory = json.loads(read_regular(workspace, plan["import_inventory"]["path"], MiB))
    require(inventory["required_dependency_modules"] == 23 and inventory["target_closure_modules"] == 24 and
            len(inventory["modules"]) == 23 and inventory["pending_full_dependency_modules"] == [], "Exact23 import byte descriptors and24 closure")
    gate = json.loads(read_regular(workspace, plan["dependency_gate"]["path"], MiB))
    require(gate["execution_ready"] is True and gate["pending_full_dependency_modules"] == [] and
            gate["current_context_FULL"]["commit"] == plan["current_context_FULL_commit"] and
            gate["current_context_FULL"]["sha256"] == plan["current_context_FULL"]["sha256"] and
            gate["current_sparse_FULL"]["commit"] == plan["current_sparse_FULL_commit"] and
            gate["current_sparse_FULL"]["sha256"] == plan["current_sparse_FULL"]["sha256"],
            "Concrete current-context acceptance binding; no proof status inferred")
    compile_auth_raw = read_regular(workspace, plan["compile_authorization_path"], MiB)
    auth_raw = read_regular(workspace, auth_name, MiB)
    auth = json.loads(auth_raw)
    exact = {
        "authorized": True, "status": "ROOT_RESERVED_SPARSE_SAFETY_SINK_FIRST_COMPILE_STDOUT_TRANSPORT",
        "compile_scope_id": COMPILE_SCOPE, "transport_plan_sha256": hashlib.sha256(plan_raw).hexdigest(),
        "compile_plan_sha256": plan["compile_plan"]["sha256"],
        "producer_sha256": plan["producer"]["sha256"], "decoder_sha256": plan["decoder"]["sha256"],
        "import_inventory_sha256": plan["import_inventory"]["sha256"],
        "dependency_gate_sha256": plan["dependency_gate"]["sha256"],
        "current_context_FULL_sha256": plan["current_context_FULL"]["sha256"],
        "current_sparse_FULL_sha256": plan["current_sparse_FULL"]["sha256"],
        "compile_authorization_sha256": hashlib.sha256(compile_auth_raw).hexdigest(),
        "accepted_context_authority_commit": plan["accepted_context_authority_commit"],
        "source_API_authority_commit": plan["source_API_authority_commit"],
        "current_context_FULL_commit": plan["current_context_FULL_commit"],
        "current_sparse_FULL_commit": plan["current_sparse_FULL_commit"],
        "branch": plan["proposed_branch"], "producer_limit": 1, "original_limit": 1,
        "observer_limit": 1, "decoder_limit": 1, "archive_limit": 0, "old_scope_reentry": False}
    for key, value in exact.items():
        require(key in auth and type(auth[key]) is type(value) and auth[key] == value,
                "Root transport authorization field " + key)
    for key in ("Root_reservation_commit", "candidate_controls_parent", "current_context_FULL_commit", "current_sparse_FULL_commit"):
        require(valid_hex(auth[key], 40), "Exact Root immutable authorization field " + key)
    require(actual["repository"] == "taco-jpg/p196-algorithm" and
            actual["branch"] == plan["proposed_branch"] and actual["event"] == "push" and
            actual["attempt"] == "1" and actual["logical_job"] == "compile-sparse-safety-sink" and
            valid_hex(actual["candidate_sha"], 40) and isinstance(actual["run_id"], str) and
            actual["run_id"].isdigit() and not actual["run_id"].startswith("0"),
            "Genuine GitHub runtime identity")
    return plan, {
        "transport_plan_sha256": hashlib.sha256(plan_raw).hexdigest(),
        "compile_plan_sha256": plan["compile_plan"]["sha256"],
        "producer_sha256": plan["producer"]["sha256"], "decoder_sha256": plan["decoder"]["sha256"],
        "coordinator_sha256": plan["coordinator"]["sha256"],
        "import_inventory_sha256": plan["import_inventory"]["sha256"],
        "dependency_gate_sha256": plan["dependency_gate"]["sha256"],
        "Root_source_API_sha256": plan["Root_source_API"]["sha256"],
        "partial_import_adoption_sha256": plan["partial_import_adoption"]["sha256"],
        "current_context_FULL_sha256": plan["current_context_FULL"]["sha256"],
        "current_sparse_FULL_sha256": plan["current_sparse_FULL"]["sha256"],
        "compile_authorization_sha256": hashlib.sha256(compile_auth_raw).hexdigest(),
        "transport_authorization_sha256": hashlib.sha256(auth_raw).hexdigest(),
        "Root_reservation_commit": auth["Root_reservation_commit"],
        "candidate_controls_parent": auth["candidate_controls_parent"],
        "accepted_context_authority_commit": plan["accepted_context_authority_commit"],
        "source_API_authority_commit": plan["source_API_authority_commit"],
        "current_context_FULL_commit": plan["current_context_FULL_commit"],
        "current_sparse_FULL_commit": plan["current_sparse_FULL_commit"]}

def emit(record, emergency=False):
    global WRITTEN, CHUNK_FRAMES, METADATA_FRAMES
    raw = packed(record)
    cap = MAX_CHUNK_RECORD_BYTES if record.get("kind") == "OWNED_FILE_CHUNK" else MAX_RECORD_BYTES
    require(len(raw) <= cap, "Per-frame encoded bound")
    if record.get("kind") == "OWNED_FILE_CHUNK":
        require(CHUNK_FRAMES + 1 <= MAX_CHUNK_FRAMES, "Chunk-frame count bound")
    else:
        require(METADATA_FRAMES + 1 <= MAX_METADATA_FRAMES - (0 if emergency else 1),
                "Metadata-frame count bound with reserved abort frame")
    limit = MAX_PROTOCOL_BYTES if emergency else MAX_PROTOCOL_BYTES - MAX_RECORD_BYTES
    require(WRITTEN + len(raw) <= limit, "Total protocol encoded bound")
    sys.stdout.buffer.write(raw)
    sys.stdout.buffer.flush()
    WRITTEN += len(raw)
    if record.get("kind") == "OWNED_FILE_CHUNK":
        CHUNK_FRAMES += 1
    else:
        METADATA_FRAMES += 1

def emit_file(role, path, origin, raw):
    identity = pin(raw)
    header = {"role": role, "path": path, "origin": origin, "status": "EXACT_RAW_BYTES",
              **identity, "chunks": (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES}
    emit({"kind": "OWNED_FILE_BEGIN", **header})
    for index, offset in enumerate(range(0, len(raw), CHUNK_BYTES)):
        emit({"kind": "OWNED_FILE_CHUNK", "role": role, "index": index,
              "data_base64": base64.b64encode(raw[offset:offset + CHUNK_BYTES]).decode("ascii")})
    emit({"kind": "OWNED_FILE_END", **header})

def output_protocol(actual, context, inventory, captured):
    inventory_raw = packed(inventory)
    require(len(inventory_raw) <= MAX_VIRTUAL_BYTES, "Virtual directory inventory bound")
    emit({"kind": "OWNED_DIAGNOSTIC_BEGIN", "protocol": PROTOCOL,
          "mode": "READ_ONLY_SPARSE_FIRST_COMPILE_OUTPUT", "compile_scope_id": COMPILE_SCOPE,
          "actual_environment": actual, "context": context, "directory": inventory["directory"],
          "files_planned": 1 + len(captured), "maximum_directory_bytes": MAX_DIRECTORY_BYTES,
          "maximum_virtual_inventory_bytes": MAX_VIRTUAL_BYTES, "maximum_total_bytes": MAX_TOTAL_BYTES,
          "maximum_file_bytes": MAX_FILE_BYTES, "maximum_files": MAX_FILES, "maximum_entries": MAX_ENTRIES,
          "maximum_path_bytes": MAX_PATH_BYTES, "maximum_errors": MAX_ERRORS, "chunk_bytes": CHUNK_BYTES,
          "maximum_record_bytes": MAX_RECORD_BYTES, "maximum_chunk_record_bytes": MAX_CHUNK_RECORD_BYTES,
          "maximum_protocol_bytes": MAX_PROTOCOL_BYTES, "maximum_original_bytes": MAX_ORIGINAL_BYTES,
          "maximum_chunk_frames": MAX_CHUNK_FRAMES, "maximum_metadata_frames": MAX_METADATA_FRAMES,
          "controls_admitted": inventory["controls_admitted"],
          "proof_calls": 0, "compiler_calls": 0, "kernel_calls": 0, "restoration_calls": 0,
          "network_calls": 0, "file_writes": 0, "git_writes": 0, "no_success_inferred": True})
    emit_file("directory_inventory", "@producer/directory_inventory.json",
              "GENERATED_READ_ONLY_METADATA", inventory_raw)
    for record, raw in captured:
        emit_file(record["role"], record["path"], "EXISTING_DIRECTORY_FILE", raw)
    directory_bytes = sum(len(raw) for _, raw in captured)
    emit({"kind": "OWNED_DIAGNOSTIC_END", "protocol": PROTOCOL,
          "status": ("COMPLETE_DIRECTORY_BYTES_ONLY" if inventory["admitted_complete_diagnostic"] else
                     "INCOMPLETE_DIAGNOSTIC_EXPLICIT_BOUNDARIES"),
          "files_exported": 1 + len(captured), "raw_bytes_exported": len(inventory_raw) + directory_bytes,
          "directory_bytes_exported": directory_bytes, "inventory_sha256": pin(inventory_raw)["sha256"],
          "inventory_complete": inventory["inventory_complete"], "snapshot_stable": inventory["snapshot_stable"],
          "controls_admitted": inventory["controls_admitted"],
          "complete_directory_bytes": inventory["complete_directory_bytes"],
          "admitted_complete_diagnostic": inventory["admitted_complete_diagnostic"],
          "artifact_required_for_omitted_bytes": inventory["artifact_required_for_omitted_bytes"],
          "artifact_preservation_is_workflow_intent_only": True, "proof_status_not_inferred": True,
          "proof_calls": 0, "compiler_calls": 0, "kernel_calls": 0, "restoration_calls": 0,
          "network_calls": 0, "file_writes": 0, "git_writes": 0})

def main():
    require(len(sys.argv) == 4, "Usage: producer TRANSPORT_PLAN TRANSPORT_AUTHORIZATION OUTPUT")
    actual = actual_environment()
    plan = None
    context = None
    errors = []
    controls_admitted = False
    try:
        workspace = Path(os.environ["GITHUB_WORKSPACE"]).absolute()
        require(workspace == Path("/home/runner/work/p196-algorithm/p196-algorithm"),
                "Exact hosted workspace")
        plan, context = validate_controls(workspace, sys.argv[1], sys.argv[2], actual)
        controls_admitted = True
    except Exception as exc:
        add_error(errors, "", "CONTROL_ADMISSION_FAILED", exc)
    root = None
    first = {"state": "UNAVAILABLE", "complete": False, "entries": [], "states": {}, "errors": []}
    second = first
    try:
        proposed_root = Path(os.environ["RUNNER_TEMP"]) / OUTPUT_NAME
        require(proposed_root == Path("/home/runner/work/_temp") / OUTPUT_NAME and Path(sys.argv[3]) == proposed_root,
                "Exact owned output directory")
        root = proposed_root
        first = snapshot(root)
    except Exception as exc:
        add_error(errors, "", "OUTPUT_SNAPSHOT_FAILED", exc)
    for error in first["errors"]:
        add_error(errors, error["path"], error["code"], error["detail"])
    entries = [dict(row) for row in first["entries"]]
    captured = []
    total = 0
    regular_count = 0
    for row in entries:
        if row["type"] != "REGULAR":
            continue
        regular_count += 1
        name = row["path"]
        try:
            require(len(captured) < MAX_FILES, "Directory file count bound")
            expected_stat = first["states"][name]
            require(expected_stat[3] <= MAX_FILE_BYTES, "Individual file bound")
            require(total + expected_stat[3] <= MAX_DIRECTORY_BYTES, "Directory raw total bound")
            raw = read_regular(root, name, MAX_FILE_BYTES, expected_stat)
            require(total + len(raw) <= MAX_DIRECTORY_BYTES, "Captured directory raw total bound")
            descriptor = {"role": "file_" + str(len(captured)).zfill(4), "path": name,
                          **pin(raw), "chunks": (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES}
            captured.append((descriptor, raw))
            total += len(raw)
            row["capture_status"] = "EXACT_RAW_BYTES"
            row["export_role"] = descriptor["role"]
        except Exception as exc:
            row["capture_status"] = "NOT_CAPTURED_EXPLICIT_BOUNDARY"
            add_error(errors, name, "FILE_NOT_CAPTURED", exc)
    try:
        require(root is not None, "Output root unavailable")
        second = snapshot(root)
    except Exception as exc:
        second = {"state": "UNAVAILABLE", "complete": False, "entries": [], "states": {}, "errors": []}
        add_error(errors, "", "SECOND_SNAPSHOT_FAILED", exc)
    for error in second["errors"]:
        add_error(errors, error["path"], error["code"], error["detail"])
    snapshot_stable = (first["state"] == second["state"] and first["states"] == second["states"] and
                       first["entries"] == second["entries"] and first["complete"] and second["complete"])
    if not snapshot_stable:
        add_error(errors, "", "OUTPUT_CHANGED_OR_INCOMPLETE_SNAPSHOT")
    present_names = set(row["path"] for row in entries)
    expected = plan["expected_output_paths"] if plan is not None else []
    inventory_complete = bool(first["complete"] and second["complete"] and not ERRORS_TRUNCATED)
    complete_bytes = bool(inventory_complete and snapshot_stable and
                          regular_count == len(captured) and
                          all(row["type"] in ("DIRECTORY", "REGULAR") for row in entries))
    admitted_complete = bool(complete_bytes and controls_admitted and not errors and not ERRORS_TRUNCATED)
    inventory = {
        "schema": "p196.sparse_safety_sink0001.first_compile.directory_inventory.v1",
        "directory": str(root) if root is not None else None,
        "directory_state": first["state"], "inventory_complete": inventory_complete,
        "snapshot_stable": bool(snapshot_stable), "controls_admitted": controls_admitted,
        "entries": entries, "entry_count": len(entries),
        "files": [record for record, _ in captured], "regular_file_count": regular_count,
        "captured_file_count": len(captured), "captured_directory_bytes": total,
        "absent_expected_paths": [name for name in expected if name not in present_names],
        "expected_paths_available": plan is not None, "errors": errors,
        "errors_truncated": ERRORS_TRUNCATED, "complete_directory_bytes": complete_bytes,
        "admitted_complete_diagnostic": admitted_complete,
        "artifact_required_for_omitted_bytes": not complete_bytes,
        "compile_or_proof_status_inferred": False}
    output_protocol(actual, context, inventory, captured)
    if not admitted_complete:
        raise SystemExit(1)

def fatal_boundary(exc):
    detail = (type(exc).__name__ + ": " + str(exc))[:512]
    if WRITTEN == 0:
        inventory = {
            "schema": "p196.sparse_safety_sink0001.first_compile.directory_inventory.v1",
            "directory": None, "directory_state": "UNAVAILABLE", "inventory_complete": False,
            "snapshot_stable": False, "controls_admitted": False, "entries": [], "entry_count": 0,
            "files": [], "regular_file_count": 0, "captured_file_count": 0, "captured_directory_bytes": 0,
            "absent_expected_paths": [], "expected_paths_available": False,
            "errors": [{"path": "", "code": "PRODUCER_FATAL_BEFORE_EMISSION", "detail": detail}],
            "errors_truncated": False, "complete_directory_bytes": False,
            "admitted_complete_diagnostic": False, "artifact_required_for_omitted_bytes": True,
            "compile_or_proof_status_inferred": False}
        output_protocol(actual_environment(), None, inventory, [])
    else:
        emit({"kind": "OWNED_DIAGNOSTIC_ABORT", "protocol": PROTOCOL,
              "status": "INCOMPLETE_DIAGNOSTIC_PRODUCER_ABORT",
              "error_class": type(exc).__name__, "detail": detail,
              "protocol_bytes_before_abort": WRITTEN,
              "artifact_required_for_omitted_bytes": True, "proof_status_not_inferred": True}, emergency=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        try:
            fatal_boundary(exc)
        except Exception:
            pass
        raise SystemExit(1)
