#!/usr/bin/env python3
"""Collect existing child295 evidence without provider or native execution."""
from pathlib import Path
import base64
import hashlib
import json
import os
import stat
import sys
import time
import types

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "22c6721c5ea65044ea0209d532a5d642f1bd983b"
WRAPPER_GIT = "5f4ec12612145acd48a0f6884319eaedd74336f2"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                ("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}

def stamp(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_size, st.st_mtime_ns, st.st_ctime_ns)

def load_wrapper():
    path = HERE / "run_child295.py"
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
            and 0 < before.st_size <= 128 * 1024, "Missing bounded wrapper source")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        fd_before = os.fstat(stream.fileno())
        raw = stream.read(128 * 1024 + 1)
        fd_after = os.fstat(stream.fileno())
    require(stamp(before) == stamp(fd_before) == stamp(fd_after) == stamp(path.lstat())
            and len(raw) == before.st_size and identity(raw)["computed_git_blob"] == WRAPPER_GIT,
            "Exact wrapper source differs")
    module = types.ModuleType("original18_child295_collection_wrapper")
    module.__file__ = str(path)
    module.__package__ = ""
    sys.modules[module.__name__] = module
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module

def main():
    started = time.monotonic()
    require(sys.argv[1:] == ["collect"], "Only the bounded collection entry is available")
    w = load_wrapper()
    tmp = w.root_directory(os.environ["RUNNER_TEMP"])
    workspace = w.root_directory(os.environ["GITHUB_WORKSPACE"])
    require(HERE.is_relative_to(workspace), "Collection source is outside checkout")
    raw_spec = w.small_file(HERE / "original295-spec.json", 1024 * 1024)
    require(identity(raw_spec)["computed_git_blob"] == SPEC_GIT,
            "Exact collection specification differs")
    spec = json.loads(raw_spec.decode("utf-8", errors="strict"))
    contract = spec["collection_contract"]
    require(spec["repository"] == "taco-jpg/p196-algorithm"
            and contract["wall_seconds"] == 300
            and contract["new_native_acceptance_claimed_by_collector"] is False,
            "Collection contract changed")
    work = tmp / spec["paths"]["whole_output_work"]
    if not work.exists():
        require(not work.is_symlink(), "Redirected output work")
        work.mkdir(mode=0o700)
    require(w.root_directory(str(work)) == work, "Unexpected output work root")
    evidence = work / "evidence"
    if not evidence.exists():
        require(not evidence.is_symlink(), "Redirected evidence directory")
        evidence.mkdir()
    require(w.root_directory(str(evidence)) == evidence, "Unexpected evidence root")
    binding_path = work / contract["binding_filename"]
    require(not binding_path.exists() and not binding_path.is_symlink(),
            "Collection is single-use; existing binding is never overwritten")
    errors = []
    files = {}
    unverified = {}
    accounting = None
    count = None
    count_known = False
    inventory_complete = True
    total_bytes = 0
    exported_bytes = 0
    export_rows = []

    def remaining():
        require(time.monotonic() - started < contract["wall_seconds"],
                "Bounded collection wall time exceeded")

    def relative(path):
        value = path.relative_to(work).as_posix()
        require(value and not value.startswith("/") and "\\" not in value
                and all(p not in ("", ".", "..") for p in value.split("/")),
                "Unsafe collection member")
        cursor = work
        for p in path.relative_to(work).parts[:-1]:
            cursor = cursor / p
            st = cursor.lstat()
            require(stat.S_ISDIR(st.st_mode) and not cursor.is_symlink(),
                    "Redirected collection parent")
        return value

    def new_bytes(path, raw):
        require(path.is_relative_to(work), "Collection output escaped its owned root")
        relative(path)
        require(not path.exists() and not path.is_symlink(),
                "Refusing existing collection output")
        with path.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())

    def read_bytes(path, maximum):
        remaining()
        before = path.lstat()
        require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
                and 0 <= before.st_size <= maximum, "Unbounded collection input")
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
            fd_before = os.fstat(stream.fileno())
            chunks = []
            size = 0
            while True:
                remaining()
                block = stream.read(min(1024 * 1024, maximum + 1 - size))
                if not block:
                    break
                size += len(block)
                require(size <= maximum, "Collection input grew past its bound")
                chunks.append(block)
            fd_after = os.fstat(stream.fileno())
        require(size == before.st_size and
                stamp(before) == stamp(fd_before) == stamp(fd_after) == stamp(path.lstat()),
                "Collection input changed while reading")
        return b"".join(chunks)

    def record_file(path, maximum):
        remaining()
        before = path.lstat()
        require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
                and 0 <= before.st_size <= maximum, "Unbounded evidence member")
        sha = hashlib.sha256()
        git = hashlib.sha1(("blob " + str(before.st_size) + "\0").encode("ascii"))
        size = 0
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
            fd_before = os.fstat(stream.fileno())
            while True:
                remaining()
                block = stream.read(1024 * 1024)
                if not block:
                    break
                size += len(block)
                require(size <= maximum, "Evidence member exceeded its bound")
                sha.update(block)
                git.update(block)
            fd_after = os.fstat(stream.fileno())
        require(size == before.st_size and
                stamp(before) == stamp(fd_before) == stamp(fd_after) == stamp(path.lstat()),
                "Evidence member changed while hashing")
        return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}

    # Read and preserve the small actual counter BEFORE any archive hashing.
    # Missing or unreadable observations are unknown, never an invented zero.
    try:
        failure_path = evidence / "child295-failure.json"
        observation_path = None
        if failure_path.exists():
            observation_path = failure_path
        else:
            event_dir = evidence / "intake-events"
            if event_dir.exists():
                require(w.root_directory(str(event_dir)) == event_dir,
                        "Redirected intake-event directory")
                candidates = []
                for path in event_dir.iterdir():
                    require(len(candidates) < 64, "Unbounded intake-event count")
                    require(path.is_file() and not path.is_symlink(),
                            "Unexpected intake-event member")
                    candidates.append(path)
                if candidates:
                    observation_path = sorted(candidates)[-1]
        if observation_path is not None:
            raw = read_bytes(observation_path, 1024 * 1024)
            new_bytes(evidence / "acquisition-accounting.original.json", raw)
            observation = json.loads(raw.decode("utf-8", errors="strict"))
            require(observation["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observation["run_id"]) == os.environ.get("GITHUB_RUN_ID"),
                    "Acquisition counter belongs to another current run")
            if observation_path == failure_path:
                measured = observation["original295_request_attempts"]
                require(observation["request_count_known"] is True
                        and observation["original291_requests"] == 0,
                        "Invalid failure counter observation")
            else:
                measured = observation["archive_endpoint_request_attempts"]
                require(observation["artifact_id"] == spec["parent"]["artifact"]["id"]
                        and observation["request_count_known"] is True
                        and observation["original291_acquisitions"] == 0,
                        "Invalid intake counter observation")
            require(type(measured) is int and measured in (0, 1), "Invalid measured request count")
            count = measured
            count_known = True
            accounting = {"member": relative(observation_path), "raw_record": identity(raw),
                          "retained_raw_member": "evidence/acquisition-accounting.original.json"}
    except BaseException as error:
        errors.append({"phase": "early-acquisition-accounting",
                       "type": type(error).__name__, "message": str(error)})

    # Preserve the complete actual16516-byte ledger as raw data when available.
    # It remains inside the whole295 archive regardless of this convenience view.
    try:
        input_root = tmp / spec["paths"]["input_directory"]
        ledger = spec["raw_members"]["ledger"]
        source = input_root / Path(ledger["input_path"])
        if source.exists():
            require(w.root_directory(str(input_root)) == input_root,
                    "Redirected current input root")
            w.root_directory(str(source.parent))
            raw = read_bytes(source, ledger["record"]["bytes"])
            require(identity(raw) == ledger["record"], "Current raw ledger identity differs")
            destination = work / contract["complete_current_ledger_raw_copy"]
            new_bytes(destination, raw)
    except BaseException as error:
        errors.append({"phase": "current-ledger-raw-view",
                       "type": type(error).__name__, "message": str(error)})

    # Preserve every executed source body and the actual run binding, independently
    # of whether intake or native work started. No current workflow is inferred.
    try:
        host = evidence / "current-host"
        require(not host.exists() and not host.is_symlink(), "Current host evidence already exists")
        host.mkdir()
        (host / "standalone").mkdir()
        source_rows = [
            ("original295-spec.json", HERE / "original295-spec.json", SPEC_GIT),
            ("run_child295.py", HERE / "run_child295.py", WRAPPER_GIT),
            ("child295_intake.py", HERE / "child295_intake.py", w.AUTHORITY_GIT),
            ("collect_child295.py", HERE / "collect_child295.py", None),
            ("run-binding.json", HERE / "run-binding.json", None),
            ("standalone/standalone_gate.py",
             workspace / spec["standalone"]["publication_directory"] /
             spec["standalone"]["controller"]["filename"],
             spec["standalone"]["controller"]["computed_git_blob"]),
            ("standalone/scope.json",
             workspace / spec["standalone"]["publication_directory"] /
             spec["standalone"]["scope"]["filename"],
             spec["standalone"]["scope"]["computed_git_blob"]),
        ]
        for name, source, expected in source_rows:
            remaining()
            w.root_directory(str(source.parent))
            raw = read_bytes(source, 1024 * 1024)
            if expected is not None:
                require(identity(raw)["computed_git_blob"] == expected,
                        "Current source identity differs: " + name)
            new_bytes(host / name, raw)
    except BaseException as error:
        errors.append({"phase": "current-host-raw-view",
                       "type": type(error).__name__, "message": str(error)})

    archive_name = "evidence/" + spec["paths"]["archive_relative_to_evidence"]
    partial_name = "evidence/" + spec["paths"]["partial_relative_to_evidence"]
    archive_record = None
    partial_record = None
    archive_identity_verified = False
    candidates = []
    try:
        for directory, dirs, names in os.walk(work, followlinks=False):
            remaining()
            for name in [*dirs, *names]:
                path = Path(directory) / name
                relative(path)
                st = path.lstat()
                require(not path.is_symlink(), "Unexpected evidence symlink")
                require(stat.S_ISDIR(st.st_mode) or stat.S_ISREG(st.st_mode),
                        "Unexpected special evidence file")
                if stat.S_ISREG(st.st_mode):
                    require(path != binding_path, "Existing binding appeared")
                    candidates.append(path)
                    require(len(candidates) <= contract["max_regular_files"],
                            "Evidence file-count bound exceeded")
                    total_bytes += st.st_size
                    require(total_bytes <= contract["max_total_bytes"],
                            "Evidence total-byte bound exceeded")
        # The only already-acquired original is hashed first. It stays physically
        # inside output if hashing, later collection, or export fails.
        candidates.sort(key=lambda p: (
            0 if relative(p) in (archive_name, partial_name) else 1, relative(p)))
    except BaseException as error:
        inventory_complete = False
        errors.append({"phase": "inventory",
                       "type": type(error).__name__, "message": str(error)})

    for path in candidates:
        name = relative(path)
        try:
            maximum = spec["parent"]["artifact"]["bytes"] if name in (archive_name, partial_name) \
                else contract["non_archive_file_bytes"]
            rec = record_file(path, maximum)
            files[name] = rec
            if name == archive_name:
                archive_record = rec
                expected = spec["parent"]["artifact"]
                require(rec["bytes"] == expected["bytes"] and rec["sha256"] == expected["sha256"],
                        "Retained whole original295 identity differs")
                archive_identity_verified = True
            if name == partial_name:
                partial_record = rec
        except BaseException as error:
            try:
                st = path.lstat()
                unverified[name] = {"bytes_observed": st.st_size, "device": st.st_dev,
                                    "inode": st.st_ino, "mtime_ns": st.st_mtime_ns,
                                    "ctime_ns": st.st_ctime_ns,
                                    "classification": "UNVERIFIED_DIAGNOSTIC_BYTES",
                                    "identity_claimed": False}
            except BaseException:
                unverified[name] = {"classification": "UNREADABLE_DIAGNOSTIC_PATH",
                                    "identity_claimed": False}
            errors.append({"phase": "hash-member", "member": name,
                           "type": type(error).__name__, "message": str(error)})
    if archive_name in files and partial_name in files:
        errors.append({"phase": "whole-custody", "message": "Both verified and partial archive names exist"})
    acceptance_name = "evidence/child295-acceptance.json"
    failure_name = "evidence/child295-failure.json"
    if acceptance_name in files:
        if not archive_identity_verified or not count_known or count != 1:
            errors.append({"phase": "whole-custody", "message": "Acceptance lacks measured complete295 custody"})
        if contract["complete_current_ledger_raw_copy"] not in files:
            errors.append({"phase": "whole-custody", "message": "Acceptance lacks the complete raw current ledger view"})

    # Export canonical base64 chunks of actual preserved raw bytes. The export
    # cap never truncates the retained original files or reconstructs JSON keys.
    export_names = [
        acceptance_name, "evidence/acceptance.json", "evidence/attempt-result.json",
        "evidence/original295-input-authority.json", "evidence/actual291-input-authority.json",
        contract["complete_current_ledger_raw_copy"], failure_name,
    ]
    for name in export_names:
        if name not in files:
            continue
        rec = files[name]
        if rec["bytes"] > contract["raw_export_file_bytes"] or \
                exported_bytes + rec["bytes"] > contract["raw_export_total_bytes"]:
            export_rows.append({"member": name, "record": rec, "exported": False,
                                "reason": "EXPLICIT_RAW_EXPORT_BOUND"})
            continue
        try:
            raw = read_bytes(work / name, contract["raw_export_file_bytes"])
            require(identity(raw) == rec, "Raw export identity changed")
            width = contract["raw_export_chunk_bytes"]
            parts_count = max(1, (len(raw) + width - 1) // width)
            for number in range(parts_count):
                remaining()
                offset = number * width
                chunk = raw[offset:offset + width]
                print("ORIGINAL18_RAW_CHUNK " + json.dumps({
                    "member": name, "part": number + 1, "parts": parts_count,
                    "offset": offset, "bytes": len(chunk), "whole_record": rec,
                    "base64": base64.b64encode(chunk).decode("ascii")
                }, sort_keys=True, separators=(",", ":")), flush=True)
            exported_bytes += len(raw)
            export_rows.append({"member": name, "record": rec, "exported": True,
                                "parts": parts_count, "chunk_bytes": width})
        except BaseException as error:
            export_rows.append({"member": name, "record": rec, "exported": False,
                                "reason": "EXPORT_FAILED_OR_INCOMPLETE"})
            errors.append({"phase": "raw-export", "member": name,
                           "type": type(error).__name__, "message": str(error)})
    export_index = {
        "schema": "p196-original18-child295-raw-export-index-v1",
        "source_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "actual_raw_bytes_exported": exported_bytes, "files": export_rows,
        "json_reserialization_of_raw_receipts": False,
        "full_raw_originals_remain_in_output": True,
    }
    export_raw = (json.dumps(export_index, sort_keys=True, indent=2) + "\n").encode("utf-8")
    new_bytes(evidence / "raw-export-index.json", export_raw)
    files["evidence/raw-export-index.json"] = identity(export_raw)
    if len(set(files) | set(unverified)) + 1 > contract["max_regular_files"] or \
            total_bytes + len(export_raw) > contract["max_total_bytes"]:
        inventory_complete = False
        errors.append({"phase": "final-inventory", "message": "Collection output bound exceeded"})
    if time.monotonic() - started >= contract["wall_seconds"]:
        errors.append({"phase": "final-deadline", "message": "Collection deadline reached before completion"})
    result = {
        "schema": contract["schema"],
        "status": "COMPLETE_CUSTODY_INVENTORY" if inventory_complete and not errors else
                  "PARTIAL_DIAGNOSTIC_CUSTODY_INVENTORY",
        "repository": spec["repository"],
        "source_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "parent_source_commit": spec["parent"]["source_commit"],
        "original295_artifact": spec["parent"]["artifact"],
        "original295_request_count": count, "request_count_known": count_known,
        "single_original295_request_upper_bound": 1, "original291_provider_requests": 0,
        "counter_raw_observation": accounting,
        "whole_archive_member": archive_name if archive_identity_verified else None,
        "whole_archive_record": archive_record,
        "whole_original295_identity_verified": archive_identity_verified,
        "unverified_partial_member": partial_name if partial_name in files or partial_name in unverified else None,
        "partial_record": partial_record,
        "all_nested_originals_remain_inside_whole295": archive_identity_verified,
        "acquired_bytes_were_written_directly_into_output": True,
        "fallback_archive_copy_attempted": False,
        "files": files, "copied_files": len(files),
        "unverified_diagnostic_files": unverified,
        "inventory_complete": inventory_complete, "custody_errors": errors,
        "raw_export_index": files["evidence/raw-export-index.json"],
        "current_parent_products_described": 322, "current_parent_descriptor_keys_described": 46,
        "current_parent_ledger_bytes": 16516,
        "new_standalone_module_scope": 6, "full_endpoint_scope": 8, "explicit_argument_scope": 110,
        "infrastructure_source_regenerations_described": 4,
        "infrastructure_new_mathematical_credit": 0,
        "outer_acceptance_receipt_present": acceptance_name in files,
        "failure_receipt_present": failure_name in files,
        "native_acceptance_claimed_by_collector": False,
        "provider_requests_by_collector": 0, "native_processes_by_collector": 0,
        "wall_limit_seconds": 300, "collection_elapsed_seconds": time.monotonic() - started,
    }
    raw_result = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode("utf-8")
    new_bytes(binding_path, raw_result)
    print("ORIGINAL18_CHILD295_COLLECTION " + json.dumps({
        "status": result["status"], "binding": identity(raw_result),
        "files": len(files), "unverified_files": len(unverified),
        "whole_original295_identity_verified": archive_identity_verified,
        "original295_request_count": count, "request_count_known": count_known,
        "native_acceptance_claimed": False, "custody_errors": errors
    }, sort_keys=True, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
