#!/usr/bin/env python3
"""Copy a previously accepted object from one exact existing cache. No Lean execution."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys

MiB = 1024 * 1024
MODULE = "P196.FoldedDFAMonitor.Actual196Certificate"
PREFIX = "lean/.lake/build/lib/lean/"
READ_TOTAL = 0
WRITE_TOTAL = 0
MAX_READ_TOTAL = 128 * MiB
MAX_WRITE_TOTAL = 63 * MiB

def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "computed_git_blob": hashlib.sha1(
            b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw
        ).hexdigest(),
    }

def same_pin(actual, expected):
    return (
        actual["bytes"] == expected["bytes"]
        and actual["sha256"] == expected["sha256"]
        and ("git_blob" not in expected or actual["computed_git_blob"] == expected["git_blob"])
    )

def safe_relative(name):
    p = PurePosixPath(name)
    if p.is_absolute() or not p.parts or any(x in ("", ".", "..") for x in p.parts):
        raise ValueError("Unsafe relative path")
    return p

def read_regular(root, name, cap, optional=False):
    global READ_TOTAL
    p = safe_relative(name)
    current = root
    for part in p.parts[:-1]:
        current = current / part
        try:
            mode = current.lstat().st_mode
        except FileNotFoundError:
            if optional:
                return None
            raise
        if not stat.S_ISDIR(mode) or stat.S_ISLNK(mode):
            raise ValueError("Non-directory or symbolic-link parent: " + str(p))
    path = root.joinpath(*p.parts)
    try:
        before = path.lstat()
    except FileNotFoundError:
        if optional:
            return None
        raise
    if not stat.S_ISREG(before.st_mode) or before.st_size > cap:
        raise ValueError("Nonregular or oversized input: " + str(p))
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, flags)
    try:
        opened = os.fstat(fd)
        if not stat.S_ISREG(opened.st_mode) or opened.st_ino != before.st_ino:
            raise ValueError("Input changed before open: " + str(p))
        raw = bytearray()
        while True:
            chunk = os.read(fd, min(MiB, cap + 1 - len(raw)))
            if not chunk:
                break
            raw.extend(chunk)
            if len(raw) > cap:
                raise ValueError("Input exceeded bound: " + str(p))
        after = os.fstat(fd)
    finally:
        os.close(fd)
    if (opened.st_dev, opened.st_ino, opened.st_size, opened.st_mtime_ns) != (
        after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns
    ) or len(raw) != opened.st_size:
        raise ValueError("Input changed during read: " + str(p))
    READ_TOTAL += len(raw)
    if READ_TOTAL > MAX_READ_TOTAL:
        raise ValueError("Aggregate input-byte bound exceeded")
    return bytes(raw)

def write_new(root, name, raw, final_metadata=False):
    global WRITE_TOTAL
    p = safe_relative(name)
    if final_metadata and len(raw) > MiB:
        raise ValueError("Final metadata exceeded reserved bound")
    limit = MAX_WRITE_TOTAL + (MiB if final_metadata else 0)
    if WRITE_TOTAL + len(raw) > limit:
        raise ValueError("Aggregate export-byte bound exceeded")
    path = root.joinpath(*p.parts)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    WRITE_TOTAL += len(raw)
    return {"path": str(p), **identity(raw)}

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")

def actual_environment():
    fields = {
        "candidate_sha": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "event": os.environ.get("GITHUB_EVENT_NAME"),
        "branch": os.environ.get("GITHUB_REF_NAME"),
        "repository": os.environ.get("GITHUB_REPOSITORY"),
        "logical_job": os.environ.get("GITHUB_JOB"),
        "provider_job_id": None,
    }
    if not fields["candidate_sha"] or len(fields["candidate_sha"]) != 40:
        raise ValueError("Missing genuine candidate environment")
    if any(c not in "0123456789abcdef" for c in fields["candidate_sha"]):
        raise ValueError("Invalid candidate SHA")
    if not fields["run_id"] or not fields["run_id"].isdigit():
        raise ValueError("Missing genuine run ID")
    if fields["attempt"] != "1" or fields["event"] != "push":
        raise ValueError("Only a separately reserved first push attempt is permitted")
    return fields

def controls(workspace, plan_name, authorization_name):
    plan_raw = read_regular(workspace, plan_name, MiB)
    if hashlib.sha256(plan_raw).hexdigest() != os.environ.get("P196_COPY_PLAN_SHA256"):
        raise ValueError("Plan does not match the independently reviewed workflow pin")
    plan = json.loads(plan_raw)
    auth_raw = read_regular(workspace, authorization_name, 65536)
    auth = json.loads(auth_raw)
    own = Path(__file__).resolve()
    own_rel = own.relative_to(workspace).as_posix()
    own_raw = read_regular(workspace, own_rel, MiB)
    if not same_pin(identity(own_raw), plan["export_program"]):
        raise ValueError("Exporter source pin mismatch")
    required = {
        "authorized": True,
        "status": "ROOT_RESERVED_ACTUAL196_CERTIFICATE_COPY_ONLY",
        "scope_id": plan["scope_id"],
        "source_parent": plan["source_parent"],
        "plan_sha256": hashlib.sha256(plan_raw).hexdigest(),
        "export_program_sha256": plan["export_program"]["sha256"],
        "cache_key": plan["cache_key"],
        "branch": plan["proposed_branch"],
        "cache_restore_limit": 1,
        "collector_limit": 1,
        "compiler_limit": 0,
        "kernel_limit": 0,
        "search_limit": 0,
        "cache_save_limit": 0,
        "prior_scope_reentry_permitted": False,
    }
    for key, value in required.items():
        if type(auth.get(key)) is not type(value) or auth.get(key) != value:
            raise ValueError("Unbound or incorrect Root authorization: " + key)
    if (not isinstance(auth.get("Root_reservation_commit"), str)
        or len(auth["Root_reservation_commit"]) != 40
        or any(c not in "0123456789abcdef" for c in auth["Root_reservation_commit"])):
        raise ValueError("Root reservation has not been published")
    actual = actual_environment()
    if actual["repository"] != "taco-jpg/p196-algorithm" or actual["branch"] != plan["proposed_branch"]:
        raise ValueError("Wrong repository or branch")
    return plan, identity(plan_raw), identity(auth_raw), actual

def preflight(workspace, output, plan_name, authorization_name):
    output.mkdir(parents=True, exist_ok=False)
    try:
        plan, plan_pin, auth_pin, actual = controls(workspace, plan_name, authorization_name)
        toolchain = read_regular(workspace, "lean/lean-toolchain", 4096)
        if not same_pin(identity(toolchain), plan["toolchain_source"]):
            raise ValueError("Pinned toolchain text mismatch")
        mismatches = []
        for row in plan["context_sources"]:
            raw = read_regular(workspace, row["source_path"], 2 * MiB)
            if not same_pin(identity(raw), row["source"]):
                mismatches.append(row["module"])
        if mismatches:
            raise ValueError("Checkout source mismatch: " + repr(mismatches))
        claim = {
            "schema": "p196.actual196_certificate.copy_only.preflight.v1",
            "status": "ADMITTED_FOR_ONE_EXACT_CACHE_RESTORE_ONLY",
            "plan": plan_pin,
            "authorization": auth_pin,
            "actual_environment": actual,
            "cache_key": plan["cache_key"],
            "collector_invoked": False,
            "source_count": len(plan["context_sources"]),
            "source_or_proof_execution": False,
        }
        write_new(output, "preflight.json", json_bytes(claim))
    except Exception as exc:
        write_new(output, "preflight_error.json", json_bytes({
            "status": "PREFLIGHT_FAILED_CLOSED",
            "error": type(exc).__name__ + ": " + str(exc)[:4000],
            "cache_restore_authorized": False,
            "source_or_proof_execution": False,
        }))
        raise

def collect(workspace, output, plan_name, authorization_name):
    global WRITE_TOTAL
    if not output.is_dir() or output.is_symlink():
        raise ValueError("Missing controlled output directory")
    if sorted(x.name for x in output.iterdir()) != ["preflight.json"]:
        raise ValueError("Output scope was already entered or contains foreign files")
    preflight_raw = read_regular(output, "preflight.json", MiB)
    WRITE_TOTAL = len(preflight_raw)
    claim = json.loads(preflight_raw)
    plan, plan_pin, auth_pin, actual = controls(workspace, plan_name, authorization_name)
    if claim["plan"] != plan_pin or claim["authorization"] != auth_pin or claim["actual_environment"] != actual:
        raise ValueError("Current controls differ from preflight")
    write_new(output, "collector_invocation.json", json_bytes({
        "schema": "p196.actual196_certificate.copy_only.invocation.v1",
        "status": "INVOKED_ONCE_NO_RETRY_AFTER_UNKNOWN",
        "actual_environment": actual,
        "plan": plan_pin,
    }))
    manifest = {
        "schema": "p196.actual196_certificate.copy_only.output.v1",
        "status": "INVOKED_OUTCOME_PENDING",
        "actual_environment": actual,
        "plan": plan_pin,
        "authorization": auth_pin,
        "cache_key": plan["cache_key"],
        "files": [],
        "context_objects": [],
        "optional_absences": [],
        "errors": [],
        "compiler_calls": 0,
        "kernel_calls": 0,
        "search_calls": 0,
        "proof_acceptance": False,
        "whole_import_closure_accepted": False,
        "provider_metadata_join_pending": True,
        "independent_byte_review_pending": True,
    }
    ok = False
    try:
        if os.environ.get("P196_CACHE_HIT") != "true" or os.environ.get("P196_CACHE_MATCHED_KEY") != plan["cache_key"]:
            raise ValueError("Exact cache hit required; no prefix or fallback cache is permitted")
        target_base = PREFIX + MODULE.replace(".", "/")
        obj = read_regular(workspace, target_base + ".olean", 16 * MiB)
        manifest["files"].append(write_new(output, "object/Actual196Certificate.olean", obj))
        trace = read_regular(workspace, target_base + ".trace", MiB, optional=True)
        if trace is not None:
            manifest["files"].append(write_new(output, "object/Actual196Certificate.trace", trace))
        else:
            manifest["optional_absences"].append(target_base + ".trace")
        ilean = read_regular(workspace, target_base + ".ilean", 8 * MiB, optional=True)
        if ilean is not None:
            manifest["files"].append(write_new(output, "object/Actual196Certificate.ilean", ilean))
        else:
            manifest["optional_absences"].append(target_base + ".ilean")
        source = read_regular(workspace, plan["target"]["source_path"], 2 * MiB)
        manifest["files"].append(write_new(output, "object/Actual196Certificate.lean", source))
        ledger_raw = read_regular(workspace, "lean/.lake/kernel-replay-ok.json", 8 * MiB)
        manifest["files"].append(write_new(output, "context/kernel-replay-ok.json", ledger_raw))
        ledger = json.loads(ledger_raw)
        if not isinstance(ledger, dict):
            raise ValueError("Unexpected ledger shape")
        toolchain = read_regular(workspace, "lean/lean-toolchain", 4096)
        if not same_pin(identity(toolchain), plan["toolchain_source"]):
            raise ValueError("Toolchain text changed after preflight")
        h = hashlib.sha256(toolchain.decode("utf-8").strip().encode("utf-8"))
        h.update(obj)
        if trace is not None:
            h.update(trace)
        computed_key = h.hexdigest()
        manifest["target"] = {
            "module": MODULE,
            "object": identity(obj),
            "trace": identity(trace) if trace is not None else None,
            "source": identity(source),
            "ledger_value": ledger.get(MODULE),
            "computed_replay_key": computed_key,
            "historical_accepted_replay_key": plan["target"]["accepted_module_key"],
            "historical_key_match": computed_key == plan["target"]["accepted_module_key"],
            "cached_ledger_match": ledger.get(MODULE) == computed_key,
        }
        for row in plan["actual_transitive_context"]:
            raw = read_regular(workspace, row["object"]["path"], 16 * MiB)
            observed = identity(raw)
            entry = {
                "module": row["module"],
                "object": observed,
                "expected": row["object"],
                "object_match": same_pin(observed, row["object"]),
                "ledger_value": ledger.get(row["module"]),
                "sidecars": [],
            }
            for sidecar in row["context_sidecars"]:
                saved = read_regular(workspace, sidecar["cache_path"], MiB, optional=True)
                if saved is None:
                    entry["sidecars"].append({"path": sidecar["cache_path"], "present": False})
                else:
                    rel = "context/sidecars/" + sidecar["cache_path"][len(PREFIX):]
                    copied = write_new(output, rel, saved)
                    entry["sidecars"].append({
                        "path": sidecar["cache_path"], "present": True, "export": copied,
                        "expected_sha256": sidecar["sha256"],
                        "expected_bytes": sidecar["bytes"],
                        "matches_prior_descriptor": len(saved) == sidecar["bytes"] and hashlib.sha256(saved).hexdigest() == sidecar["sha256"],
                    })
                    manifest["files"].append(copied)
            manifest["context_objects"].append(entry)
        manifest["project_context_object_count"] = len(manifest["context_objects"])
        manifest["project_context_objects_match"] = all(x["object_match"] for x in manifest["context_objects"])
        manifest["target_source_match"] = same_pin(identity(source), plan["target"]["source"])
        manifest["stdlib_runtime_context"] = {
            "toolchain_source": identity(toolchain),
            "existing_runtime_descriptor": plan["existing_runtime_reference"],
            "runtime_or_Std_replay": False,
            "new_runtime_admission": False,
        }
        ok = (
            manifest["target_source_match"]
            and manifest["target"]["historical_key_match"]
            and manifest["target"]["cached_ledger_match"]
            and manifest["project_context_objects_match"]
        )
        manifest["status"] = (
            "COPY_RECOVERED_KEY_AND_PROJECT_CONTEXT_MATCH_PENDING_INDEPENDENT_ACCEPTANCE"
            if ok else "COPY_PRESERVED_WITH_CONTEXT_MISMATCH_NO_ACCEPTANCE"
        )
    except Exception as exc:
        manifest["errors"].append(type(exc).__name__ + ": " + str(exc)[:4000])
        manifest["status"] = "COPY_FAILED_CLOSED_PRESERVE_PRODUCED_BYTES"
    finally:
        manifest["input_bytes_read"] = READ_TOTAL
        manifest["export_bytes_before_manifest"] = WRITE_TOTAL
        write_new(output, "recovery_manifest.json", json_bytes(manifest), final_metadata=True)
        print(json.dumps({
            "status": manifest["status"],
            "manifest": identity((output / "recovery_manifest.json").read_bytes()),
            "exported_file_count": len(manifest["files"]),
            "proof_acceptance": False,
        }, sort_keys=True))
    if not ok:
        raise SystemExit(1)

def main():
    if len(sys.argv) != 5 or sys.argv[1] not in ("preflight", "collect"):
        raise SystemExit("Usage: export_existing_object.py preflight|collect PLAN AUTHORIZATION OUTPUT")
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    output = Path(sys.argv[4]).absolute()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    if output.parent.resolve(strict=True) != temp or output.name != "actual196-certificate-copy-output":
        raise ValueError("Output must be the single reserved runner-temporary directory")
    try:
        if sys.argv[1] == "preflight":
            preflight(workspace, output, sys.argv[2], sys.argv[3])
        else:
            collect(workspace, output, sys.argv[2], sys.argv[3])
    except Exception as exc:
        if output.is_dir() and not output.is_symlink() and not (output / "fatal_error.json").exists():
            write_new(output, "fatal_error.json", json_bytes({
                "status": "FAILED_CLOSED",
                "error": type(exc).__name__ + ": " + str(exc)[:4000],
                "stage": sys.argv[1],
                "proof_acceptance": False,
            }), final_metadata=True)
        raise

if __name__ == "__main__":
    main()
