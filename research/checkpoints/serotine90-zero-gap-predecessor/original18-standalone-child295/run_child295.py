#!/usr/bin/env python3
"""Inactive original18 standalone gate over one complete accepted295 carrier."""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import signal
import stat
import sys
import time
import types

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
REPOSITORY = "taco-jpg/p196-algorithm"
SPEC_GIT = "22c6721c5ea65044ea0209d532a5d642f1bd983b"
AUTHORITY_GIT = "82fa08f1f6e5b984287047d80305c5abe35a36f8"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                ("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}

def root_directory(value):
    require(isinstance(value, str) and Path(value).is_absolute(), "Root must be absolute")
    path = Path(value)
    for part in reversed([path, *path.parents]):
        st = part.lstat()
        require(stat.S_ISDIR(st.st_mode) and not part.is_symlink(), "Redirected root component")
    return path.resolve(strict=True)

def small_file(path, maximum):
    root_directory(str(path.parent))
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
            and 0 <= before.st_size <= maximum, "Missing or unbounded current source input")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        fd_before = os.fstat(stream.fileno())
        raw = stream.read(maximum + 1)
        fd_after = os.fstat(stream.fileno())
    after = path.lstat()
    def stamp(st):
        return (st.st_dev, st.st_ino, st.st_mode, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    require(len(raw) == before.st_size and len(raw) <= maximum
            and stamp(before) == stamp(fd_before) == stamp(fd_after) == stamp(after),
            "Current source input changed while reading")
    return raw

def load_module(path, expected, name):
    raw = small_file(path, expected["bytes"])
    actual = identity(raw)
    require(actual["bytes"] == expected["bytes"] and actual["sha256"] == expected["sha256"]
            and actual["computed_git_blob"] ==
                expected.get("computed_git_blob", expected.get("git_blob")),
            "Exact module source differs: " + name)
    module = types.ModuleType(name)
    module.__file__ = str(path)
    module.__package__ = ""
    sys.modules[name] = module
    # Execute exactly the authenticated bytes, never a second pathname read.
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module, raw

def check_binding(g, scope, raw, spec, tmp):
    b = g.load_json(raw, "Root child295 run binding")
    require(b["schema"] == "p196-original18-standalone-root-binding-v1"
            and b["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN",
            "The child295 standalone component is inactive")
    for field in ("source_commit", "base_commit", "root_input_review"):
        require(isinstance(b[field], str) and re.fullmatch("[0-9a-f]{40}", b[field]),
                "Unbound Root identity: " + field)
    require(type(b["attempt"]) is int and b["attempt"] == 1
            and type(b["run_id"]) is int and b["run_id"] > 0
            and type(b["job_id"]) is int and b["job_id"] > 0,
            "Missing exact current Root run/job identity")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_SHA") == b["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(b["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Current execution identity differs")
    require(b["supplier_mode"] == spec["standalone"]["selected_child_supplier_mode"] ==
            "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES"
            and b["historical_compatibility_record"] is None,
            "The selected child permits only four current-context infrastructure regenerations")
    require(spec["source_activation_blockers"] == [],
            "A known source failure remains; no original endpoint or native execution is permitted")
    origin, custody, child = b["input_origin"], b["whole_current_carrier_custody"], b["child295_intake"]
    artifact = spec["parent"]["artifact"]
    require(origin["kind"] == "ROOT_VERIFIED_CHILD_CARRIER"
            and origin["artifact_id"] == artifact["id"]
            and isinstance(origin["record_git_blob"], str)
            and re.fullmatch("[0-9a-f]{40}", origin["record_git_blob"]),
            "Missing reviewed whole child295 input authority")
    expected_inputs = tmp / spec["paths"]["input_directory"]
    expected_evidence = tmp / spec["paths"]["whole_output_work"] / "evidence"
    require(b["input_root"] == str(expected_inputs)
            and custody["root"] == str(expected_evidence)
            and custody["relative_path"] == spec["paths"]["archive_relative_to_evidence"]
            and custody["artifact_id"] == artifact["id"]
            and custody["bytes"] == artifact["bytes"] and custody["sha256"] == artifact["sha256"],
            "Bound whole original295 or exact owned path differs")
    require(artifact["id"] != scope["current291"]["forbidden_new_intake_artifact_id"]
            and child["enabled"] is True and child["artifact_id"] == artifact["id"]
            and child["authority_spec_git_blob"] == SPEC_GIT
            and child["original295_request_budget"] == 1
            and child["original291_request_budget"] == 0
            and child["retained_products"] == 322 and child["retained_descriptor_keys"] == 46
            and child["whole_current_ledger_bytes"] == 16516
            and child["root_input_review"] == b["root_input_review"],
            "Root has not bound this exact sole295 intake and whole preservation scope")
    return b

def retain_static_inputs(g, gate, spec, workspace):
    require(len(spec["static_inputs"]) == 23, "The fixed standalone static input partition changed")
    for row in spec["static_inputs"]:
        raw = g.read_pinned(workspace, row["repo_path"], row["record"],
                            gate.limits["small_input_bytes"], gate.protected_inputs)
        target = gate.inputs / g.safe_relative(row["input_path"])
        g.write_new(target, raw, readonly=True)
        gate.protected_inputs[str(target)] = g.file_record(target, row["record"]["bytes"])
    # The current carrier supplies the other15 sources,15 objects, historical4 raw
    # receipts and historical ledger. Its entire current ledger is a separate input.

def exact_scope(spec, scope):
    require(scope["counts"]["new_targets"] == 6 and scope["counts"]["new_endpoints"] == 8
            and scope["counts"]["new_arguments"] == 110
            and scope["counts"]["infrastructure_modules"] == 4
            and scope["counts"]["reused_accepted_objects"] == 15,
            "The original18 fixed mathematical/native scope changed")
    require(scope["limits"]["overall_wall_seconds"] == spec["limits"]["overall_wall_seconds"] == 1800
            and scope["limits"]["overall_cpu_seconds"] == spec["limits"]["overall_cpu_seconds"] == 1800
            and scope["limits"]["virtual_memory_bytes"] == spec["limits"]["virtual_memory_bytes"] ==
                8 * 1024 ** 3
            and scope["limits"]["threads"] == spec["limits"]["threads"] == 1
            and scope["limits"]["default_stack_unchanged"] is True,
            "The shared resource envelope changed")
    require(spec["parent"]["artifact"]["id"] == 17936872470
            and spec["standalone"]["selected_child_supplier_mode"] ==
                "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES",
            "The exact current carrier or infrastructure mode differs")
    require(all(value is None for value in spec["future"].values()),
            "Immutable source spec must not invent future runtime authority")

def acceptance_payload(g, gate, spec, carrier, authority, native):
    carrier.require_live(authority)
    require(native["status"] == "SIX_NEW_STANDALONE_MODULES_EIGHT_FULL_ENDPOINTS_ACCEPTED"
            and native["new_module_count"] == native["new_same_object_replays"] == 6
            and native["new_full_endpoint_count"] == 8
            and native["new_explicit_caller_arguments"] == 110
            and native["retained_accepted_objects"] == 15
            and native["retained_accepted_object_recompilations"] ==
                native["retained_accepted_object_replays"] == 0
            and native["infrastructure_source_compilations"] == 4
            and native["infrastructure_mathematical_endpoint_credit"] ==
                native["infrastructure_official_replays"] == 0,
            "The original18 standalone result changed its exact native/infrastructure scope")
    require(set(gate.compiler_records) == {"before-acquisition", "before-native", "after-native"},
            "The child wrapper did not preserve all three strict compiler observations")
    require(carrier.receipt["original295_acquisitions"] == 1
            and carrier.receipt["original291_acquisitions"] == 0,
            "The one current-parent request accounting differs")
    native_path = gate.evidence / "acceptance.json"
    native_record = g.file_record(native_path, gate.limits["small_input_bytes"])
    current_ledger_path = gate.inputs / g.safe_relative(
        spec["raw_members"]["ledger"]["input_path"])
    current_ledger_record = g.file_record(current_ledger_path, spec["current_ledger"]["record"]["bytes"])
    require(gate.protected_inputs[str(current_ledger_path)] == current_ledger_record,
            "The complete genuine current ledger changed during standalone work")
    gate.remaining()
    return {
        "schema": "p196-original18-child295-scoped-acceptance-v1",
        "status": "SIX_NEW_STANDALONE_MODULES_EIGHT_FULL_ENDPOINTS_WITH_WHOLE295_PRESERVED",
        "source_commit": gate.binding["source_commit"], "base_commit": gate.binding["base_commit"],
        "run_id": gate.binding["run_id"], "job_id": gate.binding["job_id"], "attempt": 1,
        "parent_source_commit": spec["parent"]["source_commit"],
        "parent_run_id": spec["parent"]["run_id"], "parent_job_id": spec["parent"]["job_id"],
        "parent_independent_acceptance": spec["parent"]["independent_acceptance"],
        "whole_original295": carrier.archive_record,
        "all_nested_originals_retained_inside_whole295": True,
        "retained_current_module_descriptors": 46, "retained_current_products": 322,
        "all322_product_records": spec["all322_product_records"],
        "all46_module_keys": spec["all46_module_keys"],
        "current_genuine_ledger": current_ledger_record,
        "current_genuine_ledger_raw_bytes_unchanged": True,
        "whole_parent_ledger_plus_actual9_only_validated": True,
        "historical291_ledger_is_separate_input_authority": spec["current_ledger"]["parent_record"],
        "foundation_descriptor_present": True, "foundation_genuine_ledger_entry_absent": True,
        "selected_existing_dependency_objects": 15,
        "existing46_object_recompilations": 0, "existing46_object_replays": 0,
        "new_standalone_modules": 6, "new_same_object_replays": 6,
        "new_full_endpoints": 8, "new_explicit_arguments": 110,
        "infrastructure_source_regenerations": 4, "infrastructure_full_interfaces": 39,
        "infrastructure_interface_arguments": 199,
        "infrastructure_new_mathematical_credit": 0,
        "standalone_native_receipt": native_record,
        "new_objects": native["new_modules"], "infrastructure_objects": native["infrastructure_modules"],
        "canonical_ledger_entries_added": 0, "trace_synthesized": False,
        "canonical_verifier_invoked": False, "compiler_observations": gate.compiler_records,
        "original295_request_attempts": 1, "original291_requests": 0,
        "old_original_provider_requests": 0, "historical_semantic_controller_calls": 0,
        "shared_wall_limit_seconds": 1800, "shared_cpu_limit_seconds": 1800,
        "intake_wall_limit_seconds": 300, "virtual_memory_bytes": 8 * 1024 ** 3,
        "threads": 1, "default_stack_unchanged": True,
        "aggregate_wall_seconds": time.monotonic() - gate.started,
    }

def main():
    started = time.monotonic()
    require(sys.argv[1:] == ["run-bound"], "Use only the reviewed Root-bound child295 entry")
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    require(HERE.is_relative_to(workspace), "Child component is outside the exact checkout")
    spec_path = HERE / "original295-spec.json"
    spec_raw = small_file(spec_path, 1024 * 1024)
    require(identity(spec_raw)["computed_git_blob"] == SPEC_GIT, "Immutable child295 spec changed")
    spec = json.loads(spec_raw.decode("utf-8", errors="strict"))
    require(spec["schema"] == "p196-original18-accepted295-child-intake-v1"
            and spec["repository"] == REPOSITORY, "Wrong child295 source contract")
    # This guard precedes ALL provider access and ALL native processes.
    require(spec["source_activation_blockers"] == [],
            "The shared source is known to fail; its exact reviewed amendment is required")
    standalone_dir = workspace / Path(spec["standalone"]["publication_directory"])
    g, component_raw = load_module(
        standalone_dir / spec["standalone"]["controller"]["filename"],
        spec["standalone"]["controller"], "original18_exact_standalone")
    scope, scope_raw = g.load_scope()
    g.require_identity(g.byte_identity(scope_raw), spec["standalone"]["scope"],
                       "exact amended standalone scope")
    exact_scope(spec, scope)
    binding_path = HERE / "run-binding.json"
    binding_raw = small_file(binding_path, 65536)
    binding = check_binding(g, scope, binding_raw, spec, tmp)
    authority_path = HERE / "child295_intake.py"
    authority_raw = small_file(authority_path, 128 * 1024)
    authority_pin = identity(authority_raw)
    require(authority_pin["computed_git_blob"] == AUTHORITY_GIT, "Exact child295 authority changed")
    a, authority_raw = load_module(authority_path, authority_pin, "original18_child295_authority")
    inputs = tmp / spec["paths"]["input_directory"]
    require(not inputs.exists() and not inputs.is_symlink(), "Owned child input view already exists")
    inputs.mkdir(mode=0o700)
    gate = g.StandaloneGate(scope, scope_raw, binding, binding_raw)
    gate.started = started
    require(gate.work == tmp / spec["paths"]["whole_output_work"],
            "The inherited standalone output path differs")
    resource.setrlimit(resource.RLIMIT_AS, (spec["limits"]["virtual_memory_bytes"],
                                          spec["limits"]["virtual_memory_bytes"]))
    for path, raw in ((spec_path, spec_raw), (binding_path, binding_raw),
                      (authority_path, authority_raw),
                      (standalone_dir / spec["standalone"]["controller"]["filename"], component_raw),
                      (standalone_dir / spec["standalone"]["scope"]["filename"], scope_raw)):
        rec = g.file_record(path, len(raw))
        g.require_identity(rec, identity(raw), "complete child source context")
        gate.protected_inputs[str(path)] = rec
    g.write_new(gate.evidence / "child295-spec.original.json", spec_raw)
    carrier = None
    failure = None
    receipt_closed = False
    previous = {sig: signal.getsignal(sig) for sig in (signal.SIGINT, signal.SIGTERM)}
    def interrupted(signum, frame):
        raise RuntimeError("Child295 wrapper interrupted by signal " + str(signum))
    for sig in previous:
        signal.signal(sig, interrupted)
    try:
        retain_static_inputs(g, gate, spec, workspace)
        gate.remaining()
        gate.runtime_records, runtime_raw, runtime_record = g.runtime_inventory(scope, gate.runtime, True)
        g.write_new(gate.evidence / "runtime-manifest.before-intake.original.json", runtime_raw)
        gate.remaining()
        gate.compiler_observation("before-acquisition")
        carrier = a.Carrier295(g, gate, spec)
        authority = carrier.prepare_authority()
        carrier.require_live(authority)
        gate.protected_unchanged()
        native = gate.run()
        g.require_identity(gate.carrier_record, spec["parent"]["artifact"], "whole295 native protection")
        carrier.require_live(authority)
        gate.close_receipt(None)
        receipt_closed = True
        carrier.close(None)
        payload = acceptance_payload(g, gate, spec, carrier, authority, native)
        gate.remaining()
        g.write_json(gate.evidence / "child295-acceptance.json", payload)
        print("ORIGINAL18_CHILD295_ACCEPTANCE " + json.dumps({
            "status": payload["status"], "source_commit": payload["source_commit"],
            "new_modules": 6, "full_endpoints": 8, "explicit_arguments": 110,
            "current_products_preserved": 322, "current_ledger_bytes": 16516,
            "original295_requests": 1, "original291_requests": 0,
            "infrastructure_mathematical_credit": 0,
            "receipt": g.file_record(gate.evidence / "child295-acceptance.json",
                                     gate.limits["small_input_bytes"])}), flush=True)
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        for sig in previous:
            signal.signal(sig, signal.SIG_IGN)
        if failure is not None:
            if not receipt_closed:
                try:
                    gate.close_receipt(failure)
                except BaseException as error:
                    failure["attempt_receipt_error"] = {"type": type(error).__name__, "message": str(error)}
            if carrier is not None:
                try:
                    carrier.close(failure)
                except BaseException as error:
                    failure["intake_close_error"] = {"type": type(error).__name__, "message": str(error)}
            g.write_json(gate.evidence / "child295-failure.json", {
                "schema": "p196-original18-child295-failure-v1",
                "status": "FAILED_NO_CURRENT_ACCEPTANCE", "failure": failure,
                "source_commit": binding["source_commit"], "run_id": binding["run_id"],
                "last_started_native_stage": gate.current_stage,
                "request_count_known": True,
                "original295_request_attempts": 0 if carrier is None else
                    carrier.receipt["archive_endpoint_request_attempts"],
                "original291_requests": 0,
                "acquired_bytes_already_inside_retained_evidence": True,
                "inner_native_receipt_alone_is_not_whole_child_acceptance": True})
        for sig, handler in previous.items():
            signal.signal(sig, handler)
    if failure is not None:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
