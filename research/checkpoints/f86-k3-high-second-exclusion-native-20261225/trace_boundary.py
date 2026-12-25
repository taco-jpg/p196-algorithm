#!/usr/bin/env python3
"""INACTIVE two-trace boundary normalizer.
The enclosing reviewed controller must authenticate this module and both reused
helpers before import. Inputs are already restored; this module has no provider,
extractor, subprocess, proof execution, or ledger-writing entry point.
"""
import hashlib
import json
import os
import stat
from pathlib import Path

import restore_imports as original
import future_imports as future

TOOLCHAIN = "leanprover/lean4:v4.19.0"
CUSTODY_SHA256 = "e6e4f86b929e3a48631968398ee8c4b8a13bad8b7ae34c63f6d59bfbcb703a27"
CUSTODY_BYTES = 336823
INTERFACE_SHA256 = "e4782f108cdc56b50abbff967a8785e65f904edaa8d263ccc1de266e3b8de25f"
CURRENT212_SHA256 = "fb16a83d79ac259a81db730c677bbee948320f3fb34a5ebdb16b82df59dc9ef5"
BOUNDARY_FIELDS = {
    "source_path", "source_sha256", "object_path", "object_sha256",
    "trace_path", "trace_sha256", "accepted_key",
}
SHARED_NAMES = (
    "P196.Foundations.LychrelDigitSums",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
)
SCALAR_NAME = "P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement"
HELPERS = (
    ("restore_imports.py", original,
     "0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802", 35017),
    ("future_imports.py", future,
     "3a9e1b4aa5e8dcc659fb6e16495ee1e9f1cf096a85209ab377328bf17caa1c81", 40737),
)
RAW_AUTHORITY_NAMES = (
    "acceptance.json", "original-kernel-replay-ok.json",
    "actual-kernel-replay-ok.json", "publication-result.json",
    "official-checker-identity.json", "native-lean-version.log",
)


def need(condition, message):
    if not condition:
        raise RuntimeError("SharedTrace2: " + message)


def checked_file(path, sha256, size=None, mode=None):
    need(isinstance(path, (str, Path)), "Missing physical file path")
    path = original.clean_root(path)
    original.regular(path)
    need(path.resolve(strict=True) == path, "Noncanonical physical file")
    need(isinstance(sha256, str) and original.SHA256.fullmatch(sha256),
         "Missing exact file digest")
    st = path.stat()
    need(original.digest(path) == sha256, "Physical file hash differs: " + str(path))
    if size is not None:
        need(type(size) is int and size >= 0 and st.st_size == size,
             "Physical file size differs: " + str(path))
    if mode is not None:
        need(stat.S_IMODE(st.st_mode) == mode, "Physical file mode differs: " + str(path))
    return path


def physical_record(path, sha256):
    st = path.stat()
    return {"path": str(path), "sha256": sha256, "bytes": st.st_size,
            "mode": stat.S_IMODE(st.st_mode)}


def mapping_digest(value):
    raw = json.dumps(value, sort_keys=True, separators=(",", ":"),
                     ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def helper_bindings(packet, pins):
    need(future.original is original, "Future27 uses a different original helper")
    records = []
    for name, module, sha, size in HELPERS:
        need(pins["files"].get(name) == sha, "Reused helper pin differs")
        path = checked_file(module.__file__, sha, size)
        need(path == original.clean_root(packet / name),
             "Reused helper is not the pinned sibling module")
        records.append(physical_record(path, sha))
    own_sha = pins["files"].get("trace_boundary.py")
    own = checked_file(__file__, own_sha)
    need(own == original.clean_root(packet / "trace_boundary.py"),
         "Normalizer is not the pinned sibling module")
    records.append(physical_record(own, own_sha))
    return records


def authority_record(packet, pins, spec, sha256, size):
    need(isinstance(spec, dict) and spec.get("sha256") == sha256
         and spec.get("bytes") == size, "Exact authority descriptor differs")
    value = future.packet_record(packet, pins, spec)
    path = checked_file(packet / original.relative(spec["file"]), sha256, size)
    return value, path


def input_identity(row):
    old = row.get("original_acceptance")
    if old is not None:
        trace_sha, key = old["trace_sha256"], old["replay_key"]
    else:
        trace = row.get("trace")
        trace_sha = None if trace is None else trace["sha256"]
        key = row.get("replay_key")
    return {
        "source_sha256": row["source"]["sha256"],
        "source_bytes": row["source"]["bytes"],
        "object_sha256": row["object"]["sha256"],
        "object_bytes": row["object"]["bytes"],
        "trace_sha256": trace_sha, "accepted_key": key,
    }


def original_member(root, members, record):
    name = original.relative(record["path"])
    expected = members.get(name)
    need(isinstance(expected, dict)
         and all(record[k] == expected[k] for k in ("bytes", "sha256", "mode")),
         "Physical35 record differs from the original archive inventory")
    need(record.get("original652_manifest_bound") is True,
         "Selected member is not bound to the original652 manifest")
    path = future.bounded_file(root, dict(expected, file=name))
    return path, expected


def original_key(obj, trace):
    key = hashlib.sha256(TOOLCHAIN.encode())
    for path in (obj, trace):
        with path.open("rb") as stream:
            for block in iter(lambda: stream.read(1048576), b""):
                key.update(block)
    return key.hexdigest()

def expected_union(current212, manifest, resolution):
    need(current212.get("status") == "UNCHANGED_ORIGINAL_IMPORT_METADATA"
         and current212.get("count") == 212 and current212.get("new_acceptance") is False
         and current212.get("original_manifest_sha256") ==
             "3fa0b3a311c0e4754746914e6cc3834ceefff5d9f3f7d20e6965bcaf4fad1403"
         and current212.get("original_additional_manifest_sha256") ==
             "7ecb2db75f47edac05f0623288b16edc3d20290311d834476e91edc143a2ab2e",
         "Original212 metadata authority differs")
    expected = {}
    for row in current212["imports"]:
        name = row["module"]
        original.module_path(name, ".olean")
        need(name not in expected, "Duplicate original212 module")
        expected[name] = input_identity(row)
    need(len(expected) == 212 and SCALAR_NAME not in expected,
         "Original212 membership differs")
    expected[SCALAR_NAME] = {
        "source_sha256": "f3e4bfdda1f655c11ac794db5528fe3f875978418d63eab1295ab2154b2822d4",
        "source_bytes": 10050,
        "object_sha256": "8762559a9ab0e1d98eeda03b7052043f2ec280a86bd7c2d46c572b2dadfc46e5",
        "object_bytes": 1375184, "trace_sha256": None, "accepted_key": None,
    }
    additions = manifest["known_residual_imports"] + resolution["modules"]
    need(len(additions) == 27, "Future27 additions differ")
    for row in additions:
        name = row["module"]
        original.module_path(name, ".olean")
        need(name not in expected, "Future27 collides with an existing module")
        expected[name] = input_identity(row)
    need(len(expected) == 240, "Exact240 input membership differs")
    return expected, additions


def validate_boundaries(existing, expected, shared, frozen, modes):
    need(isinstance(existing, dict) and set(existing) == set(expected),
         "All240 actual normalized boundaries are required")
    observed = {}
    missing_trace_paths = []
    for name in sorted(existing):
        row, spec = existing[name], expected[name]
        need(isinstance(row, dict) and set(row) == BOUNDARY_FIELDS,
             "Seven-field boundary shape differs: " + name)
        records = {}
        for kind in ("source", "object"):
            need(row[kind + "_sha256"] == spec[kind + "_sha256"],
                 "Existing source/object identity differs: " + name)
            path = checked_file(row[kind + "_path"], spec[kind + "_sha256"],
                                spec[kind + "_bytes"], 0o444)
            frozen[str(path)] = spec[kind + "_sha256"]
            modes[str(path)] = 0o444
            records[kind] = physical_record(path, spec[kind + "_sha256"])
        need(row["trace_sha256"] == spec["trace_sha256"]
             and row["accepted_key"] == spec["accepted_key"],
             "Existing original trace/key metadata differs: " + name)
        if name in shared:
            # Raw0644 or an already normalized trace is checked against the exact
            # original35 member below. Only these two trace paths may change.
            records["trace_normalization_pending"] = True
        elif row["trace_path"] is None:
            if row["trace_sha256"] is not None:
                missing_trace_paths.append(name)
            records["trace_path"] = None
        else:
            need(row["trace_sha256"] is not None, "Trace path without an original hash")
            path = checked_file(row["trace_path"], row["trace_sha256"], mode=0o444)
            frozen[str(path)] = row["trace_sha256"]
            modes[str(path)] = 0o444
            records["trace"] = physical_record(path, row["trace_sha256"])
        if row["trace_sha256"] is None:
            need(row["trace_path"] is None, "Synthetic trace for original null state")
        records["accepted_key"] = row["accepted_key"]
        observed[name] = records
    return observed, missing_trace_paths


def check_future_rows(future_state, future_receipt, additions, existing, expected):
    need(future_receipt.get("schema") == "p196-k3-future27-intake-v1"
         and future_receipt.get("status") == "passed"
         and future_receipt.get("old_native_processes") == 0
         and future_receipt.get("new_ledger_keys") == 0
         and future_receipt.get("ledger_merged") is False
         and future_receipt.get("original24") == 24
         and future_receipt.get("resolved_prerequisite3") == 3
         and future_receipt.get("snapshot") == future_state["snapshot"]
         and future_receipt.get("inputs_sha256") == future_state["inputs_sha256"]
         and [r["module"] for r in future_receipt["modules"]] ==
             [r["module"] for r in additions],
         "Genuine completed Future27 receipt differs")
    root, evidence = Path(future_state["root"]), Path(future_state["evidence"])
    for source_row, actual in zip(additions, future_receipt["modules"]):
        name = source_row["module"]
        row = existing[name]
        need(actual["source_path"] == row["source_path"] ==
                 str(evidence / original.module_path(name, ".lean"))
             and actual["object_path"] == row["object_path"] ==
                 str(root / original.module_path(name, ".olean"))
             and actual["source_sha256"] == expected[name]["source_sha256"]
             and actual["object_sha256"] == expected[name]["object_sha256"]
             and actual["original_trace"] == source_row.get("trace")
             and actual["original_replay_key"] == expected[name]["accepted_key"],
             "Actual Future27 boundary differs: " + name)
        trace = source_row.get("trace")
        if trace is None:
            need(row["trace_path"] is None and row["trace_sha256"] is None,
                 "Bare Future27 input acquired a trace")
        else:
            path = evidence / "original-traces" / (name + ".trace")
            need(row["trace_path"] == str(path)
                 and future_receipt["frozen_files"].get(str(path)) == trace["sha256"],
                 "Future27 trace path is not the genuine preserved copy")
            checked_file(path, trace["sha256"], trace["bytes"], 0o444)


def safe_output_roots(packet, future_state, raw_root, evidence_root, existing):
    need(isinstance(future_state, dict)
         and set(future_state) == {"root", "evidence", "snapshot", "inputs_sha256"},
         "Expected the exact completed Future27 return value")
    roots = [packet, raw_root]
    for key in ("root", "evidence"):
        path = original.clean_root(future_state[key])
        need(str(path) == future_state[key] and path.is_dir()
             and path.resolve(strict=True) == path, "Future27 root is not canonical")
        roots.append(path)
    need(not evidence_root.exists() and not evidence_root.is_symlink(),
         "Trace evidence root must be fresh")
    protected = list(roots)
    need(isinstance(existing, dict) and len(existing) == 240,
         "Exactly240 existing boundaries are required")
    for row in existing.values():
        need(isinstance(row, dict) and set(row) == BOUNDARY_FIELDS,
             "Invalid normalized boundary before output creation")
        for key in ("source_path", "object_path", "trace_path"):
            if row[key] is not None:
                protected.append(original.clean_root(row[key]))
    need(not any(path == evidence_root or path in evidence_root.parents
                 or evidence_root in path.parents for path in protected),
         "Fresh trace output overlaps an authority or existing input")
    return roots

def normalize_shared_traces(packet, pins, future_state, existing, evidence_root):
    """Return a new240 mapping; only the two shared trace_path fields change.

    The exact Future27 bind is rechecked read-only. Every existing source/object
    is physically checked against known212 + accepted Scalar + resolved27.
    Other trace paths are preserved, including unavailable historical paths;
    this function certifies only the two explicitly requested trace copies.
    """
    packet = original.clean_root(packet)
    evidence_root = original.clean_root(evidence_root)
    manifest = future.pinned_json(packet, pins, "FUTURE_INPUTS.json")
    carrier = manifest["original_carrier"]
    raw_root = original.clean_root(os.environ[carrier["local_extracted_env"]])
    need(raw_root.is_dir() and raw_root.resolve(strict=True) == raw_root,
         "The already materialized original35 extraction is absent")
    safe_output_roots(packet, future_state, raw_root, evidence_root, existing)
    original.mkdir(evidence_root)
    receipt = {
        "schema": "p196-shared-original35-trace-normalization-v1",
        "status": "normalizing", "phase": "authority",
        "input_count": 240, "copied_trace_count": 0,
        "old_native_processes": 0, "provider_transfers": 0,
        "extractions": 0, "new_ledger_keys": 0, "ledger_merged": False,
        "new_acceptance": False, "source_object_fields_changed": False,
        "original_modes_changed": False, "copied": [],
    }
    frozen, modes = {}, {}
    before = mapping_digest(existing)
    try:
        helpers = helper_bindings(packet, pins)
        config = pins.get("shared_trace_bridge")
        need(isinstance(config, dict) and set(config) == {"interface", "current212"},
             "Exact shared-trace authority configuration is absent")
        interface, interface_path = authority_record(
            packet, pins, config["interface"], INTERFACE_SHA256, 2459)
        current212, current212_path = authority_record(
            packet, pins, config["current212"], CURRENT212_SHA256, 624506)
        need(interface.get("status") ==
                 "ENCLOSING_NORMALIZATION_INTERFACE_REQUIRED_NOT_AN_ACTUAL_RUNTIME_FAILURE"
             and interface.get("original_helper_sha256") == HELPERS[0][2]
             and interface.get("future_helper_sha256") == HELPERS[1][2]
             and interface.get("custody_sha256") == CUSTODY_SHA256
             and tuple(r["module"] for r in interface["records"]) == SHARED_NAMES,
             "Reviewed trace-boundary interface differs")
        need(manifest["custody"]["sha256"] == CUSTODY_SHA256
             and manifest["custody"]["bytes"] == CUSTODY_BYTES,
             "Pinned original35 custody differs")
        custody = future.packet_record(packet, pins, manifest["custody"])
        custody_path = checked_file(
            packet / original.relative(manifest["custody"]["file"]),
            CUSTODY_SHA256, CUSTODY_BYTES)
        # This unchanged bind rejects inactive/unresolved Future27 specifications.
        plan, graph = future.bind_future_imports(packet, pins, future_state, frozen)
        manifest, resolution = future.require_resolution(packet, pins)
        future_root = original.clean_root(future_state["root"])
        future_evidence = original.clean_root(future_state["evidence"])
        future_receipt_path = future_evidence / "intake.json"
        future_receipt_sha = original.digest(future_receipt_path)
        need(frozen.get(str(future_receipt_path)) == future_receipt_sha,
             "Future27 receipt was not authenticated by the unchanged binder")
        future_receipt = original.parse_json(future_receipt_path.read_bytes())
        need(future_state["inputs_sha256"] == original.digest(packet / "FUTURE_INPUTS.json")
             and len(plan) == len(graph) == 27,
             "Future27 actual return/input binding differs")
        expected, additions = expected_union(current212, manifest, resolution)
        need(set(plan) == {original.module_path(r["module"], ".olean") for r in additions},
             "Future27 object-plan membership differs")
        for name, sha in list(frozen.items()):
            path = checked_file(name, sha)
            need(path != evidence_root and path not in evidence_root.parents
                 and evidence_root not in path.parents,
                 "Fresh trace output overlaps authenticated Future27 evidence")
            modes[str(path)] = stat.S_IMODE(path.stat().st_mode)
        authority_files = helpers + [
            physical_record(interface_path, INTERFACE_SHA256),
            physical_record(current212_path, CURRENT212_SHA256),
            physical_record(custody_path, CUSTODY_SHA256),
            physical_record(packet / "FUTURE_INPUTS.json", future_state["inputs_sha256"]),
        ]
        for row in authority_files:
            frozen[row["path"]] = row["sha256"]
            modes[row["path"]] = row["mode"]
        observed, missing_other_traces = validate_boundaries(
            existing, expected, set(SHARED_NAMES), frozen, modes)
        check_future_rows(future_state, future_receipt, additions, existing, expected)
        records = custody["receipts"]
        members = records["ARCHIVE_MEMBER_BINDINGS.json"]
        physical35 = records["PHYSICAL35_IMPORT_BINDINGS.json"]["records"]
        physical_map = {row["module"]: row for row in physical35}
        need(len(members) == 695 and len(physical_map) == len(physical35) == 35,
             "Original35/695 custody inventory differs")
        runtime = records["ORIGINAL_RUNTIME_EVIDENCE.json"]
        need(runtime["original_compiler_binary_sha256"] is None
             and runtime["original_full_std_inventory"] is None
             and runtime["current_runtime_binary_equality_inferred"] is False
             and runtime["declared_toolchain"] == TOOLCHAIN,
             "Original runtime unknowns or toolchain were relabeled")
        summary = records["CUSTODY_SUMMARY.json"]["archive"]
        need(all(summary[k] == carrier[k] for k in ("artifact_id", "run_id", "bytes", "sha256")),
             "Future27 original carrier differs from physical custody")
        raw_authorities = []
        for name in RAW_AUTHORITY_NAMES:
            spec = members[name]
            path = future.bounded_file(raw_root, dict(spec, file=name))
            need(future_receipt["frozen_files"].get(str(path)) == spec["sha256"],
                 "Raw extraction is not the one authenticated by passed Future27")
            frozen[str(path)] = spec["sha256"]
            modes[str(path)] = spec["mode"]
            raw_authorities.append(physical_record(path, spec["sha256"]))
        acceptance = original.parse_json((raw_root / "acceptance.json").read_bytes())
        need(acceptance.get("status") == "passed"
             and acceptance.get("canonical_active_acceptance") is False
             and acceptance.get("ledger_manually_changed") is False,
             "Original acceptance semantics differ")
        accepted_rows = records["ORIGINAL_ACCEPTANCE_BINDINGS.json"]["records"]
        accepted = {row["module"]: row for row in accepted_rows}
        need(len(accepted) == len(accepted_rows) == 35,
             "Original physical acceptance records differ")
        receipt.update(
            phase="original_shared_traces", helpers=helpers,
            authority_files=authority_files, original_carrier=dict(carrier),
            raw_extraction_root=str(raw_root), raw_authorities=raw_authorities,
            future_return=dict(future_state),
            future_receipt=physical_record(future_receipt_path, future_receipt_sha),
            existing_source_object_observations=observed,
            original_boundary_digest=before,
            other_unmaterialized_trace_paths_preserved=missing_other_traces,
            original_compiler_binary_sha256=None, original_full_std_inventory=None)
        updated = {name: dict(row) for name, row in existing.items()}
        for interface_row in interface["records"]:
            name = interface_row["module"]
            physical = physical_map[name]
            need(physical.get("current212_present") is True
                 and physical.get("original_acceptance_kind") ==
                     "ORIGINAL_LAKE_TRACE_LEDGER_ACCEPTANCE"
                 and physical.get("new_acceptance") is False
                 and physical.get("new_ledger_membership") is False
                 and len(physical["source_records"]) == 1,
                 "Shared physical35 scope differs: " + name)
            source_record = physical["source_records"][0]
            object_record = physical["object"]
            trace_record = physical["trace"]
            expected_row = expected[name]
            need(trace_record["path"] == interface_row["actual_original35_member"]
                 and trace_record["bytes"] == interface_row["bytes"]
                 and trace_record["mode"] == interface_row["original_mode"] == 0o644
                 and trace_record["sha256"] == interface_row["accepted_trace_sha256"] ==
                     existing[name]["trace_sha256"]
                 and physical["original_provider_replay_key"] ==
                     interface_row["accepted_key"] == existing[name]["accepted_key"],
                 "Shared original trace/key contract differs: " + name)
            need(source_record["sha256"] == physical["source_sha256"] ==
                     expected_row["source_sha256"]
                 and source_record["bytes"] == expected_row["source_bytes"]
                 and object_record["sha256"] == expected_row["object_sha256"]
                 and object_record["bytes"] == expected_row["object_bytes"],
                 "Shared original/current source/object identity differs: " + name)
            source, source_member = original_member(raw_root, members, source_record)
            obj, object_member = original_member(raw_root, members, object_record)
            trace, trace_member = original_member(raw_root, members, trace_record)
            need(original.lean_imports(source.read_bytes()) == physical["imports"],
                 "Shared original source imports differ: " + name)
            accepted_row = accepted[name]
            need(accepted_row["source_sha256"] == source_record["sha256"]
                 and accepted_row["object_sha256"] == object_record["sha256"]
                 and accepted_row["trace"] == trace_record
                 and accepted_row["key"] == existing[name]["accepted_key"]
                 and acceptance["reused_import_keys"].get(name) ==
                     existing[name]["accepted_key"],
                 "Original shared acceptance authority differs: " + name)
            computed_key = original_key(obj, trace)
            need(computed_key == existing[name]["accepted_key"],
                 "Original object/trace replay key differs: " + name)
            for path, member in ((source, source_member), (obj, object_member),
                                 (trace, trace_member)):
                frozen[str(path)] = member["sha256"]
                modes[str(path)] = member["mode"]
            old_trace_path = existing[name]["trace_path"]
            old_trace_observation = None
            if old_trace_path is not None:
                old_path = original.clean_root(old_trace_path)
                old_mode = 0o644 if old_path == trace else 0o444
                checked_file(old_path, trace_record["sha256"],
                             trace_record["bytes"], old_mode)
                frozen[str(old_path)] = trace_record["sha256"]
                modes[str(old_path)] = old_mode
                old_trace_observation = physical_record(old_path, trace_record["sha256"])
            destination = evidence_root / "traces" / original.module_path(name, ".trace")
            receipt["phase"] = "copying:" + name
            receipt.setdefault("attempted_destinations", []).append(str(destination))
            original.copy_exact(trace, destination, trace_record["sha256"],
                                trace_record["bytes"])
            checked_file(destination, trace_record["sha256"], trace_record["bytes"], 0o444)
            future.bounded_file(raw_root, dict(trace_member, file=trace_record["path"]))
            need(not destination.samefile(trace), "Trace normalization aliased original bytes")
            frozen[str(destination)] = trace_record["sha256"]
            modes[str(destination)] = 0o444
            updated[name]["trace_path"] = str(destination)
            receipt["copied"].append({
                "module": name,
                "source": physical_record(source, source_record["sha256"]),
                "object": physical_record(obj, object_record["sha256"]),
                "original_trace": physical_record(trace, trace_record["sha256"]),
                "normalized_trace": physical_record(destination, trace_record["sha256"]),
                "prior_trace_observation": old_trace_observation,
                "original_accepted_key": existing[name]["accepted_key"],
                "recomputed_original_key": computed_key,
                "new_key_created": False,
                "original_boundary": dict(existing[name]),
                "normalized_boundary": dict(updated[name]),
            })
            receipt["copied_trace_count"] = len(receipt["copied"])
        need(tuple(row["module"] for row in receipt["copied"]) == SHARED_NAMES
             and receipt["copied_trace_count"] == 2,
             "Expected exactly the two selected trace copies")
        need(mapping_digest(existing) == before, "Caller boundary mapping was mutated")
        for name in existing:
            if name in SHARED_NAMES:
                need(all(updated[name][key] == existing[name][key]
                         for key in BOUNDARY_FIELDS if key != "trace_path"),
                     "Normalizer changed a non-path boundary field")
            else:
                need(updated[name] == existing[name], "Unrelated boundary changed")
        need(set(frozen) == set(modes), "Frozen file/mode inventories differ")
        for path, sha in frozen.items():
            checked_file(path, sha, mode=modes[path])
        receipt.update(
            status="passed", phase="complete",
            normalized_boundary_digest=mapping_digest(updated),
            frozen_files=dict(frozen), frozen_modes=dict(modes),
            preserved_original_key_count=2,
            actual_normalization_run=True,
        )
        receipt_path = evidence_root / "intake.json"
        original.write_json(receipt_path, receipt)
        receipt_path.chmod(0o444)
        receipt_sha = original.digest(receipt_path)
        frozen[str(receipt_path)] = receipt_sha
        modes[str(receipt_path)] = 0o444
        return {
            "root": str(evidence_root),
            "receipt_path": str(receipt_path),
            "receipt_sha256": receipt_sha,
            "boundaries": updated,
            "frozen_files": frozen,
            "frozen_modes": modes,
            "original_boundary_digest": before,
            "normalized_boundary_digest": receipt["normalized_boundary_digest"],
        }
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error),
                       actual_normalization_run=True, partial_outputs=[],
                       verified_files_before_failure=dict(frozen),
                       verified_modes_before_failure=dict(modes))
        for name in receipt.get("attempted_destinations", []):
            path = Path(name)
            if path.exists() and not path.is_symlink() and path.is_file():
                receipt["partial_outputs"].append(physical_record(path, original.digest(path)))
        # Setup errors before the fresh evidence root exists are retained by the
        # enclosing controller's unchanged process capture. No old input is edited.
        original.write_json(evidence_root / "intake.json", receipt)
        raise


def verify_shared_trace_result(result, existing):
    """Read-only pre/postcheck; caller also merges frozen_files into its guard."""
    need(isinstance(result, dict) and set(result) == {
        "root", "receipt_path", "receipt_sha256", "boundaries", "frozen_files",
        "frozen_modes", "original_boundary_digest", "normalized_boundary_digest"},
        "Trace result shape differs")
    root = original.clean_root(result["root"])
    receipt_path = checked_file(result["receipt_path"], result["receipt_sha256"], mode=0o444)
    need(receipt_path == root / "intake.json", "Trace receipt is outside its evidence root")
    receipt = original.parse_json(receipt_path.read_bytes())
    need(receipt.get("schema") == "p196-shared-original35-trace-normalization-v1"
         and receipt.get("status") == "passed" and receipt.get("phase") == "complete"
         and receipt.get("input_count") == 240 and receipt.get("copied_trace_count") == 2
         and receipt.get("preserved_original_key_count") == 2
         and receipt.get("old_native_processes") == 0
         and receipt.get("provider_transfers") == 0 and receipt.get("extractions") == 0
         and receipt.get("new_ledger_keys") == 0 and receipt.get("ledger_merged") is False
         and receipt.get("new_acceptance") is False
         and receipt.get("source_object_fields_changed") is False
         and receipt.get("original_modes_changed") is False
         and receipt.get("actual_normalization_run") is True
         and tuple(row["module"] for row in receipt["copied"]) == SHARED_NAMES,
         "Completed trace-only receipt differs")
    need(isinstance(existing, dict) and len(existing) == 240
         and mapping_digest(existing) == result["original_boundary_digest"] ==
             receipt["original_boundary_digest"],
         "Original boundary mapping changed")
    updated = result["boundaries"]
    need(set(updated) == set(existing)
         and mapping_digest(updated) == result["normalized_boundary_digest"] ==
             receipt["normalized_boundary_digest"],
         "Normalized boundary mapping changed")
    for name in existing:
        need(set(existing[name]) == set(updated[name]) == BOUNDARY_FIELDS,
             "Trace postcheck boundary shape differs")
        if name not in SHARED_NAMES:
            need(updated[name] == existing[name], "Unrelated boundary was changed")
        else:
            need(all(updated[name][key] == existing[name][key]
                     for key in BOUNDARY_FIELDS if key != "trace_path"),
                 "Non-path shared identity was changed")
    for row in receipt["copied"]:
        name = row["module"]
        old, new = row["original_trace"], row["normalized_trace"]
        need(row["original_boundary"] == existing[name]
             and row["normalized_boundary"] == updated[name]
             and row["original_accepted_key"] == row["recomputed_original_key"] ==
                 existing[name]["accepted_key"]
             and row["new_key_created"] is False
             and old["mode"] == 0o644 and new["mode"] == 0o444
             and old["bytes"] == new["bytes"]
             and old["sha256"] == new["sha256"] == existing[name]["trace_sha256"]
             and new["path"] == updated[name]["trace_path"] ==
                 str(root / "traces" / original.module_path(name, ".trace")),
             "Copied trace provenance/path differs")
        checked_file(old["path"], old["sha256"], old["bytes"], 0o644)
        checked_file(new["path"], new["sha256"], new["bytes"], 0o444)
    expected_files = dict(receipt["frozen_files"])
    expected_modes = dict(receipt["frozen_modes"])
    expected_files[str(receipt_path)] = result["receipt_sha256"]
    expected_modes[str(receipt_path)] = 0o444
    need(result["frozen_files"] == expected_files
         and result["frozen_modes"] == expected_modes
         and set(expected_files) == set(expected_modes),
         "Enclosing frozen evidence map differs")
    for path, sha in expected_files.items():
        checked_file(path, sha, mode=expected_modes[path])
    return {
        "status": "passed", "input_count": 240, "copied_trace_count": 2,
        "old_native_processes": 0, "new_ledger_keys": 0,
        "receipt_sha256": result["receipt_sha256"],
        "normalized_boundary_digest": result["normalized_boundary_digest"],
    }
