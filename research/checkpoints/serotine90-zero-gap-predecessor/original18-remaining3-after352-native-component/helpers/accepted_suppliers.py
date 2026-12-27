#!/usr/bin/env python3
"""Restore three already admitted suppliers after the exact original25 validation.

This module has no downloader, subprocess, compiler, replay, or ledger writer.
The two capsule payload pairs are admitted by actual320 in R95; the generic16
object is admitted separately and copied from its published f84bbee member.
"""
import base64
import re


def pin(record):
    return {"bytes": record["bytes"], "sha256": record["sha256"],
            "git_blob": record.get("git_blob", record.get("computed_git_blob",
                                                        record.get("git_blob_sha1")))}


def pins(records):
    return {name: pin(record) for name, record in records.items()}


def read_inputs(g, gate, here, manifest):
    result = {}
    for item in manifest["files"]:
        path = item["path"]
        g.require(path not in result and path.startswith("accepted-inputs/"),
                  "Duplicate or misplaced accepted supplier input")
        expected = item["record"]
        g.require(type(expected["bytes"]) is int and 0 < expected["bytes"] <= 8 * 1024 * 1024,
                  "Accepted supplier input exceeds its fixed cap")
        raw = g.read_pinned(here, path, expected, expected["bytes"], gate.protected_inputs)
        g.write_new(gate.evidence / "accepted-suppliers-originals" / g.safe_relative(path), raw, True)
        result[path] = raw
    return result


def read_json(g, raw, descriptor):
    body = raw[descriptor["path"]]
    g.require_identity(g.byte_identity(body), descriptor, descriptor["path"])
    return g.load_json(body, descriptor["path"])


def validate_actual320(g, gate, manifest, raw):
    spec = manifest["actual320"]
    authority = read_json(g, raw, spec["files"]["root"])
    peer = read_json(g, raw, spec["files"]["peer"])
    receipt = read_json(g, raw, spec["files"]["acceptance"])
    g.require(authority["schema"] == spec["root_schema"]
              and authority["status"] == spec["root_status"]
              and peer["schema"] == spec["peer_schema"]
              and peer["status"] == spec["peer_status"]
              and receipt["schema"] == spec["acceptance_schema"]
              and receipt["status"] == spec["acceptance_status"],
              "Existing actual320 admission status differs")
    for name, expected in spec["execution"].items():
        g.require(authority[name] == expected and receipt[name] == expected
                  and peer["original_execution"][name] == expected,
                  "Existing actual320 execution join differs: " + name)
    g.require(pin(authority["original_acceptance"]) == pin(spec["files"]["acceptance"])
              and authority["original_root317_admission"] ==
                  manifest["base_parent"]["root_admission_record"]["git_blob"]
              and receipt["parent_authority"] == manifest["base_parent"]
              and pin(receipt["parent_acceptance_record"]) ==
                  pin(manifest["base_parent"]["acceptance_record"]),
              "Actual320/base317 authority join differs")
    expected_counts = {"source_compiles": 0, "parent_replays": 0, "object_replays": 2,
                       "full_audit_files": 2, "full_endpoints": 8, "explicit_arguments": 68,
                       "new_mathematical_credit": 0, "provider_requests_by_component": 0}
    g.require(all(type(receipt[name]) is int and receipt[name] == count
                  for name, count in expected_counts.items()),
              "Existing actual320 scope differs")
    g.require(receipt["canonical_keys"] is None and receipt["canonical_ledger_written"] is False
              and receipt["whole_genuine_ledger_changed"] is False
              and receipt["trace_synthesized"] is False
              and authority["source_compiles"] == 0 and authority["parent_replays"] == 0
              and authority["new_mathematical_credit"] == 0
              and authority["canonical_ledger_written"] is False
              and authority["trace_synthesized"] is False,
              "Existing actual320 was relabelled as a new proof or ledger entry")
    g.require(peer["scope"] == {
        "existing_modules": 2, "source_compiles": 0, "object_replays": 2, "full_audits": 2,
        "full_endpoints": 8, "explicit_arguments": 68, "parent_objects": 25,
        "final_objects": 27, "parent_context": 60, "final_context": 68,
        "new_mathematical_credit": 0}, "Existing actual320 independent scope differs")
    g.require(pins(receipt["retained25_objects"]) == manifest["base_parent_objects"]
              and authority["parent25_objects"] == manifest["base_parent_objects"]
              and pins(gate.base_parent_objects) == manifest["base_parent_objects"],
              "Actual320 did not use these exact original25 objects")
    g.require(set(receipt["retained25_objects"]) <= set(receipt["final27_objects"])
              and all(receipt["final27_objects"][name] == old
                      for name, old in receipt["retained25_objects"].items()),
              "Actual320 changed a retained whole object fingerprint")
    g.require(pins(receipt["final27_objects"]) == spec["final27_objects"]
              and authority["final27_objects"] == spec["final27_objects"]
              and pins(receipt["final68_context_records"]) == spec["final68_context"]
              and authority["final68_context"] == spec["final68_context"],
              "Actual320 complete object/context authority differs")
    g.require(all(spec["final68_context"][path] == expected
                  for path, expected in manifest["base_parent_context"].items()),
              "Actual320 retained context byte identity differs")
    stage_records = [{"name": row["name"], "module": row["module"], "kind": row["kind"],
                      "status": row["status"], "record": pin(row["record"])}
                     for row in receipt["stage_records"]]
    g.require(stage_records == spec["successful_stage_records"]
              and [s["kind"] for s in receipt["stage_records"]] == ["replay", "audit", "replay", "audit"]
              and all(s["status"] == "PASS" for s in receipt["stage_records"]),
              "Actual320 original successful replay/audit stages differ")
    g.require(set(receipt["candidate_modules"]) == set(spec["modules"])
              and set(authority["modules"]) == set(spec["modules"]),
              "Wrong actual320 admitted supplier set")
    runtime = gate.scope["runtime"]
    g.require(receipt["runtime_manifest_sha256"] == spec["runtime_manifest_sha256"] ==
                  authority["runtime_manifest_sha256"] == runtime["manifest_sha256"]
              and authority["compiler_sha256"] == spec["compiler_sha256"] ==
                  runtime["lean_sha256"], "Actual320 R95 runtime differs")
    g.require(set(receipt["compiler_observations"]) == {"before-native", "after-native"},
              "Missing original actual320 compiler observations")
    for observation in receipt["compiler_observations"].values():
        g.require(observation["status"] == "EXACT_VERSION_PASSED"
                  and observation["version"] == runtime["expected_version"]
                  and observation["lean_identity"]["sha256"] == runtime["lean_sha256"]
                  and observation["stderr_used_for_version"] is False,
                  "Original actual320 compiler observation differs")
    for row in manifest["additional_suppliers"]:
        if row["authority"] != "actual320":
            continue
        module = row["module"]
        original, admitted = receipt["candidate_modules"][module], authority["modules"][module]
        g.require(original["status"] == admitted["status"] == row["status"]
                  and original["full_statements"] == admitted["full_statements"] == row["full_statements"]
                  and original["observed_axioms"] == admitted["observed_axioms"] == row["observed_axioms"],
                  "Existing actual320 full-interface admission differs")
        for kind in ("source", "audit", "object", "ilean"):
            g.require(pin(original[kind]) == pin(admitted[kind]) == pin(row[kind]),
                      "Existing actual320 " + kind + " differs: " + module)
        g.require(pin(original["original_capsule"]) == pin(admitted["original_capsule"]) ==
                      pin(row["capsule"])
                  and original["canonical_replay_key"] is None
                  and original["ledger_written"] is False and original["trace"] is None
                  and original["new_mathematical_credit"] == 0,
                  "Existing capsule/current admission provenance differs")
        g.require(receipt["final27_objects"][module] == original["object"]
                  and receipt["final68_context_records"][row["context_object"]] == original["object"]
                  and receipt["final68_context_records"][row["context_ilean"]] == original["ilean"],
                  "Actual320 object/ilean/context join differs")
        g.require(all(set(axioms) <= set(gate.scope["allowed_axioms"])
                      for axioms in original["observed_axioms"].values()),
                  "Existing actual320 supplier reports a disallowed axiom")
    return authority, peer, receipt


def validate_accepted65(g, gate, manifest, raw):
    spec = manifest["accepted65"]
    root = read_json(g, raw, spec["files"]["root"])
    native = read_json(g, raw, spec["files"]["native"])
    intake = read_json(g, raw, spec["files"]["intake"])
    verification = read_json(g, raw, spec["files"]["verification"])
    g.require(root["schema"] == spec["root_schema"] and root["status"] == spec["root_status"]
              and native["schema"] == spec["native_schema"] and native["status"] == "passed"
              and intake["schema"] == spec["intake_schema"] and intake["status"] == "passed"
              and verification["status"] == spec["verification_status"]
              and verification["failed"] == 0
              and verification["root_actual_reproduction_complete_byte_identical"] is True,
              "Accepted65 original admission or receipt differs")
    g.require(root["original_run"] == spec["original_run"]
              and root["original_run"]["aggregate"] == "success"
              and native["source_commit"] == spec["original_run"]["head"]
              and pin(root["native_receipt"]) == pin(spec["files"]["native"])
              and native["intake_sha256"] == spec["files"]["intake"]["sha256"]
              and verification["selected_custody"] == spec["published_commit"],
              "Accepted65 original run or published custody join differs")
    selected = [row for row in root["targets"] if row["module"] == spec["module"]]
    current = [row for row in native["targets"] if row["module"] == spec["module"]]
    supplied = [row for row in manifest["additional_suppliers"] if row["authority"] == "accepted65"]
    g.require(len(selected) == len(current) == len(supplied) == 1,
              "Accepted65 selected module is missing or repeated")
    selected, current, supplied = selected[0], current[0], supplied[0]
    g.require(current["status"] == "passed"
              and current["source_sha256"] == supplied["source"]["sha256"]
              and current["audit_sha256"] == supplied["audit"]["sha256"]
              and current["object_sha256"] == supplied["object"]["sha256"]
              and current["trace_sha256"] is None and current["canonical_replay_key"] is None
              and current["endpoint_axioms"] == selected["endpoint_axioms"] == supplied["observed_axioms"],
              "Accepted65 exact native source/object/full-interface result differs")
    g.require(set(current["endpoint_axioms"]) == {supplied["endpoint"]}
              and all(set(axioms) <= set(gate.scope["allowed_axioms"])
                      for axioms in current["endpoint_axioms"].values()),
              "Accepted65 full16 endpoint or axioms differ")
    for kind in ("source", "audit", "object"):
        g.require(pin(selected[kind]) == pin(supplied[kind])
                  and selected[kind] == supplied["published_" + kind]
                  and selected[kind]["commit"] == spec["published_commit"],
                  "Accepted65 immutable published " + kind + " differs")
    g.require(selected["source_imports"] == supplied["imports"] ==
                  ["P196.Foundations.LychrelDigitSums"],
              "Accepted65 direct dependency set differs")
    stages = [row for row in native["stages"] if row["module"] == spec["module"]]
    g.require(stages == selected["stages"] == spec["historical_native_stages"]
              and [s["stage"] for s in stages] == ["compile", "official_replay", "imported_audit"]
              and all(s["status"] == "passed" and s["returncode"] == 0 for s in stages),
              "Accepted65 original three native stages differ")
    for stage in stages:
        post = stage["postcheck"]
        g.require(post["status"] == "passed" and post["failures"] == []
                  and post["mode_failures"] == []
                  and post["new_object_hashes"][supplied["context_object"]] == supplied["object"]["sha256"]
                  and post["runtime"]["status"] == "passed"
                  and post["runtime"]["manifest_sha256"] == gate.scope["runtime"]["manifest_sha256"],
                  "Accepted65 original stage postcheck differs")
    runtime = gate.scope["runtime"]
    g.require(root["runtime"] == native["runtime"] == spec["runtime"]
              and root["runtime"]["inventory"]["sha256"] == runtime["manifest_sha256"]
              and root["runtime"]["compiler_version"] == runtime["expected_version"]
              and root["runtime"]["compiler_sha256"] == runtime["lean_sha256"]
              and root["runtime"]["checker_source_commit"] == runtime["checker_commit"]
              and root["runtime"]["checker_binary_sha256"] == runtime["checker_sha256"]
              and root["runtime"]["inventory_regular_file_count"] == runtime["regular_file_count"],
              "Accepted65/current R95 runtime compatibility differs")
    foundation = spec["foundation"]
    original_foundation = [row for row in intake["modules"] if row["module"] == foundation["module"]]
    g.require(len(original_foundation) == 1, "Accepted65 original Foundation is missing or repeated")
    original_foundation = original_foundation[0]
    source_path = foundation["module"].replace(".", "/") + ".lean"
    g.require(original_foundation["imports"] == ["Std"]
              and original_foundation["source_bytes"] == foundation["source"]["bytes"]
              and original_foundation["source_sha256"] == foundation["source"]["sha256"]
              and original_foundation["object_bytes"] == foundation["object"]["bytes"]
              and original_foundation["object_sha256"] == foundation["object"]["sha256"]
              and pin(gate.base_parent_objects[foundation["module"]]) == foundation["object"]
              and pin(gate.base_parent_snapshot[source_path]) == foundation["source"]
              and foundation["ilean_present"] is False,
              "Accepted65/current Foundation bytes differ")
    return root, native, intake, verification


def capsule_payloads(g, row, raw):
    capsule = read_json(g, raw, row["capsule"])
    g.require(capsule["schema"] == row["capsule_schema"]
              and capsule["run_id"] == row["capsule_run_id"]
              and capsule["stage_id"] == row["capsule_stage_id"],
              "Original capsule provenance differs")
    entries = capsule["files"]
    g.require([entry["path"] for entry in entries] == row["capsule_exact_members"]
              and len(set(row["capsule_exact_members"])) == len(entries),
              "Complete original capsule membership differs")
    result = {}
    for path, expected in ((row["capsule_object"], row["object"]),
                           (row["capsule_ilean"], row["ilean"])):
        entry = next(entry for entry in entries if entry["path"] == path)
        g.require(entry["encoding"] == "base64"
                  and entry["identity"]["bytes"] == expected["bytes"]
                  and entry["identity"]["sha256"] == expected["sha256"],
                  "Capsule payload descriptor differs")
        encoded = entry["content"]
        g.require(isinstance(encoded, str) and len(encoded) == 4 * ((expected["bytes"] + 2) // 3),
                  "Capsule payload encoding length differs")
        decoded = base64.b64decode(encoded, validate=True)
        g.require(base64.b64encode(decoded).decode("ascii") == encoded,
                  "Capsule payload encoding is not canonical")
        g.require_identity(g.byte_identity(decoded), expected, path)
        result[path] = decoded
    return result


def restore(g, gate, here, manifest, manifest_raw):
    g.require(manifest["schema"] == "p196-original18-six-accepted-suppliers-v1"
              and manifest["status"] == "SOURCE_ONLY_EXACT_EXISTING_ADMISSIONS_NO_CURRENT_NATIVE"
              and manifest["future_current_execution"] is None
              and manifest["base_parent"] == gate.scope["admitted_parent"]
              and manifest["base_parent_context"] == gate.scope["parent_context"],
              "Wrong accepted supplier manifest")
    g.require(len(gate.base_parent_objects) == 25 and len(gate.base_parent_snapshot) == 60
              and pins(gate.base_parent_snapshot) == manifest["base_parent_context"]
              and pins(gate.base_parent_objects) == manifest["base_parent_objects"],
              "The exact25/60 parent must be restored before supplier merge")
    g.write_new(gate.evidence / "accepted-suppliers.original.json", manifest_raw, True)
    raw = read_inputs(g, gate, here, manifest)
    validate_actual320(g, gate, manifest, raw)
    validate_accepted65(g, gate, manifest, raw)
    pending = {}
    module_objects = {}
    provenance = {}
    for row in manifest["additional_suppliers"]:
        module = row["module"]
        g.require(module not in gate.objects and module not in module_objects,
                  "Accepted supplier would replace an existing object")
        source, audit = raw[row["source"]["path"]], raw[row["audit"]["path"]]
        g.require(re.findall(r"(?m)^import (\S+)$", source.decode("utf-8", errors="strict")) == row["imports"],
                  "Accepted supplier source imports differ")
        g.require(all(name in gate.objects or name in module_objects for name in row["imports"]),
                  "Accepted supplier dependency order is incomplete")
        parts = {row["context_source"]: source, row["context_audit"]: audit}
        if row["authority"] == "actual320":
            payloads = capsule_payloads(g, row, raw)
            parts[row["context_object"]] = payloads[row["capsule_object"]]
            parts[row["context_ilean"]] = payloads[row["capsule_ilean"]]
        else:
            g.require(row["authority"] == "accepted65", "Unknown accepted supplier authority")
            parts[row["context_object"]] = raw[row["object_file"]["path"]]
        for relative, body in parts.items():
            g.safe_relative(relative)
            g.require(relative not in gate.base_parent_snapshot and relative not in pending,
                      "Accepted supplier path collision")
            g.require_identity(g.byte_identity(body), manifest["merged_parent_context"][relative], relative)
            pending[relative] = body
        module_objects[module] = row["context_object"]
        provenance[module] = {
            "authority": row["authority"], "object": row["object"],
            "source": row["source"], "audit": row["audit"],
            "original_capsule": row.get("capsule"), "published_commit": row.get("published_commit"),
            "canonical_replay_key": None, "trace": None, "current_compile": False,
            "current_replay": False, "current_audit": False, "new_mathematical_credit": 0}
    g.require(len(pending) == 11 and len(module_objects) == 3
              and set(manifest["merged_parent_context"]) == set(gate.base_parent_snapshot) | set(pending),
              "Merged accepted context must contain exactly60 plus11 existing files")
    for relative, body in pending.items():
        installed = gate.install(relative, body)
        if relative.endswith(".olean"):
            gate.objects[relative[:-6].replace("/", ".")] = installed
        else:
            gate.context_fixed[relative] = installed
    merged = gate.context_snapshot()
    g.require(len(gate.objects) == 28 and len(merged) == 71
              and pins(merged) == manifest["merged_parent_context"]
              and pins(gate.objects) == manifest["merged_parent_objects"]
              and all(merged[p] == old for p, old in gate.base_parent_snapshot.items())
              and all(gate.objects[m] == old for m, old in gate.base_parent_objects.items()),
              "Accepted28/71 merge or original25 preservation failed")
    gate.protected_unchanged(full=True)
    return {"schema": "p196-original18-six-accepted-supplier-merge-v1",
            "status": "EXACT28_ACCEPTED_OBJECTS_AND71_CONTEXT_FILES_RESTORED",
            "base_native317": manifest["base_parent"],
            "actual320_original_admission": manifest["actual320"]["files"]["root"],
            "actual320_independent_review": manifest["actual320"]["files"]["peer"],
            "accepted65_original_admission": manifest["accepted65"]["files"]["root"],
            "accepted65_published_commit": manifest["accepted65"]["published_commit"],
            "supplier_provenance": provenance, "base_parent_context": gate.base_parent_snapshot,
            "base_parent_objects": gate.base_parent_objects, "merged_context": merged,
            "merged_objects": dict(gate.objects), "accepted_source_compiles": 0,
            "accepted_object_replays": 0, "accepted_audit_reruns": 0,
            "canonical_entries_added": 0, "trace_synthesized": False,
            "new_mathematical_credit": 0, "provider_requests": 0,
            "historical_receipt_bytes_preserved": True}
