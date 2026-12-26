#!/usr/bin/env python3
"""Pure next9 manifest construction; no current parent authority is inferred."""
import copy
import re


def expected_manifest(t, restorer_blob, base_commit, helper_blobs, parent_spec):
    if restorer_blob is None:
        if base_commit is not None or parent_spec["status"] != "INACTIVE_UNBOUND_NO_PARENT_ACCEPTANCE":
            raise RuntimeError("Only the explicitly unbound source template may omit its CORE pin")
    elif not isinstance(restorer_blob, str) or re.fullmatch(r"[0-9a-f]{40}", restorer_blob) is None:
        raise RuntimeError("Invalid current CORE pin")
    if base_commit is not None and (not isinstance(base_commit, str) or
                                   re.fullmatch(r"[0-9a-f]{40}", base_commit) is None):
        raise RuntimeError("Invalid current base pin")
    if not isinstance(helper_blobs, dict) or not all(
            isinstance(name, str) and isinstance(pin, str) and
            re.fullmatch(r"[0-9a-f]{40}", pin) is not None
            for name, pin in helper_blobs.items()):
        raise RuntimeError("Invalid exact helper source map")
    return {
        "schema": copy.deepcopy("p196-correlated-zero-prefix9-application-v1"),
        "base_commit": copy.deepcopy(base_commit),
        "restorer_source_git_blob": copy.deepcopy(restorer_blob),
        "packet": copy.deepcopy(t.APPLICATION_PACKET),
        "runtime": copy.deepcopy(t.APPLICATION_RUNTIME),
        "registry_key": copy.deepcopy(t.APPLICATION_PROJECT),
        "registry_path": copy.deepcopy("lean/registry.d/" + t.APPLICATION_PROJECT + ".json"),
        "workflow_path": copy.deepcopy(t.APPLICATION_WORKFLOW),
        "targets": copy.deepcopy(t.APPLICATION_SOURCE_INPUTS),
        "endpoints": copy.deepcopy(t.APPLICATION_AUDITS),
        "imported_audit_inputs": copy.deepcopy(t.APPLICATION_IMPORTED_AUDIT_INPUTS),
        "audit_explicit_argument_counts": copy.deepcopy(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "audit_public_types": copy.deepcopy(t.APPLICATION_PUBLIC_TYPES),
        "audit_result_types": copy.deepcopy(t.APPLICATION_RESULT_TYPES),
        "audit_proof_delimiters": copy.deepcopy(t.APPLICATION_AUDIT_DELIMITERS),
        "source_proof_delimiters": copy.deepcopy(t.APPLICATION_SOURCE_DELIMITERS),
        "source_audit_declarations": copy.deepcopy(t.APPLICATION_SOURCE_AUDITS),
        "allowed_standard_imports": copy.deepcopy(t.APPLICATION_STANDARD_IMPORTS),
        "fresh_module_dependencies": copy.deepcopy(t.APPLICATION_FRESH_DEPENDENCIES),
        "source_graph": copy.deepcopy(t.APPLICATION_SOURCE_GRAPH),
        "compile_closure": copy.deepcopy(t.APPLICATION_COMPILE_CLOSURE),
        "full_support_literals": copy.deepcopy(t.APPLICATION_SUPPORT_LITERALS),
        "expected_new_modules": copy.deepcopy(9),
        "expected_new_builds": copy.deepcopy(9),
        "expected_first_replays": copy.deepcopy(9),
        "expected_full_endpoints": copy.deepcopy(10),
        "expected_explicit_arguments": copy.deepcopy(143),
        "expected_retained_modules": copy.deepcopy(37),
        "expected_retained_products": copy.deepcopy(259),
        "expected_protected_modules": copy.deepcopy(37),
        "expected_protected_products": copy.deepcopy(259),
        "expected_installed_files_including_genuine_ledger": copy.deepcopy(260),
        "expected_fresh_products": copy.deepcopy(63),
        "expected_final_products": copy.deepcopy(322),
        "expected_imported_modules": copy.deepcopy(30),
        "expected_mathematical_source_closure": copy.deepcopy(39),
        "expected_custody_source_graph": copy.deepcopy(46),
        "retained_modules": copy.deepcopy(t.EXPECTED_PARENT_MODULES),
        "retained_accepted_keys": copy.deepcopy(parent_spec["measured_parent_authority"]["accepted_module_keys"]),
        "retained_source_pins": copy.deepcopy(t.EXPECTED_PARENT_SOURCE_PINS),
        "retained_owner_pins": copy.deepcopy(t.EXPECTED_PARENT_OWNER_PINS),
        "retained_product_records": copy.deepcopy(parent_spec["measured_parent_authority"]["accepted_product_records"]),
        "genuine_parent_ledger": copy.deepcopy(parent_spec["raw_members"]["ledger"]["record"]),
        "owner_source_visibility": copy.deepcopy("ALL_OWNER_REGISTERED_CANONICAL_SOURCES_UNCHANGED_AT_IMMEDIATE_BASE"),
        "current_acquisition_carrier": copy.deepcopy(parent_spec["parent"]),
        "retained_inner_custody": copy.deepcopy(parent_spec["retained_inner"]),
        "compiler_observation_contract": copy.deepcopy(parent_spec["expected_receipt_shapes"]["compiler"]),
        "producer_source_contract": copy.deepcopy({"author": parent_spec["expected_producer"]["author_index"], "independent_review": parent_spec["expected_producer"]["independent_source_review"], "schema_handoff": parent_spec["expected_producer"]["schema_handoff"]}),
        "old_original_provider_acquisitions": copy.deepcopy(0),
        "current_parent_acquisitions": copy.deepcopy(1),
        "old_parent_reacquisitions": copy.deepcopy(0),
        "separate_capsule_acquisitions": copy.deepcopy(0),
        "historical_semantic_controller_calls": copy.deepcopy(0),
        "complete_parent_archive_retention_required": copy.deepcopy(True),
        "compiled_cache_admission_allowed": copy.deepcopy(False),
        "foundation_key_must_remain_absent": copy.deepcopy(True),
        "helper_blobs": copy.deepcopy(helper_blobs),
        "protected_control_sha256": copy.deepcopy(t.CONTROL_PINS),
        "protected_control_paths": copy.deepcopy(t.CONTROLS),
        "source_assembly_index": copy.deepcopy(t.SOURCE_ASSEMBLY_INDEX),
        "source_peer_indexes": copy.deepcopy(t.SOURCE_PEER_INDEXES),
        "source_assembly_review_index": copy.deepcopy(t.SOURCE_ASSEMBLY_PEER),
        "source_supplier_overlay": copy.deepcopy(t.SOURCE_SUPPLIER_OVERLAY),
        "canonical_verifier": copy.deepcopy(t.CANONICAL_VERIFIER),
        "source_validator": copy.deepcopy(t.SOURCE_VALIDATOR),
        "resource_limits": copy.deepcopy(t.RESOURCE_LIMITS),
        "ledger_policy": copy.deepcopy("COPY_ENTIRE_SUCCESSFUL_PARENT_RAW;ADD_ONLY_9_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT"),
        "historical_admission_boundary": copy.deepcopy("AUTHENTICATE_WHOLE_SUCCESSFUL_RECOVERY_PARENT;ALL37_ACCEPTED_OBJECTS;NO_HISTORICAL_CONTROLLER_OR_PROOF_EXECUTION"),
        "original_proof_reexecution_allowed": copy.deepcopy(False),
        "current_runtime_authority": copy.deepcopy({"source_commit": None, "run_id": None, "job_id": None, "receipt": None, "keys": None, "ready": False}),
    }
