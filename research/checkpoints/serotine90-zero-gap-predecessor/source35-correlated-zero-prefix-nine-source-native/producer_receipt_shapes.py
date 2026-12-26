#!/usr/bin/env python3
"""Exact historical recovery receipt constructors for comparison only.

This module reads pinned source data; it does not load or execute a historical
semantic controller, authenticate a parent, install products or grant acceptance.
Callers must supply separately authenticated original records and original epochs.
"""
import copy
import hashlib
import importlib.util
from pathlib import Path
import sys

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
INPUTS_BLOB = "8c6d600ce30f54608c1a2b3af48bc13d39bec432"
PRODUCER_CONSTANTS_BLOB = "c870d40938435d18cebd60da59de5ccb1a3f77a4"
_path = _PACKET / "input_primitives.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode("ascii") + b"\0" + _raw).hexdigest() == INPUTS_BLOB
_loader = importlib.util.spec_from_file_location("next9_producer_receipt_primitives", _path)
assert _loader is not None and _loader.loader is not None
c = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(c)
require, record, regular_bytes = c.require, c.record, c.regular_bytes
_producer_raw = regular_bytes(_PACKET, "producer_target_constants.py")
require(c.git_blob(_producer_raw) == PRODUCER_CONSTANTS_BLOB,
        "Exact historical producer constant source changed")
_producer_text = _producer_raw.decode("utf-8", errors="strict")
_marker, _end_marker = "_DATA = json.loads(r'''", "''')"
require(_producer_text.count(_marker) == 1, "Historical data delimiter differs")
_start = _producer_text.index(_marker) + len(_marker)
_end = _producer_text.index(_end_marker, _start)
PRODUCER = c.parse_json(_producer_text[_start:_end].encode("utf-8"),
                        "Exact historical producer data")
for _name in ("APPLICATION_MODULES", "APPLICATION_BLOBS",
              "APPLICATION_EXPLICIT_ARGUMENT_COUNTS", "APPLICATION_PUBLIC_TYPES",
              "APPLICATION_RESULT_TYPES", "APPLICATION_FRESH_PRODUCT_PATHS",
              "APPLICATION_NEW_BUILD_PRODUCT_PATHS", "NATIVE2_RETAINED_KEYS"):
    globals()[_name] = PRODUCER[_name]
AFTER_SCHEMA = "p196-corridor22-final259-preservation-v1"
ACCEPTANCE_SCHEMA = "p196-corridor22-22-first-24-full-acceptance-v1"


def expected_preparation(source_commit, manifest_raw, manifest, authority, intake, raw, install):
    expected_preparation = {
        "schema": "p196-corridor22-preparation-v1",
        "status": "COMPLETE_252_PRODUCT_RESTORATION_WITH_GENUINE279_LEDGER",
        "source_commit": source_commit, "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "accepted_input_compilations": 0,
        "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
        "source_overwrites": 0, "acceptance_claimed": False,
        "original_authority": authority["summary"], "acquisition": intake["acquisition"],
        "protected_sources": intake["protected_sources"],
        "install_records": {name: record(data) for name, data in install.items()},
        "fresh_products_absent": list(APPLICATION_NEW_BUILD_PRODUCT_PATHS),
        "initial_target_products_absent": list(APPLICATION_FRESH_PRODUCT_PATHS),
        "intake": record(raw), "elapsed_seconds": intake["elapsed_seconds"],
    }
    return expected_preparation


def expected_after(source_commit, manifest_raw, manifest, authority, intake_raw, intake,
                   canonical, full_raw, compiler_captures, old_after):
    after = {
        "schema": AFTER_SCHEMA, "status": "ALL252_PROTECTED_PRODUCTS_PRESERVED_FINAL259_VERIFIED",
        "compiler_observations": compiler_captures,
        "source_commit": source_commit, "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "intake": record(intake_raw),
        "original_authority": authority["summary"], "archive": intake["acquisition"]["archive"],
        "complete_parent_archive_present_and_authenticated": True,
        "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "original279_acquisitions": 0, "original285_acquisitions": 1,
        "historical_semantic_controller_calls": 0,
        "separate_capsule_acquisitions": 0,
        "genuine_original279_ledger": record(authority["ledger_raw"]),
        "current_ledger": record(canonical["ledger_raw"]),
        "retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS),
        "foundation_key_present_in_current_ledger": False,
        "new_module_keys": canonical["keys"],
        "prior_compiled_only_module_keys": authority["cache_keys"],
        "prior_compiled_only_trace_records": authority["cache_trace_records"],
        "all252_product_fingerprints_before": intake["installed_dependency_fingerprints"],
        "all252_product_fingerprints_after": old_after,
        "all259_product_fingerprints_after": canonical["final_fingerprints"],
        "protected_sources": intake["protected_sources"],
        "canonical_report": record(canonical["report_raw"]),
        "canonical_log": record(canonical["log_raw"]),
        "full_imported_audits": record(full_raw),
        "unexpected_original_compilations": canonical["unexpected_original_compilations"],
        "observed_new_compilation_modules": canonical["observed_new_compilation_modules"],
        "build_authority": canonical["build_authority"],
        "displayed_build_log_may_be_truncated": True,
        "retained_modules": 15, "retained_products": 105,
        "compiled_only_inputs": 21, "compiled_only_products": 147,
        "protected_products": 252, "final_products": 259,
        "new_builds": 1, "new_first_replays": 22, "full_source_endpoints": 24,
        "full_imported_examples": 24, "explicit_arguments": 382,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "ledger_entries_synthesized": 0, "source_overwrites": 0,
    }
    return after


def expected_acceptance(source_commit, root, manifest_raw, manifest, authority, intake_raw,
                        intake, canonical, full_raw, compiler_captures, after_pin):
    result = {
        "schema": ACCEPTANCE_SCHEMA, "status": "TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED",
        "compiler_observations": compiler_captures,
        "source_commit": source_commit, "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "intake": record(intake_raw), "after": after_pin,
        "canonical_report": record(canonical["report_raw"]), "canonical_log": record(canonical["log_raw"]),
        "full_imported_audits": record(full_raw),
        "target_modules": list(APPLICATION_MODULES), "target_source_blobs": copy.deepcopy(APPLICATION_BLOBS),
        "accepted_module_keys": canonical["keys"], "full_source_endpoints": canonical["audit"],
        "explicit_endpoint_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
        "public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
        "original_authority": authority["summary"],
        "retained_accepted_keys": authority["keys"],
        "prior_compiled_only_module_keys": authority["cache_keys"],
        "prior_compiled_only_trace_records": authority["cache_trace_records"],
        "prior_compile_cache_scope": "21_UNACCEPTED_MODULES_BEFORE_CURRENT22_FIRSTS",
        "genuine_original279_ledger": record(authority["ledger_raw"]),
        "current_ledger": record(canonical["ledger_raw"]),
        "retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS),
        "foundation_key_present_in_current_ledger": False,
        "fresh_product_records": {name: record(regular_bytes(root, name, canonical["final_fingerprints"][name]["bytes"]))
                                  for name in APPLICATION_FRESH_PRODUCT_PATHS},
        "all259_product_fingerprints": canonical["final_fingerprints"],
        "all252_preinstalled_bytes_and_stat_fingerprints_unchanged": True,
        "all259_unchanged_across_full_imported_examples": True,
        "new_builds": 1, "first_same_object_replays": 22,
        "full_source_audits": 24, "full_imported_examples": 24, "explicit_arguments": 382,
        "old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0,
        "archive": intake["acquisition"]["archive"],
        "complete_parent_archive_present_and_authenticated": True,
        "complete_parent_archive_retention_required_in_artifact": True,
        "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "original279_acquisitions": 0, "original285_acquisitions": 1,
        "historical_semantic_controller_calls": 0,
        "separate_capsule_acquisitions": 0,
        "evidence_scope": (
            "One complete original285 carrier retains every original member and its unchanged inner279 "
            "archive. The accepted279 raw source/compiler/FIRST/audit/ledger/product evidence remains "
            "authenticated directly, with no historical semantic-controller execution. All105 accepted "
            "products, including the two unrelated native2 modules, and147 authenticated compiled-only "
            "products from21 unchanged285 sources are installed once with the genuine11937-byte "
            "current279 ledger. No failed285 product is admitted. The21 caches have no prior FIRST "
            "or full-audit acceptance. Their exact objects undergo the current22 FIRST replays. "
            "Only the repaired leaf's seven products are absent after restoration and built now; "
            "all252 preinstalled byte/stat fingerprints remain unchanged through canonical work "
            "and24 full imported statements, with259 final products. The ledger retains every old "
            "entry and adds only22 measured current FIRST keys; Foundation stays absent. Historical "
            "70/105 and285 restoration stat epochs remain original evidence and never replace "
            "current252 measurements. No old provider intake, accepted source compilation, accepted "
            "kernel replay, failed cache admission or synthetic key is permitted."),
        "mathematical_scope": (
            "The frozen22-module Source35 corridor cohort has24 complete public endpoints and382 "
            "explicit arguments. Its35-node mathematical dependency graph imports13 accepted modules; "
            "the two unrelated accepted native2 modules remain custody inputs. Full SAME-row returns, "
            "finite departures, corrected Std proof openings and exact audit headers are unchanged. "
            "No general P196 resolution or occurrence assertion is claimed."),
    }
    return result


if __name__ == "__main__":
    raise RuntimeError("Receipt comparison library only; no parent authority is supplied")
