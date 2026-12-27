"""Inspect fixed, already-published Factored descriptor1 failure copies only.
Prepared source; Root must independently review before its one permitted invocation.
This program never executes Lean, a decoder, a solver, a runtime, or a provider.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

PINS = {
    "receipt.json": {
        "bytes": 1076939,
        "sha256": "d8a216075a5798695f46e1c79aa716acb779bc6e4efda416bd064d2c0004edbd",
        "git_blob": "37a012e0ab04559e047c0e0f58d818504bb4f4f7"
    },
    "compiler.log": {
        "bytes": 2452,
        "sha256": "13031f222ffdbb44d04c96cbd3349a8e9a3c196592aa2dab5c1d29ab8b07135b",
        "git_blob": "63c210bd673402b9f9303be1cbdcdae34696a899"
    },
    "source.snapshot": {
        "bytes": 22962,
        "sha256": "20d4cea884d746b9d0c51fdf5adf6598033cb3710590d3a63444f8cb570b69b3",
        "git_blob": "1f04d62b903c64e8867a25452365318578685440"
    },
    "compile_invocation.json": {
        "bytes": 538129,
        "sha256": "57c43415ecb929a420cd8e53a359c219cdca1efcb1698b31973b4ee221a233ff",
        "git_blob": "4847c1008a5be3fea544a749ddb9d9b0f62024bd"
    },
    "coordinator_failure.json": {
        "bytes": 401,
        "sha256": "aa8fc87002324cf2bd34f2d933b6a12e9c77fdc8ea04a386b031a6fb90e079b5",
        "git_blob": "f7a88f17f7ff837a44b2579cc66f7ab1f46366c7"
    },
    "raw_files_manifest.json": {
        "bytes": 8980,
        "sha256": "a5434d6df52f27aed66b547fb84cfce2aca6c9754c1a5794134a58edba35a414",
        "git_blob": "748e65e21d063b0d30a3faf079fb1de469c66df6"
    },
    "prepared_plan.json": {
        "bytes": 19160,
        "sha256": "ca1206b2835575e89f99b1248e41db0174f132cc4281cbe0f4f7c035dafb58e9",
        "git_blob": "4e6dd7a64c70bac55e3f38d5d4a514b9a440ea35"
    },
    "execution_inputs.json": {
        "bytes": 685180,
        "sha256": "ba17c1d41e7b8edea93f2dad4b51477505a21320f796849728cf78a1a528b9a4",
        "git_blob": "aaf963fb43d9d195e5ead1c0005f9321cf15c320"
    },
    "endpoint_plan.json": {
        "bytes": 4355,
        "sha256": "26283f4f26c84f553f51fc79b54b9cef6ded08603fcf0a5087e403709c4e2c1e",
        "git_blob": "bed00843589e491f7d21095dda2a4e5f4fe91983"
    },
    "import_inventory.json": {
        "bytes": 74489,
        "sha256": "21dd11d461ea297c979abfeff37b35265105bec9512c528875ca3eacfd50c215",
        "git_blob": "80699cc55e49bd508f991a61db33d79631ec39f2"
    },
    "complete_custody_guard.json": {
        "bytes": 1129,
        "sha256": "5cab43dc1c5450254b4e4ded8cb9615b2241541369d1fd34c845673c82ddc1b5",
        "git_blob": "bb619fb6e8cf10ca9212ba9f46a8159ffc0663be"
    },
    "decoded_record_projection.json": {
        "bytes": 8681,
        "sha256": "ef32816b19292d7158f47c27507f5d76464b492d784e18fcac64a453d0eaa03f",
        "git_blob": "8bfe9724d406184bbb647f109297a363b7b0587e"
    }
}
EXPECTED = {
    "actual": {
        "source_commit": "1ae66725aaf4abe99a2eaa3dbf43be895517bd76",
        "source_tree": "b6c44d9babe1328cda49017004297ab51f7e32a6",
        "sole_parent": "2ce0308d6040d098b705b6ec47593f8d22c6237f",
        "run_id": 52030487557,
        "job_id": 160875497648,
        "attempt": 1,
        "event": "push"
    },
    "custody_commit": "93d77f8c7e8812299fcbd5050ca0ca987e3e55fa",
    "module": "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileFactoredNumericCorrespondence",
    "source_path": "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileFactoredNumericCorrespondence.lean",
    "compiler_command": [
        "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-s262144",
        "-DwarningAsError=true",
        "-o",
        "/tmp/p196_profile_factored_numeric_correspondence_lookup_key_meaning_repair3_compile_staging/ProfileFactoredNumericCorrespondence/attempt_0001/module.olean",
        "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileFactoredNumericCorrespondence.lean"
    ],
    "helper_command": [
        "python3",
        "-B",
        "profile_factored_numeric_correspondence/lookup_key_meaning_repair3_compile/harness/compile_new_module.py",
        "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileFactoredNumericCorrespondence",
        "--group",
        "ProfileFactoredNumericCorrespondence",
        "--seconds",
        "60",
        "--stack-kib",
        "262144"
    ],
    "endpoints": [
        "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.FactoredCorrespondence.lookup_key_meaning",
        "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.FactoredCorrespondence.existing_numeric_keys_bound",
        "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.FactoredCorrespondence.signed_clause_iff",
        "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.FactoredCorrespondence.same_witness_factored_numeric_rows"
    ],
    "counts": {
        "imports": 87,
        "closure": 88,
        "prior": 2442,
        "protected": 2443,
        "roles": 23,
        "raw_files": 19,
        "raw_bytes": 4872410
    },
    "markers": [
        "00_before_Key",
        "01_before_lookupKey",
        "02_before_Meaning",
        "03_before_lookup_key_meaning",
        "04_before_nativeKey",
        "05_before_AgreesWithExisting",
        "06_before_existing_numeric_keys_bound",
        "07_before_signedLiteral",
        "08_before_signedClause",
        "09_before_InterpretsClause",
        "10_before_negative_literal_iff",
        "11_before_bool_false_iff",
        "12_before_interpreted_literal_iff",
        "13_before_signed_clause_iff",
        "14_before_Row",
        "15_before_Row_valid",
        "16_before_Row_clause",
        "17_before_implication_clause",
        "18_before_implication2_clause",
        "19_before_reverse_clause",
        "20_before_valid_row_holds",
        "21_before_same_witness_factored_numeric_rows",
        "22_before_axiom_reports",
        "23_complete"
    ],
    "failure_line": 125,
    "failure_column": 28,
    "declared_max_heartbeats": 4000000,
    "reported_max_heartbeats": 200000,
    "wall_seconds": 18.257167925999994,
    "max_rss_kib": 1446816
}
ABSENT = ["restoration_failure", "native_runtime_failed", "compiler_stage_object", "compiled_only_report"]
EXPECTED_AXIOMS = [
    ["propext", "sorryAx", "Quot.sound"],
    ["propext", "Quot.sound"],
    ["propext", "sorryAx", "Quot.sound"],
    ["propext", "sorryAx", "Classical.choice", "Quot.sound"],
]
BASE = "/workspace/scratch/41adaf5a294f"

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def strict_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate saved JSON key: " + key)
        result[key] = value
    return result

def load_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=strict_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Non-finite JSON token")))

def verify_saved_descriptor1_failure(directory):
    checks = []
    def require(name, condition):
        if type(condition) is not bool:
            raise TypeError("Non-Boolean verification condition: " + name)
        checks.append({"id": name, "pass": condition})
        if not condition:
            raise ValueError("Saved failure verification refused: " + name)
    def exact_integer(name, actual, expected):
        require(name, type(actual) is int and actual == expected)

    raws = {}
    for name, pin in PINS.items():
        path = directory / name
        require("regular:" + name, path.is_file() and not path.is_symlink())
        require("size:" + name, path.stat().st_size == pin["bytes"])
        with path.open("rb") as stream:
            raw = stream.read(pin["bytes"] + 1)
        require("complete_identity:" + name, identity(raw) == pin)
        raws[name] = raw
    # Every complete input identity precedes all JSON interpretation.
    values = {name: load_json(raw) for name, raw in raws.items() if name.endswith(".json")}
    receipt = values["receipt.json"]
    invocation = values["compile_invocation.json"]
    failure = values["coordinator_failure.json"]
    manifest = values["raw_files_manifest.json"]
    plan = values["prepared_plan.json"]
    inputs = values["execution_inputs.json"]
    endpoints = values["endpoint_plan.json"]
    inventory = values["import_inventory.json"]
    custody = values["complete_custody_guard.json"]
    projection = values["decoded_record_projection.json"]
    source = raws["source.snapshot"].decode("utf-8")
    log = raws["compiler.log"].decode("utf-8")

    for key in ["source_commit", "run_id", "job_id", "attempt"]:
        expected = EXPECTED["actual"][key]
        require("custody_actual:" + key, type(custody[key]) is type(expected) and custody[key] == expected)
    require("complete_custody_status", custody["status"] == "COMPLETE_SAVED_ORIGINAL_AND_ALL_OWNED_DECODED_RAW_FILES")
    require("permanently_closed", custody["original_and_decoder_permanently_closed"] is True)
    exact_integer("original_requests", custody["original_requests"], 1)
    exact_integer("decoder_invocations", custody["decoder_invocations"], 1)
    exact_integer("archive_requests", custody["archive_requests"], 0)
    exact_integer("custody_before_new_verifier", custody["current_failure_verifier_invocations"], 0)
    require("custody_not_full", custody["full_kernel_acceptance"] is False)
    require("projection_provenance", projection["complete_custody_commit"] == EXPECTED["custody_commit"]
            and projection["decoded_pin"] == custody["decoded"])
    require("projection_status", projection["status"] == "EXACT_COPY_OF_ALL_23_RETAINED_DECODER_RECORDS")
    exact_integer("projection_no_decoder_rerun", projection["decoder_reruns"], 0)
    exact_integer("projection_no_original_request", projection["new_original_requests"], 0)
    require("projection_no_reconstruction", projection["raw_payload_reconstruction"] is False)
    require("projection_original_closed", projection["original_intake_closed"] is True)

    records = projection["records"]
    exact_integer("record_count", projection["record_count"], 23)
    require("all_records_unique", len(records) == 23 and len({row["role"] for row in records}) == 23)
    require("exact_absent_roles", [row["role"] for row in records if row["status"] == "ABSENT_FROM_THIS_EXECUTION"] == ABSENT)
    require("record_statuses", all(row["status"] in ["EXACT_RAW_BYTES", "ABSENT_FROM_THIS_EXECUTION"] for row in records))
    exported = [row for row in records if row["status"] == "EXACT_RAW_BYTES"]
    files = manifest["files"]
    exact_integer("manifest_files_count", manifest["raw_files"], 19)
    require("manifest_unique_files", len(files) == 19 and len({row["role"] for row in files}) == 19)
    require("projection_exact_manifest", [
        {"role": row["role"], "path": row["path"], "bytes": row["bytes"], "sha256": row["sha256"]}
        for row in exported] == [
        {"role": row["role"], "path": row["original_path"], "bytes": row["bytes"], "sha256": row["sha256"]}
        for row in files])
    exact_integer("manifest_total", manifest["total_raw_bytes"], 4872410)
    require("manifest_total_sum", sum(row["bytes"] for row in files) == 4872410)
    for key, expected in [("records", 23), ("frames", 1641), ("original_requests", 1), ("decoder_invocations", 1), ("archive_requests", 0)]:
        exact_integer("manifest:" + key, manifest[key], expected)
    require("manifest_no_proof_acceptance", manifest["proof_acceptance"] is False)
    role_files = {row["role"]: row for row in files}
    for role, name in [
        ("compiler_stage_receipt", "receipt.json"), ("compiler_stage_log", "compiler.log"),
        ("compiler_stage_source_snapshot", "source.snapshot"), ("compile_invocation", "compile_invocation.json"),
        ("coordinator_failure", "coordinator_failure.json")]:
        require("fixed_raw_role:" + role, all(role_files[role][key] == PINS[name][key] for key in ["bytes", "sha256", "git_blob"]))
    require("no_object_or_report_export", "compiler_stage_object" not in role_files and "compiled_only_report" not in role_files)

    require("receipt_schema", receipt["schema"] == "p196-owned-new-module-local-compile-v2")
    require("receipt_module", receipt["module"] == EXPECTED["module"])
    require("receipt_source", receipt["source_sha256"] == PINS["source.snapshot"]["sha256"])
    require("receipt_log", receipt["compiler_log_sha256"] == PINS["compiler.log"]["sha256"])
    require("compiler_error_status", receipt["status"] == "COMPILER_ERROR")
    exact_integer("compiler_returncode", receipt["returncode"], 1)
    require("compiler_command_exact", receipt["command"] == EXPECTED["compiler_command"])
    exact_integer("timeout_seconds", receipt["timeout_seconds"], 60)
    exact_integer("address_space_bytes", receipt["virtual_memory_limit_bytes"], 8589934592)
    require("one_thread_stack_fatal_warnings", receipt["command"][1:4] == ["-j1", "-s262144", "-DwarningAsError=true"])
    require("not_an_official_replay", receipt["official_replay"] is False)
    require("not_an_import_build", receipt["old_import_build"] is False)
    require("wall_time_exact", type(receipt["wall_seconds"]) is float and receipt["wall_seconds"] == EXPECTED["wall_seconds"])
    exact_integer("max_rss_kib", receipt["max_rss_kib"], EXPECTED["max_rss_kib"])
    require("invocation_tuple_source", invocation["source_commit"] == EXPECTED["actual"]["source_commit"])
    require("invocation_source_hash", invocation["source_sha256"] == PINS["source.snapshot"]["sha256"])
    require("invocation_harness", invocation["harness_sha256"] == receipt["harness_sha256"] == plan["harness_sha256"])
    require("exact_helper_command", invocation["command"] == EXPECTED["helper_command"] == plan["compiler_command"])
    exact_integer("exact_one_compile_helper", invocation["compile_helper_invocations"], 1)
    for key in ["old_import_compiles", "old_proof_replays", "official_replays"]:
        exact_integer("invocation_no_old_calls:" + key, invocation[key], 0)

    require("plan_actual_source", plan["source_sha256"] == PINS["source.snapshot"]["sha256"] and plan["source_bytes"] == PINS["source.snapshot"]["bytes"])
    for key, filename in [("execution_inputs_sha256", "execution_inputs.json"), ("inventory_sha256", "import_inventory.json"), ("endpoint_plan_sha256", "endpoint_plan.json")]:
        require("plan_fixed_pin:" + key, plan[key] == PINS[filename]["sha256"])
    require("input_source", inputs["source_sha256"] == PINS["source.snapshot"]["sha256"])
    exact_integer("accepted_imports", inputs["dependency_count"], 87)
    exact_integer("target_closure", inputs["complete_closure_count"], 88)
    exact_integer("plan_imports", plan["accepted_dependencies"], 87)
    exact_integer("plan_closure", plan["target_closure"], 88)
    rows = inputs["protected_files"]
    require("unique_prior_input_paths", len(rows) == 2442 and len({row["path"] for row in rows}) == 2442)
    expected_before = {row["path"]: row["sha256"] for row in rows}
    require("invocation_prior_map", invocation["prior_protected_files"] == expected_before)
    require("target_source_not_in_prior", EXPECTED["source_path"] not in expected_before)
    expected_before[EXPECTED["source_path"]] = PINS["source.snapshot"]["sha256"]
    require("exact_2443_before", len(expected_before) == 2443 and receipt["protected_inputs_before"] == expected_before)
    require("exact_2443_after", receipt["protected_inputs_after"] == expected_before)
    require("protected_inputs_unchanged", receipt["protected_inputs_unchanged"] is True)
    modules = inventory["modules"]
    require("87_unique_import_rows", len(modules) == 87 and len({row["module"] for row in modules}) == 87)
    for row in modules:
        for kind in ["source", "object"]:
            path = row[kind]
            absolute = path if path.startswith("/") else BASE + "/" + path
            require("protected_import:" + row["module"] + ":" + kind,
                    expected_before.get(absolute) == row[kind + "_sha256"])
    # The inventory header is inherited repair2 metadata. Its exact 87 module
    # rows are bound above; it is not relabeled as the current target source.
    require("inventory_source_history_preserved", inventory["source_sha256"] == "77bb13f15bf9a0b4f6ce2902b0db589078beaf1ca41f9c1055780c040de8f723")
    require("endpoint_names", endpoints["endpoints"] == EXPECTED["endpoints"] == plan["endpoints"])
    require("endpoint_source", endpoints["source_sha256"] == PINS["source.snapshot"]["sha256"])
    exact_integer("endpoint_count", endpoints["endpoint_count"], 4)

    require("coordinator_failure_status", failure["status"] == "INCOMPLETE_REQUIRES_EXPLICIT_REVIEW")
    require("coordinator_failure_phase", failure["phase"] == "GENUINE_RECEIPT_READBACK")
    require("coordinator_failure_class", failure["error_class"] == "RuntimeError")
    exact_integer("failure_compile_helper", failure["compile_helper_invocations"], 1)
    for key in ["official_replays", "old_import_compiles", "old_proof_replays"]:
        exact_integer("failure_no_old_calls:" + key, failure[key], 0)
    require("no_provider_failure_inferred", failure["http_status"] is None and failure["provider_http_failure"] is None)
    require("no_automatic_retry", failure["no_automatic_retry"] is True)
    require("actual_receipt_required", failure["actual_compile_status_must_be_read_from_retained_original_stage"] is True)
    require("24_ordered_progress_markers", [line.removeprefix("P196_FACTORED_DECL ") for line in log.splitlines() if line.startswith("P196_FACTORED_DECL ")] == EXPECTED["markers"])
    require("one_lean_error", log.count(": error:") == 1)
    require("exact_error_location", EXPECTED["source_path"] + ":125:28: error: (deterministic) timeout at `whnf`" in log)
    require("reported_200000_heartbeats", "maximum number of heartbeats (200000) has been reached" in log)
    require("declared_global_4000000", re.findall(r"^set_option maxHeartbeats ([0-9]+)$", source, re.MULTILINE) == ["4000000"])
    require("async_remains_false", "\nset_option Elab.async false\n" in source)
    require("failed_route_branch_location", source.splitlines()[124] == "  | route target letter a b =>")
    axiom_matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.DOTALL)
    axiom_names = [name for name, _ in axiom_matches]
    axiom_lists = [[item.strip() for item in body.split(",") if item.strip()] for _, body in axiom_matches]
    require("four_error_stage_axiom_names", axiom_names == EXPECTED["endpoints"])
    require("exact_error_stage_axiom_lists", axiom_lists == EXPECTED_AXIOMS)
    require("three_sorryAx_reports_rejected", sum("sorryAx" in row for row in axiom_lists) == 3)
    return {
        "schema": "p196-factored-descriptor1-saved-compiler-failure-verification-v1",
        "status": "VERIFIED_FACTORED_DESCRIPTOR1_COMPILER_ERROR_NO_ACCEPTED_OBJECT",
        "actual": EXPECTED["actual"], "custody_commit": EXPECTED["custody_commit"],
        "input_pins": PINS, "checks": checks, "passed": len(checks), "failed": 0,
        "compile_status": receipt["status"], "compiler_returncode": receipt["returncode"],
        "compile_helper_invocations": 1, "wall_seconds": receipt["wall_seconds"],
        "max_rss_kib": receipt["max_rss_kib"], "accepted_imports": 87, "target_closure": 88,
        "prior_protected_inputs": 2442, "actual_protected_inputs": 2443,
        "protected_inputs_unchanged": True, "object_export_absent": True,
        "compiled_only_report_absent": True, "accepted_object": None,
        "observed_failure_location": {"line": 125, "column": 28, "stage": "whnf"},
        "declared_max_heartbeats": 4000000, "reported_effective_max_heartbeats": 200000,
        "budget_context_cause_proved": False, "resource_benefit_of_future_repair_observed": False,
        "error_generated_sorryAx_reports": 3, "error_reports_are_accepted_proofs": False,
        "official_replays": 0, "fresh_imported_axiom_audits": 0,
        "full_kernel_acceptance": False, "proof_acceptance": False,
        "original_requests": 1, "decoder_invocations": 1, "archive_requests": 0,
        "original_and_decoder_permanently_closed": True,
        "new_original_requests": 0, "new_decoder_invocations": 0,
        "new_compiler_calls": 0, "new_proof_calls": 0, "old_validator_replays": 0,
        "P196": "UNRESOLVED"
    }

if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: verify_saved_descriptor1_failure.py FIXED_INPUT_DIRECTORY NEW_OUTPUT_JSON")
    output = Path(sys.argv[2])
    if output.exists() or output.is_symlink():
        raise SystemExit("Refusing to replace an existing verification output")
    result = verify_saved_descriptor1_failure(Path(sys.argv[1]))
    with output.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(result, stream, indent=2, ensure_ascii=False, allow_nan=False)
        stream.write("\n")
