"""Data-only admission and preservation of 56 global plus three fixed accepted inputs.

This adapter launches no process and performs no provider request. The unchanged
global restorer remains the sole provider resolver when the reviewed gate runs.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import zipfile
import zlib

FINITE = "ThirdGrowthZeroSupport"
BRIDGE = "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth"
NINE = "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthJoint"
HISTORICAL_CONSUMER = "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthSixteenSupport"
SELECTED_FINITE = "ThirdGrowthNinthSupport"
CONSUMER = "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNinthThirdGrowthSupport"
NEW_FINITE = "ThirdGrowthTenthSupport"
NEW_ACTUAL = "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthU9Refinement"
HEAD = "75062574b632db66bf6b92602f1fb44bfe427991"
ADMISSION_COMMIT = "26285568a1b8245c98b932af737948ab74ab4120"
BASELINE_PINS_SHA = "2de087e51b76d66d9e26f7c066311938b9ef7893881ae5f5c90a3187ab3309fd"
LEGACY_SHA = "ca6fecde0195fe5a315c71d60befcce11c58ca94997b10b2b95f845ccc2b89e6"
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORDS_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
UNION_REVIEW_SHA = "a6e2d0b78b05d54c6f24b233857b3454950c676fab6072cfd4c87e3babab0655"
ADMISSION_ROOT = "original51/actual_51852282934_1"
ORIGINAL_WORK = "r64-third-growth-zero-actual-native"
FINITE_OBJECT_SHA = "fe473d51b08633e10b20a03384be6219179e3fc11be0d29cca6ca890e76e0c4a"
BRIDGE_OBJECT_SHA = "d2af1685b1053ffc6a600cd3303c9c72fcb3389d807a24a7b72b9d6358d37527"


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_blob(path):
    path = Path(path)
    value = hashlib.sha1(("blob " + str(path.stat().st_size) + "\0").encode())
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            value.update(block)
    return value.hexdigest()


def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Invalid exact input path")
    path = Path(name)
    need(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
         "Unsafe or noncanonical exact input path")
    return path


def module_path(name, suffix):
    if name in (FINITE, SELECTED_FINITE):
        return relative(name + suffix)
    need(name.startswith("P196.") and re.fullmatch(
        r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", name),
        "Unexpected supplemental module identifier")
    return relative(name.replace(".", "/") + suffix)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_object)


def check_file(path, spec):
    need(regular(path) and type(spec["bytes"]) is int and spec["bytes"] >= 0
         and path.stat().st_size == spec["bytes"] and digest(path) == spec["sha256"],
         "Exact original byte identity differs: " + str(path))
    blob = spec.get("git_blob_sha1", spec.get("git_blob"))
    if blob is not None:
        need(git_blob(path) == blob, "Exact original Git blob differs: " + str(path))


def runtime_receipt(row):
    need(row["status"] == "passed" and row["manifest_sha256"] == RUNTIME_SHA
         and row["declared_records"] == 5145 and row["actual_entries"] == 5151
         and row["declared_regular_files"] == 4672
         and row["expected_records_sha256"] == row["actual_records_sha256"] == RUNTIME_RECORDS_SHA
         and row["missing"] == row["extra"] == row["changed"] == [],
         "Original complete runtime receipt differs")


def input_postcheck(row, count):
    need(row["status"] == "passed" and row["accepted_import_count"] == count
         and row["actual_link_count"] == count and row["failures"] == []
         and row["mode_failures"] == []
         and row["restored_objects"] == {"status": "passed", "count": count},
         "Original accepted input or mode preservation differs")
    runtime_receipt(row["runtime"])


def validate_original_admission(packet, pins, baseline_pins, old_modules, helper, restore):
    root = packet / ADMISSION_ROOT
    work = root / "original" / ORIGINAL_WORK
    outcome = read_json(root / "OUTCOME.json")
    run = read_json(work / "evidence/run.json")
    exported = read_json(root / "original" / (ORIGINAL_WORK + "-export-manifest.json"))
    projection = read_json(root / "PROJECTION_BINDINGS.json")
    archive = read_json(root / "ARCHIVE_CHECKS.json")
    checks = read_json(root / "ROOT_CHECKS.json")
    inputs = read_json(packet / "SUPPLEMENTAL_INPUTS.json")
    need(outcome["status"] == "ACCEPTED_ORIGINAL_FINITE_REPLAY_AND_ACTUAL_BRIDGE"
         and outcome["original"]["run"] == 51852282934
         and outcome["original"]["job"] == 160307705963
         and outcome["original"]["attempt"] == 1
         and outcome["original"]["head"] == HEAD
         and outcome["original"]["conclusion"] == "success"
         and outcome["scope"] == baseline_pins["new_scope"] ==
             {"accepted_inputs": 51, "new_modules": 2, "new_endpoints": 3, "native_stages": 5},
         "Genuine original finite/bridge acceptance differs")
    need(run["status"] == "passed" and run["source_commit"] == HEAD
         and run["pins_sha256"] == BASELINE_PINS_SHA
         and run["scope"] == outcome["scope"]
         and run["targets"] == outcome["accepted_modules"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 5
         and run["new_object_compilations"] == 1
         and run["finite_original_compile_repeated"] is False
         and run["old_source_compilations"] == run["old_replays"] ==
             run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["runtime"] == pins["runtime"] == baseline_pins["runtime"],
         "Original same-object execution, runtime, or unknown fields differ")
    expected_snapshot = {module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                         for n, r in old_modules.items()}
    need(run["accepted_import_snapshot"] == expected_snapshot
         and set(run["accepted_import_links"]) == set(expected_snapshot)
         and run["accepted_import_count"] == 51,
         "Original51 accepted object boundary differs")
    for name, sha in expected_snapshot.items():
        need(run["accepted_import_links"][name]["object_sha256"] == sha,
             "Original51 linked object identity differs")
    original_intake = read_json(work / "evidence/imports/intake.json")
    original_rows = {r["module"]: r for r in original_intake["modules"]}
    need(original_intake["status"] == "passed" and original_intake["native_commands_run"] == 0
         and len(original_rows) == len(original_intake["modules"]) == 51
         and digest(work / "evidence/imports/intake.json") == run["intake_sha256"],
         "Original51 pure intake receipt differs")
    for name, row in old_modules.items():
        need(original_rows[name]["original_acceptance"] == row["original_acceptance"],
             "Original51 complete provenance was changed")
    runtime_receipt(run["runtime_inventory_before_native"])
    need(checks["status"] == "PASS_ORIGINAL_THIRD_GROWTH51_RETRY1"
         and checks["check_count"] == len(checks["checks"]) == 262
         and all(r["passed"] is True for r in checks["checks"])
         and archive == outcome["archive"]
         and archive["status"] == "PASS_ORIGINAL_ARCHIVE_AND_LOG_PROJECTION"
         and archive["outer_crc"] is True and archive["inner_crc"] is True
         and archive["manifest_members"] == len(exported["members"]) == 688
         and archive["exact_inner_members"] == 689,
         "Genuine complete original archive/root checks differ")
    complete = projection["complete"]
    projected = {r["path"]: r for r in projection["bindings"]}
    need(complete["transport_complete"] is True and complete["all_expected_members_present"] is True
         and complete["missing_files"] == [] and complete["recorded_job_status"] == "success"
         and len(projected) == len(projection["bindings"]) == 18
         and complete["original_inner_archive"] == archive["inner"],
         "Exact original eighteen-member byte projection differs")
    for name, row in projected.items():
        file = root / "original" / relative(name)
        check_file(file, row)
        raw = file.read_bytes()
        need(format(zlib.crc32(raw) & 0xffffffff, "08x") == row["crc32"],
             "Original projected member CRC differs")
        if name != ORIGINAL_WORK + "-export-manifest.json":
            need(exported["members"][name] == {"bytes": row["bytes"], "sha256": row["sha256"]},
                 "Original export/member identity differs")
    need(inputs["schema"] == 1 and inputs["status"] == "GENUINE_ORIGINAL_PROJECT_ACCEPTANCE_REUSE"
         and inputs["evidence_commit"] == ADMISSION_COMMIT
         and inputs["old_compilation_allowed"] is False and inputs["old_replay_allowed"] is False
         and inputs["native_commands"] == 0 and len(inputs["inputs"]) == 2,
         "Supplemental accepted-input contract differs")
    target_specs = baseline_pins["targets"]
    need([r["module"] for r in inputs["inputs"]] == [FINITE, BRIDGE]
         and [r["module"] for r in target_specs] == [FINITE, BRIDGE],
         "Supplemental original module identity changed")
    supplemental = {}
    for index, (row, original, target) in enumerate(zip(inputs["inputs"], run["targets"], target_specs)):
        name = row["module"]
        need(row["imports"] == target["source_imports"] and row["endpoints"] == target["endpoints"]
             and original["module"] == name and original["status"] == "passed"
             and original["source_sha256"] == target["source_sha256"]
             and original["audit_sha256"] == target["audit_sha256"]
             and original["object_sha256"] == [FINITE_OBJECT_SHA, BRIDGE_OBJECT_SHA][index]
             and original["compiled_this_run"] is (index == 1)
             and original["trace_sha256"] is None and original["canonical_replay_key"] is None,
             "Genuine supplemental source/object/audit target differs")
        auth = row["original_acceptance"]
        need(auth == {"evidence_commit": ADMISSION_COMMIT, "original_run": 51852282934,
                      "original_job": 160307705963, "original_attempt": 1, "original_source_commit": HEAD,
                      "original_target": original, "original_trace_sha256": None,
                      "original_provider_replay_key": None, "canonical_replay_key": None,
                      "new_ledger_membership": False, "original_compiler_binary_sha256": None,
                      "original_full_std_inventory": None, "original_unknown_runtime_fields_preserved": True,
                      "retained_standalone_original_mode": 420 if index == 0 else None,
                      "actual_admission_object_mode": 292 if index == 0 else 420,
                      "current_read_only_mode_normalization": 292},
             "Supplemental historical/null/mode provenance changed")
        paths = {"source": ORIGINAL_WORK + "/lean/" + module_path(name, ".lean").as_posix(),
                 "object": ORIGINAL_WORK + "/objects/" + module_path(name, ".olean").as_posix(),
                 "audit": ORIGINAL_WORK + "/lean/Audits/" + name.split(".")[-1] + ".lean"}
        for role, original_name in paths.items():
            spec, observed = row[role], projected[original_name]
            need(spec == {"file": ADMISSION_ROOT + "/original/" + original_name,
                          "bytes": observed["bytes"], "sha256": observed["sha256"],
                          "git_blob_sha1": observed["git_blob"],
                          "original_mode": observed["original_zip_mode"], "installed_mode": 292,
                          "role": role}, "Original bytes/modes must not be normalized retrospectively")
            check_file(packet / relative(spec["file"]), spec)
        need(restore.lean_imports((packet / row["source"]["file"]).read_bytes()) == row["imports"]
             and restore.lean_imports((packet / row["audit"]["file"]).read_bytes()) == [name],
             "Supplemental actual source/audit imports differ")
        audit_log = work / "evidence" / (name.split(".")[-1] + ".imported_audit.log")
        need(helper.parse_axioms(audit_log.read_text(), target) == original["endpoint_axioms"],
             "Actual complete endpoint/axiom audit differs")
        supplemental[name] = row
    expected_order = [(FINITE, "official_replay"), (FINITE, "imported_audit"),
                      (BRIDGE, "compile"), (BRIDGE, "official_replay"), (BRIDGE, "imported_audit")]
    need([(s["module"], s["stage"]) for s in run["stages"]] == expected_order,
         "Original exact five-stage order differs")
    flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
    runtime_root = "/workspace/scratch/ffba608bf883/native_runtime/runtime"
    compiler, checker = runtime_root + "/toolchain/bin/lean", runtime_root + "/checker/.lake/build/bin/lean4checker"
    for i, stage in enumerate(run["stages"]):
        name, kind = stage["module"], stage["stage"]
        expected = ([checker, name] if kind == "official_replay" else
                    [compiler, *flags, "Audits/" + name.split(".")[-1] + ".lean"] if kind == "imported_audit" else
                    [compiler, *flags, "-o", run["lean_path"] + "/" + module_path(name, ".olean").as_posix(),
                     module_path(name, ".lean").as_posix()])
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and 0 < stage["seconds"] < pins["limits"]["wall_seconds"]
             and stage["command"] == expected
             and stage["cwd"] == str(Path(run["lean_path"]).parent / "lean")
             and stage["log"] == name.split(".")[-1] + "." + kind + ".log"
             and digest(work / "evidence" / stage["log"]) == stage["log_sha256"],
             "Original bounded process command/log differs")
        post = stage["postcheck"]
        input_postcheck(post, 51)
        product = {} if i < 2 else {module_path(BRIDGE, ".olean").as_posix(): BRIDGE_OBJECT_SHA}
        need(post["new_object_hashes"] == post["newly_compiled_object_hashes"] == product
             and post["retained_original_object_hashes"] == {FINITE + ".olean": FINITE_OBJECT_SHA}
             and post["retained_original_object_boundary"] ==
                 {"status": "passed", "original_sha256": FINITE_OBJECT_SHA, "recompiled": False}
             and post["current_runtime_symlink_observations"] ==
                 {"status": "passed", "count": 12, "historical_mode_claim": False},
             "Original retained/same-object/runtime-mode boundary differs")
    need(run["latest_postcheck"] == run["stages"][-1]["postcheck"],
         "Final original complete preservation receipt differs")
    retained = run["retained_original_object"]
    need(retained == read_json(work / "evidence/retained_object_restoration.json")
         and retained["original_compile"] == read_json(work / "evidence/finite_original_compile_receipt.json")
         and retained["original_compile"] == read_json(packet / "original51/intake/original/finite/LOCAL_DIAGNOSTIC_RECEIPT.json")
         and retained["recompiled"] is False and retained["trace"] is None and retained["new_key"] is None
         and retained["actual_mode"] == 292 and retained["object"] == target_specs[0]["retained_object"]
         and retained["original_runtime_subset"]["unknown_historical_symlink_modes"] ==
             [r["path"] for r in run["current_runtime_symlink_observations"]],
         "Retained original finite compile or original-mode qualification differs")
    return supplemental, run


def validate_nine(packet, pins, modules, helper, restore):
    root = packet / "union/original/nine_eighth"
    row = modules[NINE]
    auth = row["original_acceptance"]
    outcome, run = read_json(root / "OUTCOME.json"), read_json(root / "run.json")
    export, custody = read_json(root / "export_manifest.json"), read_json(root / "ARCHIVE_CUSTODY.json")
    current41 = read_json(packet / "union/original/current41/accepted_imports.original.json")
    originals = {r["module"]: r for r in current41["imports"]}
    need(len(originals) == len(current41["imports"]) == 41
         and all(modules[n] == r for n, r in originals.items()),
         "Original Nine context/source/object records changed")
    need(outcome["status"] == "PASS_ONE_MODULE_ONE_ENDPOINT"
         and outcome["original"] == {"source_commit": "e5a6244f09b0f76458b6496e61507b65397ae9cb",
                                     "run_id": 51844392484, "job_id": 160282336366, "attempt": 1}
         and outcome["scope"] == {"accepted_inputs": 41, "new_modules": 1,
                                  "new_endpoints": 1, "native_stages": 3}
         and outcome["original_binders"] == 17 and outcome["original_premises"] == 14
         and auth["cohort"] == "GENUINE_ORIGINAL_NINE_EIGHTH_THREE_STAGE_ACCEPTANCE"
         and auth["evidence_commit"] == "3b057ca0f1b63ad90f850aa251d399692f81e139"
         and auth["original_run"] == outcome["original"]["run_id"]
         and auth["original_job"] == outcome["original"]["job_id"]
         and auth["original_attempt"] == outcome["original"]["attempt"]
         and auth["source"] == outcome["source"] and auth["audit"] == outcome["audit"]
         and auth["object"] == outcome["object"] and auth["stages"] == outcome["stages"]
         and auth["actual_axioms"] == outcome["axioms"]
         and auth["projection_failure"] == outcome["projection_error"]
         and auth["raw_git_identity_hosted_claim"] is False,
         "Genuine Nine original receipt or projection qualification differs")
    for key in ("original_trace_sha256", "original_provider_replay_key", "canonical_replay_key",
                "original_compiler_binary_sha256", "original_full_std_inventory"):
        need(auth[key] is None, "Missing historical Nine field was fabricated")
    need(auth["new_ledger_membership"] is False and auth["original_unknown_runtime_fields_preserved"] is True,
         "Original Nine null/ledger qualifications changed")
    need(run["status"] == "passed" and run["source_commit"] == outcome["original"]["source_commit"]
         and run["scope"] == outcome["scope"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["targets"]) == 1 and len(run["stages"]) == 3
         and run["accepted_import_count"] == 41 and run["runtime"] == pins["runtime"]
         and run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False and run["version_probes"] == 0
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Genuine Nine original process/runtime boundary differs")
    need(run["accepted_import_snapshot"] ==
         {module_path(n, ".olean").as_posix(): r["object"]["sha256"] for n, r in originals.items()},
         "Original Nine exact41 objects no longer match")
    need(run["source_graph"] == {**{n: r["imports"] for n, r in originals.items()}, NINE: row["imports"]},
         "Original Nine full source dependency graph differs")
    target = run["targets"][0]
    need(target["module"] == NINE and target["status"] == "passed"
         and target["source_sha256"] == row["source"]["sha256"] == outcome["source"]["sha256"]
         and target["object_sha256"] == row["object"]["sha256"] == outcome["object"]["sha256"]
         and target["audit_sha256"] == outcome["audit"]["sha256"]
         and target["trace_sha256"] is None and target["canonical_replay_key"] is None,
         "Original Nine accepted target identity differs")
    source = packet / "original_nine/OuterElevenTenNinthNineEighthJoint.lean.txt"
    audit = packet / "original_nine/ImportedAudit.lean.txt"
    check_file(source, row["source"])
    check_file(audit, auth["full_type_audit_provider"])
    need(restore.lean_imports(source.read_bytes()) == row["imports"]
         and restore.lean_imports(audit.read_bytes()) == [NINE],
         "Original Nine source/audit imports differ")
    api = read_json(packet / "union/source/PUBLIC_API_TYPES.json")
    endpoint = outcome["endpoint"]
    literal = source.read_text().split("theorem " + endpoint.rsplit(".", 1)[1], 1)[1].split(" := by", 1)[0]
    audit_literal = audit.read_text().split("example", 1)[1].split(" :=", 1)[0]
    need(re.sub(r"\s", "", literal) == re.sub(r"\s", "", api["accepted_dependency_literal_type"])
         == re.sub(r"\s", "", audit_literal)
         and helper.parse_axioms((root / "imported_audit.log").read_text(),
             {"endpoints": [endpoint], "audit_print_names": {endpoint: endpoint}}) == target["endpoint_axioms"]
         and target["endpoint_axioms"] == {endpoint: outcome["axioms"]},
         "Original Nine literal full-type/axiom audit differs")
    runtime_receipt(run["runtime_inventory_before_native"])
    need([r["stage"] for r in run["stages"]] == ["compile", "official_replay", "imported_audit"],
         "Original Nine exact three-stage order differs")
    for observed, published in zip(run["stages"], outcome["stages"]):
        need(observed["module"] == NINE and observed["status"] == "passed"
             and observed["returncode"] == 0 and 0 < observed["seconds"] < pins["limits"]["wall_seconds"]
             and {k: observed[k] for k in published} == published
             and observed["postcheck"]["new_object_hashes"] ==
                 {module_path(NINE, ".olean").as_posix(): row["object"]["sha256"]},
             "Original Nine successful same-object stages differ")
        input_postcheck(observed["postcheck"], 41)
    need(run["latest_postcheck"] == run["stages"][-1]["postcheck"],
         "Original Nine final preservation receipt differs")
    for key, file in (("outcome_provider", "OUTCOME.json"), ("run_receipt_provider", "run.json"),
                      ("export_manifest_provider", "export_manifest.json"),
                      ("archive_custody_provider", "ARCHIVE_CUSTODY.json")):
        check_file(root / file, auth[key])
    manifest = read_json(packet / "accepted_imports.json")
    outer, inner = manifest["providers"]["accepted_nine_eighth_original_outer"], manifest["providers"]["accepted_nine_eighth_original_inner"]
    need(custody["outer_sha256"] == outer["sha256"] and custody["outer_bytes"] == outer["bytes"]
         and custody["inner_sha256"] == inner["sha256"] and custody["inner_bytes"] == inner["bytes"]
         and custody["inner_name"] == inner["member"]
         and custody["manifest_sha256"] == digest(root / "export_manifest.json")
         and custody["exact_member_coverage"] is True and custody["all_member_hashes_and_crc"] is True
         and custody["verified_manifest_members"] == len(custody["bindings"]) == len(export["members"]) == 430
         and custody["verified_archive_members"] == 431,
         "Original Nine exact nested archive authority differs")
    bound = {r["path"]: r for r in custody["bindings"]}
    object_row = bound[row["object"]["member"]]
    need(object_row["bytes"] == row["object"]["bytes"]
         and object_row["sha256"] == row["object"]["sha256"]
         and object_row["mode"] == row["object"]["original_mode"] == 420
         and export["members"][row["object"]["member"]] ==
             {"bytes": object_row["bytes"], "sha256": object_row["sha256"]},
         "Original Nine member size/hash/mode differs")


def validate_ninth_admission(packet, pins, original58, helper, restore):
    """Bind an independently admitted original finite object; no native action."""
    root = packet / "finite_component"
    work = root / "original/r64-nine76-third-growth-native"
    admission = read_json(root / "FINITE_COMPONENT_ADMISSION.json")
    review = read_json(root / "INDEPENDENT_ACTUAL_REVIEW.json")
    original_pins = read_json(root / "authority/gate_pins.json")
    run = read_json(work / "evidence/run.json")
    intake = read_json(work / "evidence/intake58.json")
    selected = read_json(packet / "FINITE_COMPONENT_INPUT.json")
    row = selected["input"]
    module, endpoint = SELECTED_FINITE, SELECTED_FINITE + ".joint_support"
    head = "7fbbe6b72a7a28607a022684bf44dd9d14855575"
    evidence = "1eff98f9bd9f7eef0aee120cbf0399cd7a4f1cd0"
    admission_sha = "20a35dadcbe9936b100414ad1ea4b7e29dafda4572a26ff211ceb237ea70dc6a"
    review_sha = "fbab59a84e1a9d80fe646f6fbabd3688825ce43594db760398a390f88102d04f"
    object_sha = "c67462ed8a90fa8d65169e39705fc2dc15f2be167728183c00ca77994b366194"
    need(digest(root / "FINITE_COMPONENT_ADMISSION.json") == admission_sha
         and digest(root / "INDEPENDENT_ACTUAL_REVIEW.json") == review_sha
         and digest(root / "authority/gate_pins.json") == "fa6e924e7872392939c632cff938c0c0a40cfd161f6d63e853aa4ee167b8dedf"
         and digest(work / "evidence/run.json") == "aa1da370669759db06097da8a0f9bc572bd361463b90b164009657717df2f4ce"
         and digest(work / "evidence/intake58.json") == "a6b345fb6a89cdc504b882f709ab5e7cac2319e5b99898a5e26bc2f4ea494c06",
         "Genuine original finite custody authority changed")
    need(admission["status"] == "ACCEPTED_ORIGINAL_FINITE_COMPONENT"
         and admission["module"] == module and admission["endpoint"] == endpoint
         and admission["aggregate_run_status"] == "failed" and admission["component_stage_count"] == 3
         and admission["original"]["source_commit"] == head
         and admission["original"]["run_id"] == 51861439237 and admission["original"]["job_id"] == 160337119949
         and admission["original"]["attempt"] == 1
         and admission["trace_sha256"] is None and admission["canonical_replay_key"] is None
         and admission["failed_other_target"]["actual196_theorem_acceptance"] is False,
         "Finite admission must not promote the failed actual module")
    need(review["status"] == "PASS_INDEPENDENT_ORIGINAL_FINITE_COMPONENT_CUSTODY"
         and review["reviewer"] == "audit_existing"
         and review["decision"] == {"whole_run":"FAILED","finite_component":"ACCEPTED_ORIGINAL_FINITE_COMPONENT",
                                    "actual_history_component":"REJECTED_FAILED_COMPILE"}
         and review["admission"]["sha256"] == admission_sha and review["admission"]["bytes"] == 16473
         and review["limits_preserved"] == pins["limits"], "Independent finite admission review differs")
    check_file(root / relative(review["verification"]["file"]), review["verification"])
    verified = read_json(root / relative(review["verification"]["file"]))
    need(verified["check_count"] == verified["passed"] == len(verified["checks"]) == 9724
         and verified["failed"] == [] and all(c["passed"] is True for c in verified["checks"]),
         "Complete original custody verification is not passing")
    need(original_pins["new_scope"] == run["scope"] ==
             {"accepted_inputs":58,"new_modules":2,"new_endpoints":2,"native_stages":6}
         and original_pins["limits"] == pins["limits"]
         and original_pins["runtime"] == run["runtime"] == pins["runtime"]
         and run["source_commit"] == head and run["status"] == "failed"
         and run["pins_sha256"] == digest(root / "authority/gate_pins.json")
         and run["native_processes_started"] == run["native_launch_attempts"] == 4
         and run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True, "Original partial run contract changed")
    old_objects = {module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in original58.items()}
    old_sources = {module_path(n,".lean").as_posix():r["source"]["sha256"] for n,r in original58.items()}
    old_rows = {r["module"]:r for r in intake["modules"]}
    need(len(original58) == len(old_rows) == len(intake["modules"]) == 58
         and set(old_rows) == set(original58)
         and run["accepted_import_snapshot"] == old_objects and run["accepted_source_snapshot"] == old_sources
         and set(run["accepted_import_links"]) == set(old_objects)
         and intake["status"] == "passed" and intake["native_commands_run"] == 0,
         "Original complete58 boundary differs")
    for name, expected in original58.items():
        observed = old_rows[name]
        need(observed["original_source_record"] == expected["source"]
             and observed["original_object_record"] == expected["object"]
             and observed["original_acceptance"] == expected["original_acceptance"]
             and observed["compiled_or_replayed"] is False
             and run["accepted_import_links"][module_path(name,".olean").as_posix()]["object_sha256"] == expected["object"]["sha256"],
             "Original58 source/object/trace/key/mode authority changed")
    target = original_pins["targets"][0]
    need(target["module"] == module and target["source_imports"] == [FINITE]
         and target["source_sha256"] == "4cc41e9db2e4dcfccac1421b233b4a1ec4fd77d69ceb2dfcedaeae11bd5bb293"
         and target["source_bytes"] == 25147
         and target["audit_sha256"] == "55e6011a773f6f56598817bf1e8e714d64fd20574c819b5e2867a62369dc3dec"
         and target["audit_bytes"] == 2647 and target["endpoints"] == [endpoint], "Original finite target differs")
    need(run["targets"] == [{"module":module,"status":"passed","source_sha256":target["source_sha256"],
         "audit_sha256":target["audit_sha256"],"object_sha256":object_sha,"trace_sha256":None,"canonical_replay_key":None,
         "endpoint_axioms":{endpoint:["propext","Quot.sound"]}}], "Only the original finite target is admitted")
    expected_roles = {}
    exported = read_json(root / "original/r64-nine76-third-growth-native-export-manifest.json")
    for role in ("source","object","audit"):
        observed = admission[role]
        spec = {"file":"finite_component/" + observed["file"],"bytes":observed["bytes"],
                "sha256":observed["sha256"],"git_blob_sha1":observed["git_blob_sha1"],
                "original_mode":420,"installed_mode":292,"role":role}
        check_file(packet / relative(spec["file"]), spec)
        need(exported["members"][observed["file"].removeprefix("original/")] ==
             {"bytes":observed["bytes"],"sha256":observed["sha256"]}, "Original finite export member differs")
        expected_roles[role] = spec
    need(admission["object"]["bytes"] == 1091728 and admission["object"]["sha256"] == object_sha
         and admission["object"]["git_blob_sha1"] == "3e72a2b92cc0e9585d79fede99ac337b6abded46"
         and admission["object"]["archive_mode"] == 420 and admission["object"]["content_encoding"] == "raw_binary",
         "Original finite raw object or mode changed")
    expected_authority = {"cohort":"GENUINE_ORIGINAL_FINITE_COMPONENT_ACCEPTANCE","evidence_commit":evidence,
        "original_run":51861439237,"original_job":160337119949,"original_attempt":1,"original_source_commit":head,
        "original_target":run["targets"][0],"original_stage_receipts":admission["component_stages"],
        "component_admission_file":"finite_component/FINITE_COMPONENT_ADMISSION.json","component_admission_sha256":admission_sha,
        "independent_actual_review_file":"finite_component/INDEPENDENT_ACTUAL_REVIEW.json","independent_actual_review_sha256":review_sha,
        "aggregate_run_status":"failed","component_status":"ACCEPTED_ORIGINAL_FINITE_COMPONENT",
        "original_trace_sha256":None,"original_provider_replay_key":None,"canonical_replay_key":None,"new_ledger_membership":False,
        "original_compiler_binary_sha256":None,"original_full_std_inventory":None,"original_unknown_runtime_fields_preserved":True,
        "actual_admission_object_mode":420,"current_read_only_mode_normalization":292}
    need(row == {"module":module,"imports":[FINITE],**expected_roles,"endpoints":[endpoint],"original_acceptance":expected_authority}
         and selected["schema"] == 1 and selected["status"] == "GENUINE_ORIGINAL_FINITE_COMPONENT_REUSE"
         and selected["evidence_commit"] == evidence and selected["native_commands"] == 0
         and selected["original_compile_repeated"] is selected["original_replay_repeated"] is selected["original_audit_repeated"] is False,
         "Finite reuse must preserve the genuine original/null authority")
    source, audit = packet / row["source"]["file"], packet / row["audit"]["file"]
    need(restore.lean_imports(source.read_bytes()) == [FINITE] and restore.lean_imports(audit.read_bytes()) == [module],
         "Finite source/audit module identity changed")
    compact = lambda text: re.sub(r"\s", "", text)
    literal = source.read_text().split("theorem joint_support",1)[1].split(" := by",1)[0]
    audit_literal = audit.read_text().split("example",1)[1].split(" :=",1)[0]
    need(compact(literal) == compact(admission["full_public_type"])
         and compact(audit_literal) == compact(admission["full_expanded_type"])
         and helper.parse_axioms((work / "evidence/ThirdGrowthNinthSupport.imported_audit.log").read_text(),target)
             == run["targets"][0]["endpoint_axioms"] == admission["endpoint_axioms"],
         "Original complete finite type/audit/axioms differ")
    expected_order = [(module,k) for k in ("compile","official_replay","imported_audit")] + [(CONSUMER,"compile")]
    need([(s["module"],s["stage"]) for s in run["stages"]] == expected_order, "Original partial run order changed")
    flags = ["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    runtime_root = "/workspace/scratch/ffba608bf883/native_runtime/runtime"
    compiler, checker = runtime_root + "/toolchain/bin/lean", runtime_root + "/checker/.lake/build/bin/lean4checker"
    for index, stage in enumerate(run["stages"]):
        input_postcheck(stage["postcheck"],58)
        post = stage["postcheck"]
        need(post["original56_objects"] == {"status":"passed","count":56}
             and post["accepted58_sources"] == {"status":"passed","count":58,"expected_count":58,"failures":[]}
             and post["new_object_hashes"] == {module + ".olean":object_sha}
             and digest(work / "evidence" / stage["log"]) == stage["log_sha256"],
             "Original finite object/log or complete58/56 preservation changed")
        if index < 3:
            kind = stage["stage"]
            command = ([checker,module] if kind == "official_replay" else
                       [compiler,*flags,"Audits/" + module + ".lean"] if kind == "imported_audit" else
                       [compiler,*flags,"-o",run["lean_path"] + "/" + module + ".olean",module + ".lean"])
            declared = admission["component_stages"][index]
            need(stage["returncode"] == 0 and stage["status"] == "passed"
                 and stage["command"] == command and 0 < stage["seconds"] < pins["limits"]["wall_seconds"]
                 and stage["cwd"] == str(Path(run["lean_path"]).parent / "lean")
                 and declared["stage"] == kind and declared["status"] == "passed" and declared["returncode"] == 0
                 and declared["seconds"] == stage["seconds"] and declared["command"] == stage["command"]
                 and declared["cwd"] == stage["cwd"] and declared["same_object_sha256_after_stage"] == object_sha
                 and declared["log"]["sha256"] == stage["log_sha256"], "Original finite stage receipt changed")
        else:
            need(stage["returncode"] == 1 and stage["status"] == "failed", "Original actual failure must remain rejected")
    need(run["latest_postcheck"] == run["failure_postcheck"] == run["stages"][-1]["postcheck"],
         "Original final preservation record changed")
    runtime_receipt(run["runtime_inventory_before_native"])
    return row


def validate(packet, pins, helper, restore, legacy):
    baseline = packet / "original51"
    baseline_pins = read_json(baseline / "gate_pins.json")
    need(digest(baseline / "gate_pins.json") == BASELINE_PINS_SHA
         and digest(packet / "legacy_intake.py") == digest(baseline / "legacy_intake.py") == LEGACY_SHA
         and baseline_pins["enabled"] is True and baseline_pins["runtime"] == pins["runtime"],
         "Exact accepted original51 baseline or helper differs")
    for name, sha in baseline_pins["files"].items():
        file = baseline / relative(name)
        need(regular(file) and digest(file) == sha,
             "Original51 complete immutable packet differs: " + name)
    old_review = read_json(baseline / "INDEPENDENT_CONTROL_REVIEW.json")
    need(old_review["schema"] == 1
         and old_review["status"] == "PASS_THIRD_GROWTH51_RETAINED_OBJECT_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == baseline_pins["new_scope"]
         and old_review["approved_limits"] == pins["limits"]
         and old_review["approved_immutable_input_sha256"] ==
             {n: h for n, h in baseline_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"},
         "Genuine accepted original51 controls review differs")
    old_handoff, old_manifest, old_modules, old_graph = legacy.validate(
        baseline, baseline_pins, helper, restore)
    union_root = packet / "union"
    union_review_path = packet / "union_review/INDEPENDENT_INPUT_UNION_REVIEW.json"
    union_review = read_json(union_review_path)
    need(digest(union_review_path) == UNION_REVIEW_SHA
         and union_review["schema"] == 1
         and union_review["status"] == "PASS_DISABLED_INPUT_UNION_SOURCE_DATA_ONLY"
         and union_review["candidate"]["commit"] == "87455352e18c87f6086ad471561a02a34608e9e1"
         and union_review["counts"] == {"required_inputs": 58, "accepted_origins": 56,
             "pending_admissions": 2, "source_graph_nodes": 59, "project_edges": 106,
             "std_edges": 8, "old_row_overlap": 37}
         and union_review["consumer_control_approval"] is None
         and union_review["finite_project_acceptance"] is None
         and union_review["bridge_project_acceptance"] is None,
         "Historical independent union review was changed or promoted to control approval")
    inventory = read_json(union_root / "SOURCE_MANIFEST.json")
    need(len(inventory["rows"]) == 30, "Incomplete original union packet")
    for row in inventory["rows"]:
        check_file(union_root / relative(row["path"]), row)
    loaded, loaded_pins, _, manifest = restore.load_packet(packet, "accepted_imports.json", True)
    disabled = read_json(union_root / "accepted_origins56.disabled.json")
    need(loaded == packet and loaded_pins == pins
         and manifest == {**disabled, "enabled": True}
         and disabled["enabled"] is False and disabled["schema"] == restore.GLOBAL_SCHEMA
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and manifest["canonical_key_updates"] == manifest["old_source_compilations"] == manifest["old_replays"] == 0,
         "Only the reviewed global manifest enabled overlay is permitted")
    global_modules = restore.validate_graph(manifest)
    current41 = read_json(baseline / "authority/current41/accepted_imports.json")
    original41 = read_json(union_root / "original/current41/accepted_imports.original.json")
    need(current41 == original41 and len(global_modules) == 56
         and manifest["imports"][:51] == old_manifest["imports"]
         and all(global_modules[n] == r for n, r in old_modules.items())
         and len(set(old_modules) & {r["module"] for r in current41["imports"]}) == 37,
         "Original51/current41 overlap or complete rows differ")
    expected = {**old_modules, **{r["module"]: r for r in current41["imports"]}}
    need(len(expected) == 55 and set(global_modules) == set(expected) | {NINE}
         and all(global_modules[n] == r for n, r in expected.items())
         and all(manifest["providers"][n] == r for n, r in old_manifest["providers"].items())
         and all(manifest["authority"][n] == r for n, r in old_manifest["authority"].items()),
         "Original complete input/provider/null/mode authority changed")
    validate_nine(packet, pins, global_modules, helper, restore)
    supplemental, original_run = validate_original_admission(
        packet, pins, baseline_pins, old_modules, helper, restore)
    modules = {**global_modules, **supplemental}
    need(len(modules) == 58 and set(global_modules).isdisjoint(supplemental),
         "Exact56 plus two admitted inputs differ")
    finite_row = validate_ninth_admission(packet, pins, modules, helper, restore)
    need(SELECTED_FINITE not in modules, "The finite input must be newly admitted exactly once")
    modules[SELECTED_FINITE] = finite_row
    need(len(modules) == 59, "The complete original59 input boundary differs")
    graph = {n: r["imports"] for n, r in modules.items()}
    targets = pins["targets"]
    need([t["module"] for t in targets] == [NEW_FINITE, NEW_ACTUAL]
         and targets[0]["source_imports"] == [SELECTED_FINITE]
         and targets[1]["source_imports"] == [NINE, BRIDGE, NEW_FINITE],
         "Only two reviewed new71 targets may be selected; accepted finite native work is forbidden")
    full = {**graph, **{t["module"]: t["source_imports"] for t in targets}}
    prior_union = read_json(union_root / "EXACT_INPUT_UNION.json")
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    source_spec = read_json(packet / "INPUT_SPEC59.json")
    historical_spec = read_json(packet / "source_packet/INPUT_SPEC58.json")
    historical_inputs = {n: bs for n, bs in prior_union["imports"].items()
                         if n != HISTORICAL_CONSUMER}
    need(graph == {**historical_inputs, SELECTED_FINITE:[FINITE]}
         and source_spec["inputs"][:58] == historical_spec["inputs"]
         and len(source_spec["inputs"]) == 59
         and source_spec["inputs"][-1]["module"] == SELECTED_FINITE
         and source_spec["inputs"][-1]["original_acceptance"] == finite_row["original_acceptance"]
         and full == closure["imports"] == {r["module"]: r["imports"] for r in source_spec["nodes"]}
         and closure["accepted_input_count"] == source_spec["counts"]["accepted_inputs"] == 59
         and closure["closed_global_input_count"] == 56
         and closure["supplemental_input_count"] == 3
         and closure["selected_modules"] == [NEW_FINITE, NEW_ACTUAL]
         and closure["new_modules"] == closure["new_endpoints"] == 2
         and closure["native_stages"] == 6
         and len(full) == source_spec["counts"]["total_source_nodes"] == 61
         and closure["required_inputs"] == sorted(modules)
         and HISTORICAL_CONSUMER not in full and CONSUMER not in full,
         "Complete61-node graph or original59 accepted inputs differ")
    edges = [[a, b] for a, bs in full.items() for b in bs if b not in ("Std", "Init")]
    standard = [[a, b] for a, bs in full.items() for b in bs if b in ("Std", "Init")]
    need(sorted(edges) == sorted(closure["project_edges"]) and len(edges) == 109
         and sorted(standard) == sorted(closure["standard_edges"]) and len(standard) == 8,
         "Full project/standard import edge boundary differs")
    reached, active = set(), set()
    def visit(name):
        if name in ("Std", "Init"):
            return
        need(name in full and name not in active, "Missing/cyclic complete import")
        if name in reached:
            return
        active.add(name)
        for child in full[name]:
            visit(child)
        active.remove(name)
        reached.add(name)
    visit(NEW_ACTUAL)
    need(reached == set(full), "Unreachable input or extra module selected")
    resolution = read_json(packet / "ADMISSION_RESOLUTION.json")
    need(resolution["status"] == "BOTH_HISTORICAL_PENDING_INPUTS_RESOLVED_BY_GENUINE_ORIGINAL_ACCEPTANCE"
         and resolution["historical_pending_sha256"] == digest(union_root / "PENDING_ADMISSION.json")
         and resolution["original_outcome_sha256"] == digest(packet / ADMISSION_ROOT / "OUTCOME.json")
         and resolution["supplemental_inputs_sha256"] == digest(packet / "SUPPLEMENTAL_INPUTS.json")
         and resolution["accepted_modules"] == [FINITE, BRIDGE]
         and resolution["historical_source_and_reviews_unchanged"] is True
         and resolution["consumer_not_compiled"] is True and resolution["consumer_control_approval"] is None,
         "Historical pending-resolution boundary differs")
    handoff = read_json(packet / "INPUTS59_HANDOFF.json")
    need(handoff["schema"] == 1 and handoff["accepted_inputs"] == 59
         and handoff["global_inputs"] == 56 and handoff["supplemental_inputs"] == 3
         and handoff["global_manifest"] == pins["closure"]
         and handoff["complete_boundary"] == pins["complete_input_boundary"]
         and handoff["source_closure"]["sha256"] == digest(packet / "EXACT_SOURCE_CLOSURE.json")
         and handoff["original51_evidence"] == ADMISSION_COMMIT
         and handoff["runtime_manifest_sha256"] == RUNTIME_SHA and handoff["runtime_entries"] == 5151
         and handoff["old_source_compilations"] == handoff["old_replays"] == handoff["canonical_key_updates"] == 0,
         "Operative exact59 handoff/descriptor differs")
    boundary = read_json(packet / "COMPLETE_INPUTS59.json")
    need(boundary["schema"] == 1 and boundary["status"] == "GENUINE59_ORIGINAL_INPUT_BOUNDARY"
         and boundary["accepted_inputs"] == 59 and boundary["global_inputs"] == 56
         and boundary["original_two_inputs"] == 2 and boundary["newly_admitted_finite_inputs"] == 1
         and boundary["global_manifest"] == pins["closure"]
         and boundary["original_two"]["file"] == "SUPPLEMENTAL_INPUTS.json"
         and boundary["original_finite"]["file"] == "FINITE_COMPONENT_INPUT.json"
         and boundary["old_source_compilations"] == boundary["old_replays"] == boundary["old_imported_audits"] == boundary["canonical_key_updates"] == 0,
         "Complete59 authority partition differs")
    check_file(packet / boundary["original_two"]["file"], boundary["original_two"])
    check_file(packet / boundary["original_finite"]["file"], boundary["original_finite"])
    return old_handoff, manifest, global_modules, modules, graph, original_run


def bind_global56(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 56, "Fifty-six original inputs were not restored")
    by_name = {row["module"]: row for row in intake["modules"]}
    plan = {}
    for name, row in modules.items():
        actual = by_name[name]
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        need(regular(source) and regular(obj)
             and digest(source) == row["source"]["sha256"]
             and digest(obj) == row["object"]["sha256"]
             and source.stat().st_size == row["source"]["bytes"]
             and obj.stat().st_size == row["object"]["bytes"]
             and helper.imports(source.read_text()) == row["imports"]
             and actual["original_acceptance"] == row["original_acceptance"]
             and stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444,
             "Restored source/object/import/provenance/mode differs: " + name)
        relative_object = helper.module_path(name, ".olean").as_posix()
        need(snapshot[relative_object] == row["object"]["sha256"], "Restored snapshot differs")
        plan[relative_object] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
        frozen[str(source)] = row["source"]["sha256"]
    need(set(snapshot) == set(plan), "Extra or missing original object")
    archive_sha = handoff["original35"]["archive"]["sha256"]
    archive = cache_root / "payloads" / archive_sha
    need(regular(archive) and digest(archive) == archive_sha
         and archive.stat().st_size == handoff["original35"]["archive"]["bytes"],
         "Original R92 archive custody differs")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == 695 and len(set(names)) == 695, "Original R92 member inventory differs")
        for name in names:
            relative(name.rstrip("/"))
        for old in handoff["original35"]["records"]:
            selected = old["source_records"] + [old["object"]]
            if old["trace"] is not None:
                selected.append(old["trace"])
            for spec in selected:
                zi = z.getinfo(spec["path"])
                need(not zi.is_dir() and zi.file_size == spec["bytes"]
                     and stat.S_IFMT(zi.external_attr >> 16) in (0, stat.S_IFREG)
                     and stat.S_IMODE(zi.external_attr >> 16) == spec["mode"],
                     "Original selected R92 member mode/size/type differs")
            if old["trace"] is not None:
                trace = evidence_root / "original-receipts" / (old["trace"]["sha256"] + ".bin")
                need(regular(trace) and digest(trace) == old["trace"]["sha256"], "Original trace differs")
                key = hashlib.sha256(b"leanprover/lean4:v4.19.0")
                for path in (import_root / helper.module_path(old["module"], ".olean"), trace):
                    with path.open("rb") as stream:
                        for block in iter(lambda: stream.read(1048576), b""):
                            key.update(block)
                need(key.hexdigest() == old["original_provider_replay_key"],
                     "Existing original trace/object key identity differs")
            else:
                need(old["original_provider_replay_key"] is None, "Absent original key was fabricated")
    for path in evidence_root.rglob("*"):
        if path.is_file() and not path.is_symlink():
            frozen[str(path)] = digest(path)
    return plan, intake


def source_boundary_state(root, snapshot):
    need(root.is_dir() and not root.is_symlink() and root.resolve(strict=True) == root
         and len(snapshot) == 59, "Invalid physical59 source boundary")
    directories = {""}
    for name in snapshot:
        path = relative(name)
        need(name.endswith(".lean"), "Unexpected accepted source suffix")
        directories.update(p.as_posix() for p in path.parents if p.as_posix() != ".")
    observed, failures = {}, []
    for directory, dirs, files in os.walk(root, followlinks=False):
        parent = Path(directory)
        name = parent.relative_to(root).as_posix()
        name = "" if name == "." else name
        if name not in directories or parent.is_symlink() or stat.S_IMODE(parent.stat().st_mode) != 0o555:
            failures.append("directory:" + name)
        for child in dirs:
            if (parent / child).is_symlink():
                failures.append("linked-directory:" + child)
        for child in files:
            path = parent / child
            key = path.relative_to(root).as_posix()
            if key not in snapshot or not regular(path) or stat.S_IMODE(path.stat().st_mode) != 0o444:
                failures.append("source-kind-mode:" + key)
            if regular(path):
                observed[key] = digest(path)
    if observed != snapshot:
        failures.append("exact59-source-inventory")
    return {"status": "passed" if not failures else "failed", "count": len(observed),
            "expected_count": 59, "failures": failures}


def restore_complete(packet, cache_root, global_root, import_root, evidence_root,
                     source_root, handoff, manifest, global_modules, modules,
                     helper, restore, legacy, frozen):
    need(len(global_modules) == 56 and len(modules) == 59
         and not import_root.exists() and not import_root.is_symlink()
         and not source_root.exists() and not source_root.is_symlink(),
         "The complete59 restoration destinations must be fresh")
    preseed = legacy.preseed_legacy(packet / "original51", cache_root, global_modules, restore)
    global_snapshot = restore.restore_accepted_imports(packet, cache_root, global_root, evidence_root)
    _, intake = bind_global56(packet, cache_root, global_root, evidence_root, global_snapshot,
                             handoff, manifest, global_modules, helper, frozen)
    legacy_traces = legacy.bind_legacy_traces(packet / "original51", evidence_root,
                                            global_root, global_modules, helper, frozen)
    need(restore.verify_unchanged(global_root, global_snapshot), "Original56 physical root changed")
    nine_spec = global_modules[NINE]["object"]
    inner_spec = manifest["providers"][nine_spec["archive"]]
    inner = cache_root / "payloads" / inner_spec["sha256"]
    check_file(inner, inner_spec)
    with zipfile.ZipFile(inner) as archive:
        matches = [i for i in archive.infolist() if i.filename == nine_spec["member"]]
        need(len(matches) == 1, "Original Nine object member is absent or duplicated")
        member = matches[0]
        need(not member.is_dir() and member.file_size == nine_spec["bytes"]
             and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG)
             and stat.S_IMODE(member.external_attr >> 16) == nine_spec["original_mode"],
             "Original Nine physical member mode differs")
    import_root.mkdir(parents=True, exist_ok=False)
    source_root.mkdir(parents=True, exist_ok=False)
    plan, snapshot, source_snapshot, records = {}, {}, {}, []
    for name, row in modules.items():
        relative_object, relative_source = module_path(name, ".olean"), module_path(name, ".lean")
        if name in global_modules:
            original_object = global_root / relative_object
            original_source = evidence_root / relative_source
        else:
            original_object = packet / relative(row["object"]["file"])
            original_source = packet / relative(row["source"]["file"])
        check_file(original_object, row["object"])
        check_file(original_source, row["source"])
        object_copy, source_copy = import_root / relative_object, source_root / relative_source
        restore.copy_exact(original_object, object_copy, row["object"]["sha256"], row["object"]["bytes"])
        restore.copy_exact(original_source, source_copy, row["source"]["sha256"], row["source"]["bytes"])
        need(stat.S_IMODE(object_copy.stat().st_mode) == stat.S_IMODE(source_copy.stat().st_mode) == 0o444
             and restore.lean_imports(source_copy.read_bytes()) == row["imports"],
             "Current59 normalized source/object mode or exact imports differ")
        key, source_key = relative_object.as_posix(), relative_source.as_posix()
        snapshot[key], source_snapshot[source_key] = row["object"]["sha256"], row["source"]["sha256"]
        plan[key] = {"target": str(object_copy), "object_sha256": row["object"]["sha256"]}
        frozen[str(source_copy)] = row["source"]["sha256"]
        records.append({"module": name, "source_path": str(source_copy), "object_path": str(object_copy),
                        "source_sha256": row["source"]["sha256"], "object_sha256": row["object"]["sha256"],
                        "original_source_record": row["source"], "original_object_record": row["object"],
                        "original_acceptance": row["original_acceptance"],
                        "current_source_mode": 0o444, "current_object_mode": 0o444,
                        "current_modes_are_normalization_not_new_historical_claims": True,
                        "compiled_or_replayed": False})
    restore.freeze_imports(import_root)
    restore.freeze_imports(source_root)
    need(len(plan) == len(snapshot) == len(source_snapshot) == 59
         and restore.verify_unchanged(global_root, global_snapshot)
         and restore.verify_unchanged(import_root, snapshot)
         and source_boundary_state(source_root, source_snapshot)["status"] == "passed",
         "Complete59 restoration or retained56 source/object boundary differs")
    receipt = {"schema": 1, "status": "passed", "global_input_count": 56,
               "supplemental_input_count": 3, "accepted_input_count": 59,
               "global_intake_sha256": digest(evidence_root / "intake.json"),
               "modules": records, "legacy_cache_preseed": preseed,
               "legacy_original_trace_key_checks": legacy_traces,
               "global_object_snapshot": global_snapshot, "object_snapshot": snapshot,
               "source_snapshot": source_snapshot, "native_commands_run": 0,
               "old_source_compilations": 0, "old_replays": 0, "canonical_key_updates": 0,
               "global_manifest_sha256": digest(packet / "accepted_imports.json"),
               "supplemental_input_sha256": digest(packet / "SUPPLEMENTAL_INPUTS.json"),
               "finite_component_input_sha256": digest(packet / "FINITE_COMPONENT_INPUT.json"),
               "complete_boundary_sha256": digest(packet / "COMPLETE_INPUTS59.json")}
    receipt_path = evidence_root.parent / "intake59.json"
    need(not receipt_path.exists() and not receipt_path.is_symlink(), "Existing complete intake receipt")
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    receipt_path.chmod(0o444)
    frozen[str(receipt_path)] = digest(receipt_path)
    return plan, snapshot, global_snapshot, source_snapshot, receipt

