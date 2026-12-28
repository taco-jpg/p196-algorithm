#!/usr/bin/env python3
"""Strict cohort metadata gate. Pending external bindings cannot enter a compiler."""
import os
from pathlib import Path
import subprocess
from cohort_common import (need, parse, read, pin, file_pin, compare, at, pointer,
                           imports, write_new, save, HEX40, HEX64)
from process_once import ROOT, BASE, TOOLCHAIN, LEAN, CHECKER, WORK

REPOSITORY = "taco-jpg/p196-algorithm"
SCOPE = "numeric_prerequisite_cohort_0001"
CUSTODY = WORK / "custody"
NAMES = ["UniformThirdProfileArithmeticData0001", "PositiveTrieThirdProfileCandidate0001",
         "LengthThreeFocusedPrefixCandidate0001", "RollingPairFocusedCandidate0001",
         "Rolling32TupleSlots0001", "RollingPair32FocusedCandidate0001",
         "NineAliasTupleCandidate0001", "NineAliasTupleDFACorrespondence0001",
         "Batch31SymbolEightNumericSupplier0001", "Batch31SymbolEightNumericLabels0001",
         "Batch31SymbolEightRuntimeLookupDomains0001"]
TARGETS = ["P196.FoldedDFAMonitor.NativeRefinements." + x for x in NAMES]
IMPORT_COUNTS = [16, 18, 19, 21, 13, 24, 28, 29, 35, 36, 36]
ENDPOINT_COUNTS = [1, 3, 2, 7, 6, 11, 5, 6, 8, 5, 2]

def module_file(root, module, suffix):
    return at(root, module.replace(".", "/") + suffix)

def current_context(package, dispatch_raw, ownership):
    d = parse(dispatch_raw)
    need(d["schema"] == "p196.numeric_cohort.activation_dispatch.v1" and
         d["status"] == "ROOT_RESERVED_CURRENT_COHORT_ACTIVATION" and
         d["scope_id"] == SCOPE and d["source_only"] is False and
         d["external_inputs_frozen"] is True and d["pending_full_dependencies"] == [],
         "COHORT_ACTIVATION_NOT_BOUND")
    need(d["branch"] == "research/41ada-numeric-prerequisite-cohort-0001" and
         os.environ.get("GITHUB_ACTIONS") == "true" and
         os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + d["branch"], "ACTUAL_SCOPE")
    need(HEX40.fullmatch(os.environ.get("GITHUB_SHA", "")) and
         os.environ.get("GITHUB_RUN_ID", "").isdigit(), "ACTUAL_TUPLE")
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    need(package == workspace / d["package_prefix"], "EXACT_PACKAGE_PATH")
    need(d["independent_operations"]["reviewed_commit"] == d["expected_source_parent"] and
         d["independent_operations"]["all_current_fields_pass"] is True and
         d["root_operations"]["reviewed_commit"] == d["expected_source_parent"],
         "EXACT_CURRENT_REVIEW_AUTHORITY")
    need(d["root_reservation"]["stage_count"] == 11 and
         d["root_reservation"]["per_stage_calls"] ==
         {"compiler": 1, "same_object_kernel": 1, "fresh_imported_axiom_audit": 1} and
         d["root_reservation"]["retry_budget"] == 0 and
         d["root_reservation"]["per_stage_limits"] ==
         {"compiler_seconds": 120, "kernel_seconds": 120, "audit_seconds": 60,
          "address_space_bytes": 8589934592, "threads": 1,
          "stack_kib": 262144, "warnings_fatal": True}, "EXACT_RESERVED_LIMITS")
    need(not WORK.exists(), "WORKSPACE_ALREADY_EXISTS_NO_RESUME")
    CUSTODY.mkdir(parents=True, exist_ok=False)
    ownership["created_current_custody"] = True
    write_new(CUSTODY / "activation_dispatch.json", dispatch_raw)
    save(CUSTODY / "scope_claim.json", {
        "scope_id": SCOPE, "candidate": os.environ["GITHUB_SHA"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1,
        "job_name": os.environ.get("GITHUB_JOB"), "numeric_job_id": None,
        "numeric_job_binding_pending_Root_metadata": True,
        "subject_calls": 0, "automatic_retry": False})
    result = subprocess.run(["git", "rev-parse", "HEAD", "HEAD^"],
                            cwd=workspace, env={"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"},
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=10, check=False)
    write_new(CUSTODY / "checkout_metadata.stdout", result.stdout)
    write_new(CUSTODY / "checkout_metadata.stderr", result.stderr)
    need(result.returncode == 0 and result.stdout.decode("ascii").splitlines() ==
         [os.environ["GITHUB_SHA"], d["expected_source_parent"]], "EXACT_CANDIDATE_PARENT")
    return d

def preflight(package, dispatch_path, dispatch_sha256, ownership):
    package = Path(package).resolve(strict=True)
    dispatch_path = Path(dispatch_path).resolve(strict=True)
    need(HEX64.fullmatch(dispatch_sha256), "DISPATCH_SHA256")
    dispatch_raw = dispatch_path.read_bytes()
    need(len(dispatch_raw) <= 33554432 and pin(dispatch_raw)["sha256"] == dispatch_sha256,
         "DISPATCH_BYTES")
    d = current_context(package, dispatch_raw, ownership)
    index_raw = read(package / "control_index.json", d["control_index"])
    index = parse(index_raw)
    need(index["schema"] == "p196.numeric_cohort.control_index.v1" and
         index["status"] == "BOUND_EXACT_CURRENT_OPERATIONS", "CONTROL_INDEX_STATUS")
    entries = {x["path"]: x for x in index["files"]}
    need(len(entries) == len(index["files"]), "DUPLICATE_CONTROL_PATH")
    for path, expected in entries.items():
        need(type(expected.get("git_blob")) is str and HEX40.fullmatch(expected["git_blob"]),
             "CONTROL_GIT_PIN_REQUIRED")
        read(at(package, path), expected)
    def get(name):
        need(name in entries, "UNFROZEN_CONFIG")
        return parse(read(at(package, name), entries[name]))
    plan = get("cohort_plan.json")
    stages = get("stage_manifest.json")["stages"]
    external = get("external_inputs.json")
    runtime = get("runtime_binding.json")
    maps = get("physical_protection_maps.json")
    need(plan["schema"] == "p196.numeric_cohort.plan.v1" and
         plan["status"] == "BOUND_CURRENT_COHORT_PLAN" and
         plan["pending"] == [] and plan["source_only"] is False and
         plan["target_count"] == 11 and plan["external_count"] == 27 and
         plan["project_union"] == 38 and plan["audit_queries"] == 56, "PLAN_STATUS")
    need([s["ordinal"] for s in stages] == list(range(1, 12)) and
         [s["module"] for s in stages] == TARGETS and
         [s["project_import_count"] for s in stages] == IMPORT_COUNTS and
         [s["endpoint_count"] for s in stages] == ENDPOINT_COUNTS, "STAGE_ORDER_AND_COUNTS")
    need(external["status"] == "BOUND_EXACT_EXTERNAL_ROOT_ACCEPTED_INPUTS" and
         external["pending"] == [] and len(external["modules"]) == 27,
         "EXTERNAL_ACCEPTANCE_GATE")
    rows = {}
    for row in external["modules"]:
        module = row["module"]
        need(module not in rows and module not in TARGETS, "EXTERNAL_MODULE_SET")
        source = module_file(BASE, module, ".lean")
        obj = module_file(BASE, module, ".olean")
        compare(file_pin(source), row["source"])
        compare(file_pin(obj), row["object"])
        need(imports(source.read_bytes()) == row["all_direct_imports"], "EXTERNAL_DIRECT_IMPORTS")
        authority = row["acceptance_record"]
        record = parse(read(at(package, authority["path"]), authority))
        need(row["authority_kind"] in ("ROOT_FULL", "ACCEPTED_CORE13_CLOSURE"),
             "AUTHORITY_KIND")
        for selector in row["acceptance_selectors"]:
            need(pointer(record, selector["pointer"]) == selector["equals"], "AUTHORITY_SELECTOR")
        if row["authority_kind"] == "ROOT_FULL":
            need(pointer(record, row["full_kernel_acceptance_pointer"]) is True,
                 "EXTERNAL_ROOT_FULL_REQUIRED")
            for role in ("source", "object"):
                selectors = row[role + "_binding"]
                need(pointer(record, selectors["bytes_pointer"]) == row[role]["bytes"] and
                     pointer(record, selectors["sha256_pointer"]) == row[role]["sha256"],
                     "ACCEPTED_SOURCE_OBJECT_PIN")
        rows[module] = row
    need(sum(x["authority_kind"] == "ACCEPTED_CORE13_CLOSURE" for x in rows.values()) == 13,
         "CORE13_REUSED_AUTHORITY")
    need(set(rows) == set(get("stage_manifest.json")["external_modules"]), "EXTERNAL_UNION")
    for s in stages:
        source_raw = read(at(package, s["source_alias"]), s["source"])
        need(imports(source_raw) == s["all_direct_imports"], "TARGET_DIRECT_IMPORTS")
        query = ("import " + s["module"] + "\n\n" +
                 "".join("#print axioms " + ep + "\n" for ep in s["ordered_audit_endpoints"])).encode()
        need(read(at(package, s["fresh_audit_template"]["path"]), s["fresh_audit_template"]) == query,
             "EXACT_PUBLIC_QUERY_TEMPLATE")
        need(not module_file(BASE, s["module"], ".lean").exists() and
             not module_file(BASE, s["module"], ".olean").exists(), "TARGET_ALREADY_INSTALLED")
    need(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_MATERIALIZED" and
         runtime["compiler"]["sha256"] ==
         "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and
         runtime["checker"]["sha256"] ==
         "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
         "ACCEPTED_RUNTIME")
    compare(file_pin(LEAN), runtime["compiler"])
    compare(file_pin(CHECKER), runtime["checker"])
    runtime_paths = []
    for row in runtime["protected_files"]:
        path = Path(row["path"])
        need(path.is_relative_to(ROOT / "anchored_successor_normalization/toolchain"),
             "RUNTIME_PATH_SCOPE")
        compare(file_pin(path), row)
        runtime_paths.append(path)
    need(LEAN in runtime_paths and CHECKER in runtime_paths and
         len(runtime_paths) == len(set(runtime_paths)) == runtime["protected_file_count"],
         "RUNTIME_PROTECTION_LIST")
    need(maps["status"] == "BOUND_EXACT_PHYSICAL_PROTECTION_MAPS" and
         len(maps["stages"]) == 11, "PHYSICAL_MAP_GATE")
    restoration = get("external_restoration_contract.json")
    receipt_raw = read(Path(restoration["receipt_path"]), d["actual_restoration_receipt"])
    receipt = parse(receipt_raw)
    need(receipt["status"] == "EXACT_EXTERNAL_INPUTS_AND_RUNTIME_RESTORED" and
         receipt["subject_calls"] == 0 and receipt["external_modules"] == 27 and
         receipt["requirements_sha256"] == entries["external_inputs.json"]["sha256"],
         "EXACT_ONE_RESTORATION_RECEIPT")
    write_new(CUSTODY / "external_restoration_receipt.json", receipt_raw)
    save(CUSTODY / "external_inputs.json", external)
    save(CUSTODY / "stage_manifest.json", {"stages": stages})
    save(CUSTODY / "preflight_complete.json", {
        "status": "CURRENT_METADATA_AND_PHYSICAL_INPUTS_BOUND",
        "external_modules": 27, "source_predicates_executed": 0,
        "accepted_import_compiles": 0, "subject_calls": 0})
    return {"package": package, "dispatch": d, "stages": stages, "external_rows": rows,
            "runtime": runtime, "runtime_paths": runtime_paths, "maps": maps, "plan": plan,
            "control_paths": [at(package, p) for p in entries] +
                             [package / "control_index.json", dispatch_path]}
