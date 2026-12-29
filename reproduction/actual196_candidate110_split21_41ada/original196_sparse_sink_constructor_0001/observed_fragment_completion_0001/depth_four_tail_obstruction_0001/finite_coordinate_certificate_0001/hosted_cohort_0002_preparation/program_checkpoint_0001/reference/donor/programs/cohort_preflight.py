#!/usr/bin/env python3
"""Strict cohort metadata gate. Pending external bindings cannot enter a compiler."""
import os
from pathlib import Path
import subprocess
from cohort_common import (need, parse, read, pin, file_pin, compare, at, pointer,
                           imports, write_new, save, HEX40, HEX64)
from process_once import ROOT, BASE, TOOLCHAIN, LEAN, CHECKER, WORK

REPOSITORY = "taco-jpg/p196-algorithm"
SCOPE = "original196_finite_tail_cohort0001"
CUSTODY = WORK / "custody"
TARGETS = ["P196.FoldedDFAMonitor.Original196RecurrentPermutationFactor0001","P196.FoldedDFAMonitor.Original196Filter2ExactTailBridge0001","P196.FoldedDFAMonitor.Original196FiniteDepthCertificate0001","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteData0001","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0000","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0001","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0002","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0003","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0004","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0005","P196.FoldedDFAMonitor.Original196SavedTrial3FiniteCertificate0001"]
IMPORT_COUNTS = [24,25,26,27,28,28,28,28,28,28,34]
ENDPOINT_COUNTS = [8,6,8,3,1,1,1,1,1,1,4]

def module_file(root, module, suffix):
    return at(root, module.replace(".", "/") + suffix)

def authority(package, descriptor, required_status, reviewed_parent):
    raw = read(at(package, descriptor["path"]), descriptor)
    record = parse(raw)
    need(record["status"] == required_status and
         record["reviewed_commit"] == reviewed_parent, "CURRENT_AUTHORITY_BODY")
    return record, raw

def current_context(package, dispatch_raw, ownership):
    d = parse(dispatch_raw)
    need(d["schema"] == "p196.original196_finite_tail_cohort0001.activation_dispatch.v1" and
         d["status"] == "ROOT_RESERVED_CURRENT_COHORT_ACTIVATION" and
         d["scope_id"] == SCOPE and d["source_only"] is False and
         d["external_inputs_frozen"] is True and d["pending_full_dependencies"] == [],
         "COHORT_ACTIVATION_NOT_BOUND")
    need(d["branch"] == "research/41ada-original196-finite-tail-cohort0001" and
         os.environ.get("GITHUB_ACTIONS") == "true" and
         os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + d["branch"], "ACTUAL_SCOPE")
    need(HEX40.fullmatch(os.environ.get("GITHUB_SHA", "")) and
         os.environ.get("GITHUB_RUN_ID", "").isdigit(), "ACTUAL_TUPLE")
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    need(str(workspace) == "/home/runner/work/p196-algorithm/p196-algorithm",
         "EXACT_HOSTED_WORKSPACE")
    need(package == workspace / d["package_prefix"], "EXACT_PACKAGE_PATH")
    need(HEX40.fullmatch(d["expected_source_parent"]) and
         d["job_name"] == "finite-stages" and
         os.environ.get("GITHUB_JOB") == d["job_name"], "ACTUAL_JOB_AND_PARENT")
    peer, peer_raw = authority(package, d["independent_operations"],
        "PASS_ORIGINAL196_FINITE_TAIL_COHORT0001_CURRENT_OPERATIONS_AND_STAGED_CUSTODY_SOURCE",
        d["expected_source_parent"])
    root, root_raw = authority(package, d["root_operations"],
        "PASS_ROOT_ORIGINAL196_FINITE_TAIL_COHORT0001_CURRENT_OPERATIONS_AND_STAGED_CUSTODY_SOURCE",
        d["expected_source_parent"])
    reservation, reservation_raw = authority(package, d["root_reservation"],
        "ROOT_RESERVED_SINGLE_ORIGINAL196_FINITE_TAIL_COHORT0001_NO_RETRY", d["expected_source_parent"])
    need(reservation["scope_id"] == SCOPE and reservation["branch"] == d["branch"] and
         reservation["stage_count"] == 11 and reservation["per_stage_calls"] ==
         {"compiler": 1, "same_object_kernel": 1, "fresh_imported_axiom_audit": 1} and
         reservation["retry_budget"] == 0 and reservation["per_stage_limits"] ==
         {"compiler_seconds": 120, "kernel_seconds": 120, "audit_seconds": 60,
          "address_space_bytes": 8589934592, "threads": 1,
          "stack_kib": 262144, "warnings_fatal": True} and
         reservation["job_ceiling_seconds"] == 6120 and
         reservation["subject_ceiling_seconds"] == 4500 and
         reservation["future_original_allowance"] == 0 and
         reservation["future_decoder_allowance"] == 0,
         "EXACT_RESERVED_LIMITS")
    need(root["peer_review"] == {k: d["independent_operations"][k]
                               for k in ("bytes", "sha256", "git_blob")},
         "ROOT_ADOPTS_EXACT_PEER_RECORD")
    if ownership.get("admission_only") is True:
        return d, peer, root, reservation
    need(not WORK.exists(), "WORKSPACE_ALREADY_EXISTS_NO_RESUME")
    CUSTODY.mkdir(parents=True, exist_ok=False)
    ownership["created_current_custody"] = True
    write_new(CUSTODY / "activation_dispatch.json", dispatch_raw)
    write_new(CUSTODY / "independent_operations.json", peer_raw)
    write_new(CUSTODY / "Root_operations.json", root_raw)
    write_new(CUSTODY / "Root_reservation.json", reservation_raw)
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
    return d, peer, root, reservation

def source_authority_gate(package, entries):
    contract = parse(read(package / "source_authority_contract.json",
                          entries["source_authority_contract.json"]))
    need(contract["schema"] == "p196.original196_finite_tail_cohort0001.source_authority_contract.v1" and
         contract["status"] == "BOUND_FOUR_CURRENT_SOURCE_API_GROUPS" and
         contract["source_modules"] == 11 and contract["compiled"] is False and
         contract["FULL_accepted"] is False and contract["pending"] == [],
         "CURRENT_SOURCE_AUTHORITY_CONTRACT")
    groups = contract["groups"]
    need([g["group_id"] for g in groups] == ["factor", "filter", "finite", "generated"],
         "EXACT_CURRENT_SOURCE_AUTHORITY_GROUPS")
    selected = {}
    for group in groups:
        need(HEX40.fullmatch(group["source_commit"]) and group["modules"],
             "EXACT_SOURCE_BOUNDARY")
        for role in ("peer", "Root"):
            row = group[role]
            need(HEX40.fullmatch(row["commit"]) and
                 row["record"] == entries[row["record"]["path"]], "SOURCE_AUTHORITY_INDEX")
            record = parse(read(at(package, row["record"]["path"]), row["record"]))
            need(row["selectors"], "NONEMPTY_SOURCE_AUTHORITY_SELECTORS")
            for selector in row["selectors"]:
                actual = pointer(record, selector["pointer"])
                expected = selector["equals"]
                need(type(actual) is type(expected) and actual == expected,
                     "GENUINE_TYPED_CURRENT_SOURCE_API_SELECTOR")
        for row in group["modules"]:
            need(row["module"] not in selected and row["compiled"] is False and
                 row["object"] is None and row["FULL_accepted"] is False,
                 "SOURCE_API_NO_OBJECT_ACCEPTANCE")
            selected[row["module"]] = row
    stages = parse(read(package / "stage_manifest.json", entries["stage_manifest.json"]))["stages"]
    need(len(selected) == len(TARGETS) == len(stages) == 11 and
         set(selected) == set(TARGETS) and [s["module"] for s in stages] == TARGETS,
         "CURRENT_SOURCE_TARGET_SET")
    for stage in stages:
        row = selected[stage["module"]]
        need(row["source"] == stage["source"] and
             row["direct_imports"] == stage["all_direct_imports"] and
             row["ordered_endpoints"] == stage["ordered_audit_endpoints"],
             "SOURCE_API_EXACT_TARGET_INTERFACE")

def preflight(package, dispatch_path, dispatch_sha256, ownership):
    package = Path(package).resolve(strict=True)
    dispatch_path = Path(dispatch_path).absolute()
    need(HEX64.fullmatch(dispatch_sha256) and
         dispatch_path == package / "activation/dispatch.json", "DISPATCH_PATH_AND_SHA256")
    need(dispatch_path.stat().st_size <= 33554432, "DISPATCH_BYTE_LIMIT")
    dispatch_pin = file_pin(dispatch_path)
    need(dispatch_pin["sha256"] == dispatch_sha256, "DISPATCH_BYTES")
    dispatch_raw = read(dispatch_path, dispatch_pin)
    d, peer, root, reservation = current_context(package, dispatch_raw, ownership)
    index_raw = read(package / "control_index.json", d["control_index"])
    index = parse(index_raw)
    need(index["schema"] == "p196.original196_finite_tail_cohort0001.control_index.v1" and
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
    source_authority_gate(package, entries)
    review_fields = get("review_fields.json")
    need(review_fields["schema"] == "p196.original196_finite_tail_cohort0001.required_current_fields.v1" and
         review_fields["required_fields"], "CURRENT_FIELD_CONTRACT")
    for record in (peer, root):
        need(record["reviewed_control_index_sha256"] == d["control_index"]["sha256"] and
             record["all_current_fields_pass"] is True, "CURRENT_INDEX_AUTHORITY")
        for key, expected in review_fields["required_fields"].items():
            need(key in record and record[key] == expected, "CURRENT_REVIEW_FIELD")
    need(reservation["control_index"] == d["control_index"] and
         reservation["pending_full_dependencies"] == [], "RESERVATION_EXACT_INDEX")
    plan = get("cohort_plan.json")
    stages = get("stage_manifest.json")["stages"]
    external = get("external_inputs.json")
    runtime = get("runtime_binding.json")
    maps = get("physical_protection_maps.json")
    need(plan["schema"] == "p196.original196_finite_tail_cohort0001.plan.v1" and
         plan["status"] == "BOUND_CURRENT_COHORT_PLAN" and
         plan["pending"] == [] and plan["source_only"] is False and
         plan["target_count"] == 11 and plan["external_count"] == 25 and
         plan["project_union"] == 36 and plan["audit_queries"] == 35, "PLAN_STATUS")
    need([s["ordinal"] for s in stages] == list(range(1, 12)) and
         [s["module"] for s in stages] == TARGETS and
         [s["project_import_count"] for s in stages] == IMPORT_COUNTS and
         [s["endpoint_count"] for s in stages] == ENDPOINT_COUNTS, "STAGE_ORDER_AND_COUNTS")
    need(external["status"] == "BOUND_EXACT_EXTERNAL_ROOT_ACCEPTED_INPUTS" and
         external["pending"] == [] and len(external["modules"]) == 25,
         "EXTERNAL_ACCEPTANCE_GATE")
    rows = {}
    for row in external["modules"]:
        module = row["module"]
        need(module not in rows and module not in TARGETS, "EXTERNAL_MODULE_SET")
        source = module_file(BASE, module, ".lean")
        obj = module_file(BASE, module, ".olean")
        compare(file_pin(source), row["source"])
        compare(file_pin(obj), row["object"])
        source_raw = read(source, row["source"])
        need([m for m in imports(source_raw) if m.startswith("P196.")] ==
             row["declared_direct_imports"], "EXTERNAL_DIRECT_PROJECT_IMPORTS")
        authority = row["acceptance_record"]
        record = parse(read(at(package, authority["path"]), authority))
        need(row["authority_kind"] == "ROOT_FULL",
             "AUTHORITY_KIND")
        for selector in row["acceptance_selectors"]:
            need(pointer(record, selector["pointer"]) == selector["equals"], "AUTHORITY_SELECTOR")
        need(row["acceptance_selectors"], "NONEMPTY_ACCEPTANCE_DISCRIMINANTS")
        if row["authority_kind"] == "ROOT_FULL":
            full = row["FULL_acceptance_assertion"]
            need(type(full) is dict and set(full) == {"pointer", "equals"} and
                 ((full["equals"] is True and full["pointer"] in
                   ("/full_kernel_acceptance", "/FULL_evidence_accepted")) or
                  (full["pointer"] == "/status" and full["equals"] ==
                   "FULL_ACCEPTED_CURRENT_SOURCE_OBJECT_COMPILER_KERNEL_AXIOMS") or
                  (full["pointer"] == "/FULL_accepted" and full["equals"] is True and
                   row["module"] == "P196.FoldedDFAMonitor.Original196DepthFourTailObstruction0001" and
                   record.get("schema") ==
                   "p196.root.original196_depth_four_tail_obstruction0001.first_compile0002.actual_FULL_adoption.v1" and
                   record.get("status") == "ROOT_FULL_ACCEPTED" and
                   record.get("Root_FULL_accepted") is True and
                   record.get("source") == row["source"] and
                   record.get("object") == row["object"])),
                 "EXACT_FULL_ACCEPTANCE_DISCRIMINANT")
            need(pointer(record, full["pointer"]) == full["equals"],
                 "EXTERNAL_ROOT_FULL_REQUIRED")
        for role in ("source", "object"):
            selectors = row[role + "_binding"]
            need(pointer(record, selectors["bytes_pointer"]) == row[role]["bytes"] and
                 pointer(record, selectors["sha256_pointer"]) == row[role]["sha256"],
                 "ACCEPTED_SOURCE_OBJECT_PIN")
        rows[module] = row
    need(sum(x["authority_kind"] == "ROOT_FULL" for x in rows.values()) == 25,
         "EXACT_25_FULL_AUTHORITIES")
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
    need(runtime["status"] == "BOUND_EXACT_ACCEPTED_RUNTIME_INPUTS" and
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
    need(restoration["status"] == "BOUND_EXACT_RESTORATION_CONTRACT" and
         restoration["requirements_sha256"] == entries["external_inputs.json"]["sha256"] and
         restoration["runtime_binding_sha256"] == entries["runtime_binding.json"]["sha256"] and
         restoration["subject_calls"] == 0 and restoration["retry_budget"] == 0,
         "FROZEN_RESTORATION_CONTRACT")
    receipt_path = Path(restoration["receipt_path"])
    need(receipt_path == ROOT / "original196_finite_tail_external_restore_0001/restored_inputs.json",
         "RESTORATION_RECEIPT_PATH")
    receipt_pin = file_pin(receipt_path)
    receipt_raw = read(receipt_path, receipt_pin)
    receipt = parse(receipt_raw)
    need(receipt["status"] == "EXACT_EXTERNAL_INPUTS_AND_RUNTIME_RESTORED" and
         receipt["candidate"] == os.environ["GITHUB_SHA"] and
         receipt["run_id"] == int(os.environ["GITHUB_RUN_ID"]) and
         receipt["attempt"] == 1 and receipt["subject_calls"] == 0 and
         receipt["accepted_import_compiles"] == 0 and receipt["external_modules"] == 25 and
         receipt["restoration_calls"] == 1 and receipt["retry_budget"] == 0 and
         receipt["requirements_sha256"] == entries["external_inputs.json"]["sha256"] and
         receipt["runtime_binding_sha256"] == entries["runtime_binding.json"]["sha256"] and
         receipt["contract_sha256"] == entries["external_restoration_contract.json"]["sha256"],
         "EXACT_ONE_RESTORATION_RECEIPT")
    expected_restored = [{"module": row["module"], "source": row["source"],
                         "object": row["object"]} for row in external["modules"]]
    need(receipt["modules"] == expected_restored, "RESTORED_MODULE_PAIR_SET")
    save(CUSTODY / "observed_restoration_receipt_identity.json", {
        "pin": receipt_pin, "kind": "OBSERVED_LOCAL_BYTES_NOT_PRIOR_IMMUTABLE_CUSTODY"})
    write_new(CUSTODY / "external_restoration_receipt.json", receipt_raw)
    save(CUSTODY / "external_inputs.json", external)
    save(CUSTODY / "stage_manifest.json", {"stages": stages})
    save(CUSTODY / "preflight_complete.json", {
        "status": "CURRENT_METADATA_AND_PHYSICAL_INPUTS_BOUND",
        "external_modules": 25, "source_predicates_executed": 0,
        "accepted_import_compiles": 0, "subject_calls": 0})
    return {"package": package, "dispatch": d, "stages": stages, "external_rows": rows,
            "runtime": runtime, "runtime_paths": runtime_paths, "maps": maps, "plan": plan,
            "control_paths": [at(package, p) for p in entries] +
                             [package / "control_index.json", dispatch_path] +
                             [at(package, d[k]["path"]) for k in
                              ("independent_operations", "root_operations", "root_reservation",
                               "root_artifact_copy_reservation", "root_publication_reservation")] +
                             [receipt_path],
            "root_reservation": reservation}
