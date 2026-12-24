#!/usr/bin/env python3
"""Recover the exact270 union from two terminal artifacts; no proof command exists."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import stat
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "f74522e89fac57b7303db627d60660d540b8b28c071791638a4071362c68c027"
BASE_ADAPTER_SHA = "63a0303b43a6960af8a65c2c972cc1f10897bea73284b840ad9ee6bba78bb88d"
CORE270_SHA = "d1559374bf2c7ba33851ef100a13a1eb7dce2626d50b5715175216c89543ebcf"
CORE268_SHA = "c036b3342e3c2f07031dd7e10184fb4db8fa1f8b6b29422b7aa2f2a5e21f123a"

def load_base():
    path = HERE/"prior255/intake_reuse255.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != BASE_ADAPTER_SHA:
        raise ValueError("The unchanged accepted255 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_accepted270_base255", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

base255 = load_base()
prior, helpers = base255.prior, base255.helpers
original = prior.original
sha, digest, require, pinned = base255.sha, base255.digest, base255.require, base255.pinned
put, atomic_json, timestamp = base255.put, base255.atomic_json, base255.timestamp
exact_zip_bytes, validate_imports = base255.exact_zip_bytes, base255.validate_imports
parse_axioms, ALLOWED_AXIOMS = base255.parse_axioms, base255.ALLOWED_AXIOMS
LEAN_SHA, CHECKER_SHA = base255.LEAN_SHA, base255.CHECKER_SHA
BUILD_SHA, PARSER_SHA, LIMITS = prior.BUILD_SHA, prior.PARSER_SHA, prior.LIMITS
CONFIG = json.loads(pinned(HERE/"cohort_bindings.json", CONFIG_SHA))
COHORTS = CONFIG["cohorts"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact270-original-cohort-bindings/v1"
        and CONFIG["shared_accepted_count"] == 255
        and CONFIG["accepted_core_sha256"] == CORE270_SHA
        and CONFIG["core268_sha256"] == CORE268_SHA
        and CONFIG["prior255_adapter_sha256"] == BASE_ADAPTER_SHA
        and CONFIG["core255_sha256"] == base255.CORE255_SHA
        and [c["label"] for c in COHORTS] == ["completion16", "coupling3"]
        and [(c["new_modules"], c["new_endpoints"], len(c["passed"]),
              c["passed_endpoints"], len(c["failed"]), len(c["blocked"])) for c in COHORTS]
            == [(16, 36, 13, 30, 2, 1), (3, 6, 2, 4, 1, 0)],
        "Frozen two-artifact scope differs")

def history(work, cohort):
    return work/("prior_"+cohort["label"])

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def validate_zip(archive):
    names = archive.namelist()
    require(len(names) == len(set(names)), "Duplicate original artifact member")
    for info in archive.infolist():
        path = PurePosixPath(info.filename)
        require(not path.is_absolute() and ".." not in path.parts
                and not stat.S_ISLNK(info.external_attr >> 16), "Unsafe original artifact member")

def copy_prior255(archive, work):
    base255.copy248_history(archive, work)
    for name, (_, wanted) in base255.CURRENT_FILES.items():
        put(work/"prior_repaired16"/name,
            exact_zip_bytes(archive, "prior_repaired16/"+name, wanted))
    plan = json_pin(work/"prior_repaired16/plan.json", base255.PLAN_SHA)
    gate = json_pin(work/"prior_repaired16/gate_receipt.json", base255.GATE_SHA)
    require(len(plan["new_targets"]) == len(gate["targets"]) == 16,
            "Preserved repaired16 record count differs")
    for row, record in zip(plan["new_targets"], gate["targets"]):
        require(row["module"] == record["module"], "Preserved repaired16 order differs")
        rel = "prior_repaired16/records/"+row["module"].replace(".", "_")
        directory = work/rel
        source = exact_zip_bytes(archive, rel+"/source.lean", row["source_sha256"])
        require(len(source) == row["source_utf8_bytes"], "Preserved repaired16 source size differs")
        put(directory/"source.lean", source)
        if "builder_receipt" not in record:
            require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                    "Preserved repaired16 attempt lacks its receipt")
            continue
        raw = exact_zip_bytes(archive, rel+"/receipt.json", record["builder_receipt_sha256"])
        put(directory/"receipt.json", raw)
        for step in json.loads(raw)["steps"]:
            put(directory/(step["name"]+".log"),
                exact_zip_bytes(archive, rel+"/"+step["name"]+".log", step["log_sha256"]))
        if record["status"] == "PASSED":
            expected = ("import "+row["module"]+"\n"+
                "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
            put(directory/"imported_audit.lean",
                exact_zip_bytes(archive, rel+"/imported_audit.lean", digest(expected)))
            put(directory/"imported_audit.log", exact_zip_bytes(archive,
                rel+"/imported_audit.log", record["imported_endpoint_audit"]["log_sha256"]))
        elif record.get("quarantined_object"):
            put(directory/"failed_object_NOT_ACCEPTED.olean", exact_zip_bytes(archive,
                rel+"/failed_object_NOT_ACCEPTED.olean", record["quarantined_object"]["sha256"]))

def copy_cohort_history(archive, work, cohort):
    directory = history(work, cohort)
    for name, pin in cohort["files"].items():
        put(directory/name, exact_zip_bytes(archive, pin["member"], pin["sha256"]))
    plan = json_pin(directory/"plan.json", cohort["files"]["plan.json"]["sha256"])
    gate = json_pin(directory/"gate_receipt.json", cohort["files"]["gate_receipt.json"]["sha256"])
    require(len(plan["new_targets"]) == len(gate["targets"]) == cohort["new_modules"],
            "Original cohort record count differs")
    for row, record in zip(plan["new_targets"], gate["targets"]):
        require(row["module"] == record["module"], "Original cohort order differs")
        target = directory/"records"/row["module"].replace(".", "_")
        source = exact_zip_bytes(archive, "lean/"+row["target_source_path"], row["source_sha256"])
        require(len(source) == row["source_utf8_bytes"], "Original cohort source size differs")
        put(target/"source.lean", source)
        if "builder_receipt" not in record:
            require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                    "Attempted original target lacks its receipt")
            continue
        rel = helpers.relative_to_prior(record["builder_receipt"], plan["work"])
        raw = exact_zip_bytes(archive, rel, record["builder_receipt_sha256"])
        put(target/"receipt.json", raw)
        built = json.loads(raw)
        rel = helpers.relative_to_prior(built["source_snapshot"], plan["work"])
        require(exact_zip_bytes(archive, rel, row["source_sha256"]) == source,
                "Original cohort source snapshot differs")
        for step in built["steps"]:
            rel = helpers.relative_to_prior(step["log"], plan["work"])
            put(target/(step["name"]+".log"), exact_zip_bytes(archive, rel, step["log_sha256"]))
        if record["status"] == "PASSED":
            audit = record["imported_endpoint_audit"]
            expected = ("import "+row["module"]+"\n"+
                "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
            rel = helpers.relative_to_prior(audit["command"][-1], plan["work"])
            put(target/"imported_audit.lean", exact_zip_bytes(archive, rel, digest(expected)))
            rel = helpers.relative_to_prior(audit["log"], plan["work"])
            put(target/"imported_audit.log", exact_zip_bytes(archive, rel, audit["log_sha256"]))
        elif record.get("quarantined_object"):
            old = record["quarantined_object"]
            rel = helpers.relative_to_prior(old["path"], plan["work"])
            put(target/"failed_object_NOT_ACCEPTED.olean", exact_zip_bytes(archive, rel, old["sha256"]))

def load_cohort_controls(work, cohort, accepted255):
    directory = history(work, cohort)
    data = {}
    for name, pin in cohort["files"].items():
        raw = pinned(directory/name, pin["sha256"])
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    plan, intake, gate = data["plan.json"], data["intake.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, prepare = data["source_interface_review.json"], data["prepare_status.json"]
    targets = manifest["targets"]
    pin = lambda name: cohort["files"][name]["sha256"]
    require(len(targets) == cohort["new_modules"]
            and manifest["accepted_count"] == 255
            and manifest["new_module_count"] == cohort["new_modules"]
            and manifest["endpoint_audit_count"] == cohort["new_endpoints"]
            and sum(len(r["endpoints"]) for r in targets) == cohort["new_endpoints"]
            and set(registry) == {cohort["registry_key"]}, "Original source scope differs")
    reg = registry[cohort["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and set(reg["roots"]) <= set(reg["modules"]), "Original endpoint registry differs")
    names = {r["module"] for r in accepted255}
    available = set(names)
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"])
                and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                "Original target names, paths or import order differ")
        available.add(row["module"])
    require(plan["schema"] == cohort["plan_schema"]
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE_ADAPTER_SHA
            and plan["core255_sha256"] == base255.CORE255_SHA
            and plan["intake_review_sha256"] == pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == pin("source_interface_review.json")
            and plan["target_manifest_sha256"] == pin("target_manifest.json")
            and plan["registry_sha256"] == pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA
            and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == cohort["new_modules"]
            and plan["new_endpoints"] == cohort["new_endpoints"]
            and plan["accepted"] == data["accepted255.json"] == accepted255
            and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base255.GATE_SHA,
            "Original cohort plan/control/shared255 differs")
    require(intake["schema"] == "p196-exact255-artifact-reuse-intake/v1"
            and intake["status"] == "EXACT255_REUSED_ZERO_PROOF_EXECUTION"
            and intake["artifact_id"] == base255.ARTIFACT_ID
            and intake["artifact_sha256"] == base255.ARTIFACT_SHA
            and intake["artifact_bytes"] == base255.ARTIFACT_BYTES
            and intake["prior_plan_sha256"] == base255.PLAN_SHA
            and intake["prior_intake_sha256"] == base255.INTAKE_SHA
            and intake["prior_gate_receipt_sha256"] == base255.GATE_SHA
            and intake["prior_whole_gate_passed"] is False
            and intake["reused_pair_count"] == 255
            and intake["previously_accepted_pair_count"] == 248
            and intake["individual_passes_reused"] == 7
            and intake["individual_endpoint_audits_preserved"] == 10
            and intake["original_failed_targets_preserved"] == 3
            and intake["original_blocked_targets_preserved"] == 6
            and intake["observed_core_sha256"] == base255.CORE255_SHA
            and intake["controller_sha256"] == BASE_ADAPTER_SHA
            and intake["accepted_manifest_sha256"] == pin("accepted255.json")
            and intake["trusted_build_sha256"] == BUILD_SHA
            and intake["parser_sha256"] == PARSER_SHA and intake["limits"] == LIMITS
            and intake["lean_sha256"] == LEAN_SHA and intake["checker_sha256"] == CHECKER_SHA
            and intake["new_mathematical_credit"] is False and intake["target_cohort"] is None
            and all(intake[k] == 0 for k in ["accepted_source_compilations", "accepted_object_replays",
                "new_source_compilations", "new_object_replays", "endpoint_audits_executed"]),
            "Original shared255 intake differs")
    require(prepare == {"status":"PREPARED_NO_PROOF_EXECUTION",
                "plan_sha256":pin("plan.json"), "intake_receipt_sha256":pin("intake.json"),
                "exact_reused_pairs":255, "accepted_to_compile":0, "accepted_replays":0,
                "new_modules":cohort["new_modules"], "new_endpoints":cohort["new_endpoints"]},
            "Original preparation receipt differs")
    require(review["status"] == "PASS_STATIC_SOURCE_INTERFACE_AND_LINEAGE_ONLY"
            and review["manifest_sha256"] == pin("target_manifest.json")
            and review["registry_sha256"] == pin("registry.json")
            and review["accepted255_core_sha256"] == base255.CORE255_SHA
            and review["scope"]["accepted_pairs"] == 255
            and review["scope"]["new_modules"] == cohort["new_modules"]
            and review["scope"]["new_endpoint_audits"] == cohort["new_endpoints"],
            "Original source review binding differs")
    by_name = {r["module"]:r for r in accepted255}
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    require(gate["schema"] == "p196-new-cohort-independent-target-gate/v1"
            and gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == pin("plan.json")
            and gate["intake_receipt_sha256"] == pin("intake.json")
            and gate["prior_gate_receipt_sha256"] == base255.GATE_SHA
            and gate["accepted_object_pairs_unchanged"] == 255
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == len(cohort["passed"])
            and gate["endpoint_audits_checked"] == cohort["passed_endpoints"]
            and gate["requested_endpoint_audits"] == cohort["new_endpoints"]
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == cohort["new_modules"] and gate["p196_decided"] is False,
            "Original terminal scope differs")
    passed, failed, blocked = [], [], []
    available = set(names)
    for row, record in zip(targets, gate["targets"]):
        require(all(record[k] == row[k] for k in ["module", "source_sha256", "endpoints"]),
                "Original terminal target binding differs")
        missing = [d for d in row["imports"] if d.startswith("P196.") and d not in available]
        if record["status"] == "PASSED":
            require(not missing, "Original pass lacks an accepted dependency")
            passed.append((row, record))
            available.add(row["module"])
        elif record["status"] == "FAILED_NOT_ACCEPTED":
            require(not missing, "Original failed target should have been blocked")
            failed.append(row["module"])
        elif record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
            require(missing and record["missing_imports"] == missing,
                    "Original blocked import list differs")
            blocked.append(row["module"])
        else:
            raise ValueError("An incomplete original target cannot enter the union")
    require([r["module"] for r, _ in passed] == cohort["passed"]
            and failed == gate["failed_modules"] == cohort["failed"]
            and blocked == gate["blocked_modules"] == cohort["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == cohort["passed_endpoints"],
            "Original terminal partition differs")
    return targets, gate, passed

def validate_record(work, cohort, row, record):
    directory = history(work, cohort)/"records"/row["module"].replace(".", "_")
    source = pinned(directory/"source.lean", row["source_sha256"])
    require(len(source) == row["source_utf8_bytes"], "Retained source size differs")
    if record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
        require("builder_receipt" not in record, "Blocked target has an unexpected attempt")
        return
    built = json_pin(directory/"receipt.json", record["builder_receipt_sha256"])
    require(built["module"] == row["module"] and built["source_unchanged"] is True
            and built["source_sha256"] == row["source_sha256"]
            and built["lean_sha256"] == LEAN_SHA and built["checker_sha256"] == CHECKER_SHA,
            "Original target source/tool receipt differs")
    for step in built["steps"]:
        pinned(directory/(step["name"]+".log"), step["log_sha256"])
    if record["status"] == "FAILED_NOT_ACCEPTED":
        require(built["passed"] is False, "Original failed target status differs")
        if record.get("quarantined_object"):
            pinned(directory/"failed_object_NOT_ACCEPTED.olean", record["quarantined_object"]["sha256"])
        return
    require(record["status"] == "PASSED" and built["passed"] is True
            and built["axiom_audit_passed"] is True
            and built["olean_sha256"] == record["object_sha256"]
            and [s["name"] for s in built["steps"]] == ["compile", "official_kernel_replay"]
            and all(s["exit_code"] == 0 for s in built["steps"])
            and set(built["axioms"]) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in built["axioms"].values())
            and parse_axioms((directory/"compile.log").read_text(encoding="utf-8")) == built["axioms"],
            "Original accepted source/object/replay/axiom evidence differs")
    audit = record["imported_endpoint_audit"]
    expected = ("import "+row["module"]+"\n"+
        "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
    pinned(directory/"imported_audit.lean", digest(expected))
    observed = parse_axioms(pinned(directory/"imported_audit.log", audit["log_sha256"]).decode())
    require(audit["exit_code"] == 0 and audit["error_class"] is None
            and observed == record["imported_endpoint_axioms"]
            and set(observed) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in observed.values()),
            "Original imported endpoint audit differs")

def accepted_rows(work):
    accepted255 = base255.accepted_rows(work)
    rows = copy.deepcopy(accepted255)
    for cohort in COHORTS:
        targets, gate, passed = load_cohort_controls(work, cohort, accepted255)
        for row, record in zip(targets, gate["targets"]):
            validate_record(work, cohort, row, record)
        for row, record in passed:
            name = row["module"]
            rows.append({"module":name, "source_sha256":row["source_sha256"],
                "object_sha256":record["object_sha256"], "imports":row["imports"],
                "source_relative":name.replace(".", "/")+".lean",
                "object_relative":name.replace(".", "/")+".olean",
                "endpoints":row["endpoints"],
                "acceptance_receipt_sha256":record["builder_receipt_sha256"],
                "imported_audit_log_sha256":record["imported_endpoint_audit"]["log_sha256"],
                "prior_gate_receipt_sha256":cohort["files"]["gate_receipt.json"]["sha256"],
                "original_artifact_id":cohort["artifact"]["id"],
                "recovery_action":"EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"})
    seen = set()
    for row in rows:
        require(original.MODULE_RE.fullmatch(row["module"])
                and row["module"] not in seen
                and all(not d.startswith("P196.") or d in seen for d in row["imports"]),
                "Accepted270 duplicate/order/import mismatch")
        seen.add(row["module"])
    require(len(rows) == len(seen) == 270, "Accepted270 union count differs")
    core = [{k:r[k] for k in FIELDS} for r in rows]
    old268 = json_pin(HERE/"history268/accepted268_core.json", CORE268_SHA)
    require(old268["schema"] == "p196-accepted268-source-object-core/v1"
            and old268["pairs"] == core[:268], "Preserved exact268 draft lineage differs")
    observed = json_pin(HERE/"accepted270_core.json", CORE270_SHA)
    require(observed["schema"] == "p196-accepted270-source-object-core/v1"
            and observed["original_artifact"] == COHORTS[1]["artifact"]["id"]
            and observed["original_artifact_sha256"] == COHORTS[1]["artifact"]["sha256"]
            and observed["original_gate_receipt_sha256"] == COHORTS[1]["files"]["gate_receipt.json"]["sha256"]
            and observed["completion16_artifact_id"] == COHORTS[0]["artifact"]["id"]
            and observed["previous_accepted_count"] == 268 and observed["shared_accepted_count"] == 255
            and observed["previous_core_sha256"] == observed["completion16_core_sha256"] == CORE268_SHA
            and observed["shared_core_sha256"] == base255.CORE255_SHA
            and observed["individual_passes"] == 2 and observed["individual_endpoint_audits"] == 4
            and observed["whole_original_gate_passed"] is False and observed["pairs"] == core,
            "Derived exact270 union differs from original receipt-bound core")
    return rows

def check_context(root, rows, parser):
    names = {r["module"] for r in rows}
    for row in rows:
        raw = pinned(root/row["source_relative"], row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(root/row["object_relative"], row["object_sha256"])
    for cohort in COHORTS:
        for name in cohort["failed"]+cohort["blocked"]:
            require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                    "An unaccepted current target entered the accepted270 context")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, "Unexpected object in accepted270 context")

def original_summaries():
    return [{"label":c["label"], "artifact":c["artifact"], "run":c["run"], "job":c["job"],
             "plan_sha256":c["files"]["plan.json"]["sha256"],
             "intake_sha256":c["files"]["intake.json"]["sha256"],
             "gate_receipt_sha256":c["files"]["gate_receipt.json"]["sha256"],
             "whole_original_gate_passed":False, "individual_passes":len(c["passed"]),
             "individual_endpoint_audits":c["passed_endpoints"],
             "failed_modules":c["failed"], "blocked_modules":c["blocked"]} for c in COHORTS]

def verify_shared_history(archive, work):
    for name in ["prior_run", "prior_restore_history", "prior_new25", "prior_repaired16"]:
        for path in sorted((work/name).rglob("*")):
            if path.is_file():
                rel = path.relative_to(work).as_posix()
                require(exact_zip_bytes(archive, rel, sha(path)) == path.read_bytes(),
                        "Shared255 original evidence differs between terminal artifacts")

def prepare(args):
    work = Path(args.work).resolve()
    archive_paths = [Path(args.artifact).resolve(), Path(args.coupling_artifact).resolve()]
    require(work != HERE and work not in HERE.parents and HERE not in work.parents,
            "Fresh work overlaps frozen controls")
    require(len(set(archive_paths)) == 2, "Two distinct original artifacts are required")
    for archive_path, cohort in zip(archive_paths, COHORTS):
        require(work != archive_path and work not in archive_path.parents,
                "Fresh work overlaps an original artifact")
        require(archive_path.stat().st_size == cohort["artifact"]["bytes"]
                and sha(archive_path) == cohort["artifact"]["sha256"],
                "Original terminal artifact size/hash differs")
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/"prior255/lean_source.py", PARSER_SHA, "p196_accepted270_parser")
    core = json_pin(HERE/"accepted270_core.json", CORE270_SHA)["pairs"]
    root = work/"lean"
    root.mkdir()
    accepted255 = None
    for index, (archive_path, cohort) in enumerate(zip(archive_paths, COHORTS)):
        with zipfile.ZipFile(archive_path) as archive:
            validate_zip(archive)
            if index == 0:
                copy_prior255(archive, work)
                accepted255 = base255.accepted_rows(work)
            else:
                verify_shared_history(archive, work)
            copy_cohort_history(archive, work, cohort)
            _, _, passed = load_cohort_controls(work, cohort, accepted255)
            expected = [{k:r[k] for k in FIELDS} for r in accepted255]
            expected += [{"module":r["module"], "source_sha256":r["source_sha256"],
                          "object_sha256":record["object_sha256"], "imports":r["imports"]}
                         for r, record in passed]
            require(expected == (core[:268] if index == 0 else core[:255]+core[268:]),
                    "Artifact-local accepted set differs from exact270 union")
            for row in expected:
                rel = row["module"].replace(".", "/")
                source = exact_zip_bytes(archive, "lean/"+rel+".lean", row["source_sha256"])
                validate_imports(parser, source, row["imports"])
                obj = exact_zip_bytes(archive, "lean/"+rel+".olean", row["object_sha256"])
                for path, raw, wanted in [(root/(rel+".lean"), source, row["source_sha256"]),
                                          (root/(rel+".olean"), obj, row["object_sha256"])]:
                    if path.exists():
                        require(pinned(path, wanted) == raw, "Shared255 source/object bytes differ")
                    else:
                        put(path, raw)
    rows = accepted_rows(work)
    check_context(root, rows, parser)
    put(work/"trusted_build.py", pinned(HERE/"prior255/build.py", BUILD_SHA))
    for relative, wanted in [("prior255/lean_source.py", PARSER_SHA),
                             ("prior255/intake_reuse255.py", BASE_ADAPTER_SHA),
                             ("prior255/accepted255_core.json", base255.CORE255_SHA),
                             ("history268/accepted268_core.json", CORE268_SHA),
                             ("accepted270_core.json", CORE270_SHA),
                             ("cohort_bindings.json", CONFIG_SHA)]:
        put(work/"evidence"/relative, pinned(HERE/relative, wanted))
    put(work/"evidence/intake_reuse270.py", Path(__file__).read_bytes())
    atomic_json(work/"accepted270.json", rows)
    intake = {"schema":"p196-exact270-two-artifact-reuse-intake/v1",
        "status":"EXACT270_REUSED_ZERO_PROOF_EXECUTION", "created_utc":timestamp(),
        "original_cohorts":original_summaries(), "shared_accepted_pair_count":255,
        "completion16_accepted_additions":13, "coupling3_accepted_additions":2,
        "individual_passes_reused":15, "individual_endpoint_audits_preserved":34,
        "original_failed_targets_preserved":3, "original_blocked_targets_preserved":1,
        "accepted_source_compilations":0, "accepted_object_replays":0,
        "new_source_compilations":0, "new_object_replays":0, "endpoint_audits_executed":0,
        "new_mathematical_credit":False, "reused_pair_count":270,
        "accepted_manifest_sha256":sha(work/"accepted270.json"),
        "observed_core_sha256":CORE270_SHA, "preserved268_core_sha256":CORE268_SHA,
        "shared255_core_sha256":base255.CORE255_SHA,
        "controller_sha256":sha(__file__), "cohort_bindings_sha256":CONFIG_SHA,
        "base255_adapter_sha256":BASE_ADAPTER_SHA, "target_cohort":None,
        "trusted_build_sha256":BUILD_SHA, "parser_sha256":PARSER_SHA,
        "limits":LIMITS, "lean_sha256":LEAN_SHA, "checker_sha256":CHECKER_SHA,
        "unknown75487":"HISTORICAL_UNKNOWN_NOT_RESUMED"}
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/"accepted270.json"),
        "exact_reused_pairs":270, "source_compilations":0, "object_replays":0,
        "endpoint_audits_executed":0, "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    require(intake["schema"] == "p196-exact270-two-artifact-reuse-intake/v1"
            and intake["status"] == "EXACT270_REUSED_ZERO_PROOF_EXECUTION"
            and intake["original_cohorts"] == original_summaries()
            and intake["shared_accepted_pair_count"] == 255
            and intake["completion16_accepted_additions"] == 13
            and intake["coupling3_accepted_additions"] == 2
            and intake["individual_passes_reused"] == 15
            and intake["individual_endpoint_audits_preserved"] == 34
            and intake["original_failed_targets_preserved"] == 3
            and intake["original_blocked_targets_preserved"] == 1
            and intake["controller_sha256"] == sha(__file__)
            and intake["cohort_bindings_sha256"] == CONFIG_SHA
            and intake["base255_adapter_sha256"] == BASE_ADAPTER_SHA
            and intake["observed_core_sha256"] == CORE270_SHA
            and intake["preserved268_core_sha256"] == CORE268_SHA
            and intake["shared255_core_sha256"] == base255.CORE255_SHA
            and intake["trusted_build_sha256"] == BUILD_SHA and intake["parser_sha256"] == PARSER_SHA
            and intake["limits"] == LIMITS
            and intake["lean_sha256"] == LEAN_SHA and intake["checker_sha256"] == CHECKER_SHA
            and intake["reused_pair_count"] == 270 and intake["target_cohort"] is None
            and intake["unknown75487"] == "HISTORICAL_UNKNOWN_NOT_RESUMED"
            and intake["new_mathematical_credit"] is False
            and all(intake[k] == 0 for k in ["accepted_source_compilations", "accepted_object_replays",
                "new_source_compilations", "new_object_replays", "endpoint_audits_executed"]),
            "Accepted270 intake/control differs")
    rows = accepted_rows(work)
    require(json_pin(work/"accepted270.json", intake["accepted_manifest_sha256"]) == rows,
            "Accepted270 output manifest changed")
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in [("prior255/lean_source.py", PARSER_SHA),
                             ("prior255/intake_reuse255.py", BASE_ADAPTER_SHA),
                             ("prior255/accepted255_core.json", base255.CORE255_SHA),
                             ("history268/accepted268_core.json", CORE268_SHA),
                             ("accepted270_core.json", CORE270_SHA),
                             ("cohort_bindings.json", CONFIG_SHA),
                             ("intake_reuse270.py", sha(__file__))]:
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/"prior255/lean_source.py", PARSER_SHA, "p196_accepted270_recheck_parser")
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help="Exact completion16 terminal artifact")
    parser.add_argument("--coupling-artifact", required=True, help="Exact coupling3 terminal artifact")
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
