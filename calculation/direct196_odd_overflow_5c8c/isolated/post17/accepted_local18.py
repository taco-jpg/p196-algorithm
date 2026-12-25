#!/usr/bin/env python3
"""Authenticate all eighteen original local-carry contracts without invoking Lean."""
import hashlib, json
from pathlib import Path

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/local_carry"
FINAL_VALIDATOR = CONTROL + "/resume_final.py"
FINAL_SHA = "9a88e5d2b7604c6b02ae04e65ee83285cb5b648575ad24e017818dfdda37f598"
FIRST_VALIDATOR = CONTROL + "/resume_completed.py"
FIRST_SHA = "6248ad45fb0ff557f680565365a691aec13d412644239931a283fe4ded6dd109"
LAST = "P196.Direct196Overflow.AZeroBinaryTailTwoColumn"
SELECTED = (
    "P196.Direct196Overflow.AZeroBinaryTailForcing",
    "P196.Direct196Overflow.AZeroLowCarryPropagation",
    "P196.Direct196Overflow.AZeroAbsorbingHigh",
    "P196.Direct196Overflow.AZeroAbsorbingLow",
    "P196.Direct196Overflow.AZeroActualDualTrap",
    "P196.Direct196Overflow.AZeroTwoGrowthDelay",
    "P196.Direct196Overflow.AZeroFourRowIntervals",
    "P196.Direct196Overflow.AZeroThreeRowDelay",
)
def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda:stream.read(1048576),b""):
            h.update(block)
    return h.hexdigest()

def jread(path):
    return json.loads(path.read_bytes())

def fixed_members():
    prefix = "targets/17_AZeroBinaryTailTwoColumn/"
    text = {"execution.json","accepted_inputs.json","policy.json","intake.json",
        "accepted_input_origin_receipt.json","runtime.json","original_pins.json",
        "parsed_imports.json","complete_resume/receipt.json",
        "audits/AZeroBinaryTailTwoColumn.lean",
        "payload/sources/P196/Direct196Overflow/AZeroBinaryTailTwoColumn.lean"}
    text.update(prefix + x for x in ("target-0.json","execution.json","strict-build-0.log",
        "official-same-object-replay-0.log","audit-imported-endpoints-0.log",
        "AuditTarget0.lean","explicit-full-type-and-axiom-audit.log"))
    binary = {"payload/lib/P196/Direct196Overflow/AZeroBinaryTailTwoColumn.olean",
              "complete_resume/original-outputs.zip"}
    return text, binary

def validate_acceptance(full, old, cfg, policy, prior_modules):
    order = list(prior_modules) + [LAST]
    need(cfg["label"] == "Local18" and cfg["modules"] == order and
         cfg["selected_inputs"] == list(SELECTED) and
         policy["required_local_modules"] == list(SELECTED) and
         cfg["expected_original_inputs"] == 6 and
         cfg["expected_original_endpoints"] == 56, "fixed complete and selected original scopes")
    need(full["status"] == "ISOLATED_ACCEPTANCE" and
         full["source_commit"] == cfg["original"]["source_commit"] and
         str(full["run_id"]) == str(cfg["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == cfg["original_policy_sha256"] and
         full["utility_sha256"] == policy["utility_sha256"],
         "exact completed original local-carry identity")
    need(full["target_order"] == old["target_order"] == order and
         full["completed_targets"] == order and full["completed_full_type_audits"] == order and
         full["targets"] == cfg["expected_original_targets"] and
         set(full["targets"]) == set(order), "all eighteen exact completed original contracts")
    need(full["accepted_inputs"] == 6 and full["accepted_provenance_counts"] == {
             "original_history_native_ledger":4,"original_Follower11_isolated_contract":2} and
         full["endpoint_count"] == 56 and full["full_type_audit_count"] == 18 and
         full["nonempty_full_type_audit_count"] == 18 and
         full["zero_endpoint_support_import_audit_count"] == 0 and
         full["new_mathematical_module_count"] == 18 and
         full["new_mathematical_endpoint_count"] == 56 and
         full["context_revalidation_module_count"] == 0 and
         full["context_revalidation_endpoint_count"] == 0 and
         full["new_mathematical_targets"] == old["new_mathematical_modules"] == order and
         full["context_revalidation_targets"] == old["context_revalidation_modules"] == [],
         "original complete source/type accounting")
    need(full["reused_native_modules"] == list(prior_modules) and
         full["fresh_native_modules"] == [LAST] and
         full["reused_native_targets"] == full["reused_full_type_audit_count"] == 17 and
         full["fresh_native_targets"] == full["fresh_full_type_audit_count"] == 1,
         "seventeen original contracts and one original final contract")
    for flag in ("canonical_full_gate_pass","native_ledger_entries_created",
                 "accepted_dependency_compilation","accepted_dependency_replay"):
        need(full[flag] is False, "no original dependency or canonical claim: " + flag)
    need(full["p196_status"] == "UNDECIDED", "original scope remains explicit")

def check_nested(archive, spec, files):
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == spec["transport"]["artifact_bytes"] and
         digest(archive) == spec["transport"]["artifact_sha256"],
         "exact original nested archive bytes")
    need(set(spec["files"]) == files, "complete fixed nested member scope")

def export_config(spec):
    return {"original":spec["original"],"files":spec["files"],
        "prefix":"localcarry-isolated/","export_status":"EXACT_PARTIAL_RUN_OUTPUTS_EXTRACTED"}

def validate_stage(stage, old, leaves):
    spec = old["resume_final"]
    need(stage["status"] == "ORIGINAL_COMPLETE_TARGETS_STAGED_NO_LEAN" and
         stage["source_commit"] == "1af1855b3fffe6cf347a0c06a982df79fb402087" and
         stage["policy_sha256"] == "28b883d6e88699c2a8c26dae67773ff322d588768aa36619f44866e1f325a9cf" and
         stage["modules"] == spec["modules"] and
         stage["original_run"] == spec["original"]["run_id"] and
         stage["transport_run"] == spec["transport"]["run_id"] and
         stage["original_whole_gate_status"] == "FAILED_INCOMPLETE" and
         stage["current_accepted_dependency_count"] == 6 and
         stage["original_completed_actions"] == 68 and
         stage["earlier_original_actions"] == 24 and stage["newer_original_actions"] == 44 and
         stage["native_phases_repeated"] is False and stage["full_type_audits_repeated"] is False and
         stage["Lean_invocations"] == 0 and stage["ledger_writes"] == 0 and
         stage["traces_created"] is False and stage["new_mathematical_acceptance_claimed"] is False,
         "original read-only seventeen-contract staging")
    need(stage["bindings"] == {name:{
        "source_sha256":leaf["source_sha256"],
        "object_sha256":leaf["object_sha256"],
        "audit_sha256":leaf["full_type_audit_sha256"],
        "original_receipt_sha256":leaf["receipt_sha256"],
        "original_native_run":leaf.get("original_run",spec["original"]["run_id"])}
        for name,leaf in leaves.items()}, "same seventeen original staged bindings")

def contract(root, dest, cfg, policy, packages, loader, utility, create):
    records = {name:jread(dest/name) for name in cfg["files"] if name.endswith(".json")}
    old, full, runtime = records["policy.json"], records["execution.json"], records["runtime.json"]
    for filename,key in (("policy.json","original_policy_sha256"),
                         ("execution.json","original_execution_sha256"),
                         ("runtime.json","original_runtime_sha256"),
                         ("accepted_inputs.json","original_input_map_sha256")):
        need(digest(dest/filename) == cfg[key], "exact final original metadata: " + filename)
    packages.check_environment(runtime,old,policy)
    need(policy["program_sha256"][FINAL_VALIDATOR] == FINAL_SHA and
         policy["program_sha256"][FIRST_VALIDATOR] == FIRST_SHA,
         "unchanged original seventeen and six contract validators")
    final = loader(root/FINAL_VALIDATOR,FINAL_SHA,"unchanged_original_local17_validator")
    first = loader(root/FIRST_VALIDATOR,FIRST_SHA,"unchanged_original_local6_validator")
    validate_acceptance(full,old,cfg,policy,final.MODULES)
    need(old["isolated_packages"] == policy["isolated_packages"] and
         old["global_original"] == policy["global_original"] and
         len(records["accepted_inputs.json"]) == 6 and
         set(records["accepted_inputs.json"]) == set(old["required_original_modules"]),
         "original complete dependency package bindings")
    need(all(records["original_pins.json"][key] == policy["original"][key]
             for key in ("zip_sha256","report_sha256","manifest_sha256","binding_sha256",
                         "ledger_sha256","source_commit","run_id")),
         "same authenticated original History metadata")

    spec17 = old["resume_final"]
    final.check_transport_spec(spec17["transport"])
    text17,binary17 = final.fixed_members()
    need(len(text17) == 113 and len(binary17) == 12, "fixed original seventeen-contract scope")
    archive17 = dest/"complete_resume/original-outputs.zip"
    check_nested(archive17,spec17,text17|binary17)
    dir17 = dest.parent/"nested_seventeen"
    if create:
        dir17.mkdir()
    rr17 = packages.unpack_fixed(archive17,dir17,spec17["files"],create)
    packages.validate_export(dir17,export_config(spec17),final.check_api)
    need(digest(dir17/"policy.json") == spec17["original_policy_sha256"] and
         digest(dir17/"execution.json") == spec17["original_execution_sha256"],
         "exact original seventeen policy and incomplete attempt")
    spec6 = rr17["policy.json"]["resume_completed"]
    need(spec6 == old["resume_completed"], "same original-six descriptor")
    text6,binary6 = first.fixed_members()
    need(len(text6) == 67 and len(binary6) == 6, "fixed original six-contract scope")
    archive6 = dir17/"complete_resume/original-outputs.zip"
    check_nested(archive6,spec6,text6|binary6)
    dir6 = dest.parent/"nested_six"
    if create:
        dir6.mkdir()
    rr6 = packages.unpack_fixed(archive6,dir6,spec6["files"],create)
    packages.validate_export(dir6,export_config(spec6),final.check_api)
    need(digest(dir6/"policy.json") == spec6["original_policy_sha256"] and
         (dest/"accepted_inputs.json").read_bytes() ==
         (dir17/"accepted_inputs.json").read_bytes() ==
         (dir6/"accepted_inputs.json").read_bytes(), "same six original input bytes across all attempts")
    leaves = final.validate_contracts(rr17,rr17["policy.json"],rr17["runtime.json"],
                                     old,rr6,first)
    validate_stage(records["complete_resume/receipt.json"],old,leaves)
    for name,leaf in leaves.items():
        expected = dict(leaf,native_verification="original_four_actions_reused",
            original_run=leaf.get("original_run",spec17["original"]["run_id"]),
            receipt="complete_resume/original/"+leaf["receipt"])
        need(full["targets"][name] == expected, "original seventeen accepted contracts retained")

    views = {}
    for name in cfg["modules"]:
        if name == LAST:
            view, current, old_policy = dest,records,old
            leaf = full["targets"][name]
            receipt = leaf["receipt"]
            need(receipt == "targets/17_AZeroBinaryTailTwoColumn/execution.json",
                 "fixed final native receipt")
            pin = {"target_receipt":"targets/17_AZeroBinaryTailTwoColumn/target-0.json",
                   "local_receipt":receipt}
        else:
            pin = spec17["targets"][name]
            view, current = (dir6,rr6) if name in final.PRIOR_MODULES else (dir17,rr17)
            old_policy = current["policy.json"]
            leaf = leaves[name]
        b = old_policy["targets"][name]
        need(b == old["targets"][name], "exact accepted source/import/type binding")
        native, local = current[pin["target_receipt"]],current[pin["local_receipt"]]
        axioms = packages.native_actions(name,native,local,old_policy,current["runtime.json"],
                                         view,utility)
        need(leaf["source_sha256"] == native["source_sha256"] == b["source_sha256"] and
             leaf["object_sha256"] == native["object_sha256"] and
             leaf["full_type_audit_sha256"] == b["audit_sha256"] and
             leaf["endpoints"] == b["endpoints"] and leaf["axioms"] == axioms and
             digest(view/pin["local_receipt"]) == leaf["receipt_sha256"],
             "exact original four-action accepted contract")
        need(digest(view/"payload"/b["source"]) == leaf["source_sha256"] and
             digest(view/"payload"/b["object"]) == leaf["object_sha256"] and
             digest(view/("audits/"+name.rsplit(".",1)[1]+".lean")) ==
                 leaf["full_type_audit_sha256"],
             "original accepted source object and full-type bytes")
        if name == LAST:
            need(leaf == {"status":"ISOLATED_ACCEPTANCE",
                "verification_role":b["verification_role"],"new_mathematical_credit":True,
                "source_sha256":native["source_sha256"],"object_sha256":native["object_sha256"],
                "endpoints":b["endpoints"],"axioms":axioms,
                "full_type_audit_sha256":b["audit_sha256"],
                "receipt":pin["local_receipt"],"receipt_sha256":digest(view/pin["local_receipt"])},
                "exact original last completed leaf")
        views[name] = view
    return {"policy":old,"execution":full,"runtime":runtime,
        "inputs":records["accepted_inputs.json"],"directory":dest,"directories":views,
        "original_contracts_authenticated":18,"repeated_native_actions":0}

def prepare(root, out, policy, archive_helper, reader, packages, create):
    cfg = policy["local_carry_package"]
    text,binary = fixed_members()
    need(len(text) == 18 and len(binary) == 2 and set(cfg["files"]) == text|binary,
         "fixed completed local-carry original output scope")
    folder = out/"accepted_packages/Local18"
    dest, archive = folder/"original", folder/"original-outputs.zip"
    if create:
        folder.mkdir(parents=True)
        dest.mkdir()
    loader = archive_helper.load_module
    final = loader(root/FINAL_VALIDATOR,FINAL_SHA,"unchanged_local18_origin_checker")
    api = "https://api.github.com/repos/"+policy["repository"]
    for kind in ("original","transport"):
        expected = cfg[kind]
        got = []
        for label,suffix in (("artifact","/actions/artifacts/"+str(expected["artifact_id"])),
                             ("run","/actions/runs/"+str(expected["run_id"])),
                             ("job","/actions/jobs/"+str(expected["job_id"]))):
            path = folder/("api-"+kind+"-"+label+".json")
            if create:
                path.write_bytes(reader.get(api+suffix))
                path.chmod(0o444)
            need(path.is_file() and not path.is_symlink(), "original API record")
            got.append(jread(path))
        final.check_api(*got,expected)
    if create:
        raw = reader.get(api+"/actions/artifacts/"+str(cfg["transport"]["artifact_id"])+"/zip")
        need(len(raw) == cfg["transport"]["artifact_bytes"] and
             hashlib.sha256(raw).hexdigest() == cfg["transport"]["artifact_sha256"],
             "exact complete local-carry transport")
        archive.write_bytes(raw)
        archive.chmod(0o444)
        del raw
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == cfg["transport"]["artifact_bytes"] and
         digest(archive) == cfg["transport"]["artifact_sha256"],
         "unchanged complete local-carry transport")
    packages.unpack_fixed(archive,dest,cfg["files"],create)
    packages.validate_export(dest,cfg,final.check_api)
    utility = loader(root/policy["utility_path"],policy["utility_sha256"],"unchanged_local18_axiom_reader")
    return contract(root,dest,cfg,policy,packages,loader,utility,create)
