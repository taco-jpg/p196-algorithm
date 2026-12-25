#!/usr/bin/env python3
"""Authenticate all nineteen original suffix contracts without invoking Lean."""
import hashlib, json
from pathlib import Path

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/suffix"
FINAL_VALIDATOR = CONTROL + "/resume_eighteen.py"
FINAL_SHA = "a2d13ef6a606ee9dbadb6404ee8577acd51edf3a0ab156cdd23e569f0bce027f"
LAST = "P196.Direct196Overflow.AZeroHighGTrapBoundary"
SELECTED = (
    "P196.Direct196Overflow.AZeroHighGBinaryTail",
    "P196.Direct196Overflow.AZeroHighGTrapEntry",
    "P196.Direct196Overflow.AZeroLowGSuccessorControl",
    "P196.Direct196Overflow.AZeroLowGControlContinuation",
    "P196.Direct196Overflow.AZeroHighGTrapBoundary",
    "P196.Direct196Overflow.AZeroLowFBinaryTail",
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
    prefix = "targets/18_AZeroHighGTrapBoundary/"
    text = {"execution.json","accepted_inputs.json","policy.json","intake.json",
        "accepted_input_origin_receipt.json","runtime.json","original_pins.json",
        "parsed_imports.json","complete_resume/receipt.json",
        "audits/AZeroHighGTrapBoundary.lean",
        "payload/sources/P196/Direct196Overflow/AZeroHighGTrapBoundary.lean"}
    text.update(prefix + x for x in ("target-0.json","execution.json","strict-build-0.log",
        "official-same-object-replay-0.log","audit-imported-endpoints-0.log",
        "AuditTarget0.lean","explicit-full-type-and-axiom-audit.log"))
    binary = {"payload/lib/P196/Direct196Overflow/AZeroHighGTrapBoundary.olean",
              "complete_resume/original-outputs.zip"}
    return text, binary

def validate_acceptance(full, old, cfg, policy, prior_modules):
    order = list(prior_modules) + [LAST]
    need(cfg["label"] == "Suffix19" and cfg["modules"] == order and
         cfg["selected_inputs"] == list(SELECTED) and
         policy["required_suffix_modules"] == list(SELECTED) and
         cfg["expected_original_inputs"] == 11 and
         cfg["expected_original_endpoints"] == 19, "fixed complete and selected original scopes")
    need(full["status"] == "ISOLATED_ACCEPTANCE" and
         full["source_commit"] == cfg["original"]["source_commit"] and
         str(full["run_id"]) == str(cfg["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == cfg["original_policy_sha256"] and
         full["utility_sha256"] == policy["utility_sha256"],
         "exact completed original suffix identity")
    need(full["target_order"] == old["target_order"] == order and
         full["completed_targets"] == order and full["completed_full_type_audits"] == order and
         full["targets"] == cfg["expected_original_targets"] and
         set(full["targets"]) == set(order), "all nineteen exact completed original contracts")
    need(full["accepted_inputs"] == 11 and full["accepted_provenance_counts"] == {
             "original_history_native_ledger":4,"original_Follower11_isolated_contract":2,
             "original_Local18_isolated_contract":4,"original_CentreLoop_isolated_contract":1} and
         full["endpoint_count"] == 19 and full["full_type_audit_count"] == 19 and
         full["nonempty_full_type_audit_count"] == 19 and
         full["zero_endpoint_support_import_audit_count"] == 0 and
         full["new_mathematical_module_count"] == 19 and
         full["new_mathematical_endpoint_count"] == 19 and
         full["context_revalidation_module_count"] == 0 and
         full["context_revalidation_endpoint_count"] == 0 and
         full["new_mathematical_targets"] == old["new_mathematical_modules"] == order and
         full["context_revalidation_targets"] == old["context_revalidation_modules"] == [],
         "original complete source/type accounting")
    need(full["reused_native_modules"] == list(prior_modules) and
         full["fresh_native_modules"] == [LAST] and
         full["reused_native_targets"] == full["reused_full_type_audit_count"] == 18 and
         full["fresh_native_targets"] == full["fresh_full_type_audit_count"] == 1,
         "eighteen original contracts and one original final contract")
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
        "prefix":"suffix19-isolated/","export_status":"EXACT_PARTIAL_RUN_OUTPUTS_EXTRACTED"}

def validate_stage(stage, validator, original_policy, leaves, source, policy_sha):
    expected = validator.stage_record(original_policy, leaves)
    expected["source_commit"] = source
    expected["policy_sha256"] = policy_sha
    need(stage == expected, "exact original read-only staging and all native origins")

def unpack_original(archive, spec, validator, dest, packages, create, counts):
    text, binary = validator.fixed_members()
    need((len(text),len(binary)) == counts, "fixed original nested contract scope")
    check_nested(archive,spec,text|binary)
    if create:
        dest.mkdir()
    records = packages.unpack_fixed(archive,dest,spec["files"],create)
    packages.validate_export(dest,export_config(spec),validator.check_api)
    need(digest(dest/"policy.json") == spec["original_policy_sha256"] and
         digest(dest/"execution.json") == spec["files"]["execution.json"]["sha256"],
         "exact original nested policy and execution")
    if "original_execution_sha256" in spec:
        need(digest(dest/"execution.json") == spec["original_execution_sha256"],
             "explicit original execution pin")
    return records

def contract(root, dest, cfg, policy, packages, loader, utility, create):
    records = {name:jread(dest/name) for name in cfg["files"] if name.endswith(".json")}
    old, full, runtime = records["policy.json"], records["execution.json"], records["runtime.json"]
    for filename,key in (("policy.json","original_policy_sha256"),
                         ("execution.json","original_execution_sha256"),
                         ("runtime.json","original_runtime_sha256"),
                         ("accepted_inputs.json","original_input_map_sha256")):
        need(digest(dest/filename) == cfg[key], "exact final original metadata: " + filename)
    packages.check_environment(runtime,old,policy)
    need(policy["program_sha256"][FINAL_VALIDATOR] == FINAL_SHA,
         "unchanged original eighteen-contract validator")
    final = loader(root/FINAL_VALIDATOR,FINAL_SHA,"unchanged_original_suffix18_validator")
    previous = final.load_previous(root,policy)
    earlier = previous.load_previous(root,policy)
    earliest = earlier.load_previous(root,policy)
    validate_acceptance(full,old,cfg,policy,final.MODULES)
    projected_local = dict(policy["local_carry_package"],
        selected_inputs=old["local_carry_package"]["selected_inputs"])
    need(old["isolated_packages"] == policy["isolated_packages"] and
         old["global_original"] == policy["global_original"] and
         old["centre_loop_package"] == policy["centre_loop_package"] and
         old["local_carry_package"] == projected_local and
         old["local_carry_package"]["selected_inputs"] == [
             "P196.Direct196Overflow.AZeroBinaryTailForcing",
             "P196.Direct196Overflow.AZeroAbsorbingHigh",
             "P196.Direct196Overflow.AZeroAbsorbingLow",
             "P196.Direct196Overflow.AZeroActualDualTrap"] and
         len(records["accepted_inputs.json"]) == 11 and
         set(records["accepted_inputs.json"]) == set(old["required_original_modules"]),
         "original complete dependency package bindings")
    need(all(records["original_pins.json"][key] == policy["original"][key]
             for key in ("zip_sha256","report_sha256","manifest_sha256","binding_sha256",
                         "ledger_sha256","source_commit","run_id")),
         "same authenticated original History metadata")

    spec18 = old["resume_eighteen"]
    final.check_transport_spec(spec18["transport"])
    dir18 = dest.parent/"nested_eighteen"
    rr18 = unpack_original(dest/"complete_resume/original-outputs.zip",spec18,final,
                           dir18,packages,create,(28,3))
    spec16 = rr18["policy.json"]["resume_sixteen"]
    need(spec16 == old["resume_sixteen"], "same original-sixteen descriptor")
    previous.check_transport_spec(spec16["transport"])
    dir16 = dest.parent/"nested_sixteen"
    rr16 = unpack_original(dir18/"complete_resume/original-outputs.zip",spec16,previous,
                           dir16,packages,create,(73,8))
    spec9 = rr16["policy.json"]["resume_final"]
    need(spec9 == rr18["policy.json"]["resume_final"] == old["resume_final"],
         "same original-nine descriptor")
    earlier.check_transport_spec(spec9["transport"])
    dir9 = dest.parent/"nested_nine"
    rr9 = unpack_original(dir16/"complete_resume/original-outputs.zip",spec9,earlier,
                          dir9,packages,create,(28,3))
    spec7 = rr9["policy.json"]["resume_completed"]
    need(spec7 == rr16["policy.json"]["resume_completed"] ==
         rr18["policy.json"]["resume_completed"] == old["resume_completed"],
         "same earliest-seven descriptor")
    dir7 = dest.parent/"nested_seven"
    rr7 = unpack_original(dir9/"complete_resume/original-outputs.zip",spec7,earliest,
                          dir7,packages,create,(72,7))
    need((dest/"accepted_inputs.json").read_bytes() ==
         (dir18/"accepted_inputs.json").read_bytes() ==
         (dir16/"accepted_inputs.json").read_bytes() ==
         (dir9/"accepted_inputs.json").read_bytes() ==
         (dir7/"accepted_inputs.json").read_bytes(),
         "same eleven original input bytes across every native attempt")
    leaves = final.validate_contracts(rr18,rr18["policy.json"],rr18["runtime.json"],old,
        rr16,previous,rr9,earlier,rr7,earliest)
    validate_stage(records["complete_resume/receipt.json"],final,old,leaves,
                   cfg["original"]["source_commit"],cfg["original_policy_sha256"])
    validate_stage(rr18["complete_resume/receipt.json"],previous,rr18["policy.json"],leaves,
                   spec18["original"]["source_commit"],spec18["original_policy_sha256"])
    validate_stage(rr16["complete_resume/receipt.json"],earlier,rr16["policy.json"],leaves,
                   spec16["original"]["source_commit"],spec16["original_policy_sha256"])
    earliest_leaves = earliest.validate_contracts(rr7,rr7["policy.json"],rr7["runtime.json"],
                                                  rr9["policy.json"])
    validate_stage(rr9["complete_resume/receipt.json"],earliest,rr9["policy.json"],
                   earliest_leaves,spec9["original"]["source_commit"],
                   spec9["original_policy_sha256"])
    for name,leaf in leaves.items():
        expected = dict(leaf,native_verification="original_four_actions_reused",
            original_run=leaf.get("original_run",spec18["original"]["run_id"]),
            receipt="complete_resume/original/"+leaf["receipt"])
        need(full["targets"][name] == expected, "original eighteen accepted contracts retained")

    views = {}
    for name in cfg["modules"]:
        if name == LAST:
            view, current, old_policy = dest,records,old
            leaf = full["targets"][name]
            receipt = leaf["receipt"]
            need(receipt == "targets/18_AZeroHighGTrapBoundary/execution.json",
                 "fixed final native receipt")
            pin = {"target_receipt":"targets/18_AZeroHighGTrapBoundary/target-0.json",
                   "local_receipt":receipt}
        else:
            pin = spec18["targets"][name]
            if name in earliest.MODULES:
                view, current = dir7,rr7
            elif name in earlier.MODULES:
                view, current = dir9,rr9
            elif name in final.PRIOR_MODULES:
                view, current = dir16,rr16
            else:
                view, current = dir18,rr18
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
        "original_contracts_authenticated":19,"repeated_native_actions":0}

def prepare(root, out, policy, archive_helper, reader, packages, create):
    cfg = policy["suffix_package"]
    text,binary = fixed_members()
    need(len(text) == 18 and len(binary) == 2 and set(cfg["files"]) == text|binary,
         "fixed completed suffix original output scope")
    folder = out/"accepted_packages/Suffix19"
    dest, archive = folder/"original", folder/"original-outputs.zip"
    if create:
        folder.mkdir(parents=True)
        dest.mkdir()
    loader = archive_helper.load_module
    final = loader(root/FINAL_VALIDATOR,FINAL_SHA,"unchanged_suffix19_origin_checker")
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
             "exact complete suffix transport")
        archive.write_bytes(raw)
        archive.chmod(0o444)
        del raw
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == cfg["transport"]["artifact_bytes"] and
         digest(archive) == cfg["transport"]["artifact_sha256"],
         "unchanged complete suffix transport")
    packages.unpack_fixed(archive,dest,cfg["files"],create)
    packages.validate_export(dest,cfg,final.check_api)
    utility = loader(root/policy["utility_path"],policy["utility_sha256"],"unchanged_suffix19_axiom_reader")
    return contract(root,dest,cfg,policy,packages,loader,utility,create)
