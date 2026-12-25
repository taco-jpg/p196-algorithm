#!/usr/bin/env python3
"""Authenticate all seventeen original nine-run contracts; select ten unchanged inputs."""
import hashlib, json
from pathlib import Path

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/nine_runs"
FINAL_VALIDATOR = CONTROL + "/resume_fifteen.py"
FINAL_SHA = "aa11222e47db76c2e334a32ed4c986aeb6d27b52bec32a266067959d0bf9c73c"
LAST = (
    "P196.Direct196Overflow.AZeroNineRunFour",
    "P196.Direct196Overflow.AZeroNineRunParity",
)
SELECTED = (
    "P196.Direct196Overflow.AZeroNineRoom",
    "P196.Direct196Overflow.AZeroNineRunExit",
    "P196.Direct196Overflow.AZeroNineBalance",
    "P196.Direct196Overflow.AZeroNineRunBalance",
    "P196.Direct196Overflow.AZeroBalanceFiveExit",
    "P196.Direct196Overflow.AZeroNineRunSuffix",
    "P196.Direct196Overflow.AZeroBalanceFourEvenCenter",
    "P196.Direct196Overflow.AZeroBalanceFourExit",
    "P196.Direct196Overflow.AZeroNineRunFour",
    "P196.Direct196Overflow.AZeroNineRunParity",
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
    text = {"execution.json","accepted_inputs.json","policy.json","intake.json",
        "accepted_input_origin_receipt.json","runtime.json","original_pins.json",
        "parsed_imports.json","complete_resume/receipt.json"}
    binary = {"complete_resume/original-outputs.zip"}
    for index,name in enumerate(LAST,start=15):
        short = name.rsplit(".",1)[1]
        prefix = "targets/" + str(index).zfill(2) + "_" + short + "/"
        text.update({"audits/"+short+".lean",
            "payload/sources/P196/Direct196Overflow/"+short+".lean"})
        text.update(prefix+x for x in ("target-0.json","execution.json","strict-build-0.log",
            "official-same-object-replay-0.log","audit-imported-endpoints-0.log",
            "AuditTarget0.lean","explicit-full-type-and-axiom-audit.log"))
        binary.add("payload/lib/P196/Direct196Overflow/"+short+".olean")
    return text,binary

def validate_acceptance(full, old, cfg, policy, prior_modules):
    order = list(prior_modules) + list(LAST)
    need(cfg["label"] == "NineRuns17" and cfg["modules"] == order and
         cfg["selected_inputs"] == list(SELECTED) and
         policy["required_nine_modules"] == list(SELECTED) and
         cfg["expected_original_inputs"] == 17 and
         cfg["expected_original_endpoints"] == 28, "fixed complete and selected original scopes")
    need(full["status"] == "ISOLATED_ACCEPTANCE" and
         full["source_commit"] == cfg["original"]["source_commit"] and
         str(full["run_id"]) == str(cfg["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == cfg["original_policy_sha256"] and
         full["utility_sha256"] == policy["utility_sha256"], "exact completed original nine-run identity")
    need(full["target_order"] == old["target_order"] == order and
         full["completed_targets"] == order and full["completed_full_type_audits"] == order and
         full["targets"] == cfg["expected_original_targets"] and
         set(full["targets"]) == set(order), "all seventeen exact completed original contracts")
    need(full["accepted_inputs"] == 17 and full["accepted_provenance_counts"] == {
             "original_history_native_ledger":4,"original_Follower11_isolated_contract":2,
             "original_Local18_isolated_contract":5,"original_CentreLoop_isolated_contract":1,
             "original_Suffix19_isolated_contract":5} and
         full["endpoint_count"] == 28 and full["full_type_audit_count"] == 17 and
         full["nonempty_full_type_audit_count"] == 17 and
         full["zero_endpoint_support_import_audit_count"] == 0 and
         full["new_mathematical_module_count"] == 17 and
         full["new_mathematical_endpoint_count"] == 28 and
         full["context_revalidation_module_count"] == 0 and
         full["context_revalidation_endpoint_count"] == 0 and
         full["new_mathematical_targets"] == old["new_mathematical_modules"] == order and
         full["context_revalidation_targets"] == old["context_revalidation_modules"] == [],
         "original complete source/type accounting")
    need(full["reused_native_modules"] == list(prior_modules) and
         full["fresh_native_modules"] == list(LAST) and
         full["reused_native_targets"] == full["reused_full_type_audit_count"] == 15 and
         full["fresh_native_targets"] == full["fresh_full_type_audit_count"] == 2,
         "fifteen original contracts and two original final contracts")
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
        "prefix":"nine-runs17-isolated/","export_status":"EXACT_PARTIAL_RUN_OUTPUTS_EXTRACTED"}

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
         "unchanged original fifteen-contract validator")
    final = loader(root/FINAL_VALIDATOR,FINAL_SHA,"unchanged_original_nine15_validator")
    preceding = final.load_previous(root,policy)
    previous = preceding.load_previous(root,policy)
    recent = previous.load_previous(root,policy)
    earlier = recent.load_previous(root,policy)
    older = earlier.load_previous(root,policy)
    earliest = older.load_previous(root,policy)
    validate_acceptance(full,old,cfg,policy,final.MODULES)
    projected_local = dict(policy["local_carry_package"],
        selected_inputs=old["local_carry_package"]["selected_inputs"])
    projected_suffix = dict(policy["suffix_package"],
        selected_inputs=old["suffix_package"]["selected_inputs"])
    need(old["isolated_packages"] == policy["isolated_packages"] and
         old["global_original"] == policy["global_original"] and
         old["prior_acceptance"] == policy["prior_acceptance"] and
         old["centre_loop_package"] == policy["centre_loop_package"] and
         old["local_carry_package"] == projected_local and
         old["suffix_package"] == projected_suffix and
         old["local_carry_package"]["selected_inputs"] == [
             "P196.Direct196Overflow.AZeroBinaryTailForcing",
             "P196.Direct196Overflow.AZeroLowCarryPropagation",
             "P196.Direct196Overflow.AZeroAbsorbingHigh",
             "P196.Direct196Overflow.AZeroAbsorbingLow",
             "P196.Direct196Overflow.AZeroActualDualTrap"] and
         old["suffix_package"]["selected_inputs"] == [
             "P196.Direct196Overflow.AZeroHighGBinaryTail",
             "P196.Direct196Overflow.AZeroHighGTrapEntry",
             "P196.Direct196Overflow.AZeroLowGSuccessorControl",
             "P196.Direct196Overflow.AZeroLowGControlContinuation",
             "P196.Direct196Overflow.AZeroHighGTrapBoundary"] and
         len(records["accepted_inputs.json"]) == 17 and
         set(records["accepted_inputs.json"]) == set(old["required_original_modules"]),
         "original complete dependency package bindings")
    need(all(records["original_pins.json"][key] == policy["original"][key]
             for key in ("zip_sha256","report_sha256","manifest_sha256","binding_sha256",
                         "ledger_sha256","source_commit","run_id")),
         "same authenticated original History metadata")

    layers = (
        ("resume_fifteen",final,(22,2)),
        ("resume_fourteen",preceding,(22,2)),
        ("resume_thirteen",previous,(40,4)),
        ("resume_ten",recent,(31,3)),
        ("resume_eight",earlier,(31,3)),
        ("resume_six",older,(49,5)),
        ("resume_completed",earliest,(30,2)),
    )
    chain, parent_records, parent_dir = [],records,dest
    for key,validator,counts in layers:
        spec = parent_records["policy.json"][key]
        need(spec == old[key] and all(spec == rr["policy.json"][key] for _,rr,_ in chain),
             "same original historical descriptor: " + key)
        if validator is not earliest:
            validator.check_transport_spec(spec["transport"])
        folder = dest.parent/("nested_"+key.removeprefix("resume_"))
        rr = unpack_original(parent_dir/"complete_resume/original-outputs.zip",spec,
                             validator,folder,packages,create,counts)
        need((dest/"accepted_inputs.json").read_bytes() ==
             (folder/"accepted_inputs.json").read_bytes(),
             "same seventeen original input bytes across every native attempt")
        chain.append((folder,rr,validator))
        parent_records,parent_dir = rr,folder
    (dir15,rr15,_),(dir14,rr14,_),(dir13,rr13,_),(dir10,rr10,_),\
        (dir8,rr8,_),(dir6,rr6,_),(dir2,rr2,_) = chain
    leaves = final.validate_contracts(rr15,rr15["policy.json"],rr15["runtime.json"],old,
        rr14,preceding,rr13,previous,rr10,recent,rr8,earlier,rr6,older,rr2,earliest)
    validate_stage(records["complete_resume/receipt.json"],final,old,leaves,
                   cfg["original"]["source_commit"],cfg["original_policy_sha256"])
    for i,(folder,current,validator) in enumerate(chain[:-1]):
        next_validator = chain[i+1][2]
        stage_leaves = {name:leaves[name] for name in next_validator.MODULES}
        spec = old[layers[i][0]]
        validate_stage(current["complete_resume/receipt.json"],next_validator,
            current["policy.json"],stage_leaves,spec["original"]["source_commit"],
            spec["original_policy_sha256"])
    for name,leaf in leaves.items():
        expected = dict(leaf,native_verification="original_four_actions_reused",
            original_run=leaf.get("original_run",old["resume_fifteen"]["original"]["run_id"]),
            receipt="complete_resume/original/"+leaf["receipt"])
        need(full["targets"][name] == expected, "original fifteen accepted contracts retained")

    views = {}
    for name in cfg["modules"]:
        if name in LAST:
            view,current,old_policy = dest,records,old
            leaf = full["targets"][name]
            index = 15 + LAST.index(name)
            prefix = "targets/"+str(index).zfill(2)+"_"+name.rsplit(".",1)[1]+"/"
            need(leaf["receipt"] == prefix+"execution.json", "fixed final native receipt")
            pin = {"target_receipt":prefix+"target-0.json",
                   "local_receipt":prefix+"execution.json"}
        else:
            pin = old["resume_fifteen"]["targets"][name]
            matching = [(folder,rr) for folder,rr,validator in reversed(chain)
                        if name in validator.MODULES]
            need(bool(matching), "one original accepted source carrier")
            view,current = matching[0]
            old_policy,leaf = current["policy.json"],leaves[name]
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
        if name in LAST:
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
        "original_contracts_authenticated":17,"repeated_native_actions":0}

def prepare(root, out, policy, archive_helper, reader, packages, create):
    cfg = policy["nine_runs_package"]
    text,binary = fixed_members()
    need(len(text) == 27 and len(binary) == 3 and set(cfg["files"]) == text|binary,
         "fixed completed nine-run original output scope")
    folder = out/"accepted_packages/NineRuns17"
    dest, archive = folder/"original", folder/"original-outputs.zip"
    if create:
        folder.mkdir(parents=True)
        dest.mkdir()
    loader = archive_helper.load_module
    final = loader(root/FINAL_VALIDATOR,FINAL_SHA,"unchanged_nine17_origin_checker")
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
             "exact complete nine-run transport")
        archive.write_bytes(raw)
        archive.chmod(0o444)
        del raw
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == cfg["transport"]["artifact_bytes"] and
         digest(archive) == cfg["transport"]["artifact_sha256"],
         "unchanged complete nine-run transport")
    packages.unpack_fixed(archive,dest,cfg["files"],create)
    packages.validate_export(dest,cfg,final.check_api)
    utility = loader(root/policy["utility_path"],policy["utility_sha256"],"unchanged_nine17_axiom_reader")
    return contract(root,dest,cfg,policy,packages,loader,utility,create)
