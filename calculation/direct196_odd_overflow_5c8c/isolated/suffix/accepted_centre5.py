#!/usr/bin/env python3
"""Authenticate five original centre-loop contracts and select only LowG; run no Lean."""
import hashlib, json
from pathlib import Path

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/centre_loop"
FINAL_VALIDATOR = CONTROL + "/resume_five.py"
FINAL_SHA = "70f0ecb7cc9f7f3bb1e066281c1ac91f89471f63d21f9f15394b84c623ca4036"
TWO_VALIDATOR = CONTROL + "/resume_final.py"
TWO_SHA = "0567246e183ad080b1e38122dff2925266408933e9c510d1b2ddd0514b59881f"
ONE_VALIDATOR = CONTROL + "/resume_completed.py"
ONE_SHA = "3fb94263bf519cbc0ed74e395ec72cb85889fe38ff72a3e0874bb4b815d320fe"
VALIDATION_POLICY = "calculation/direct196_odd_overflow_5c8c/isolated/suffix/centre_validation_policy.json"
VALIDATION_SHA = "49512848a5416362101db55317e6ed6323e4202bd13534e7c33782d8af37dc30"
SELECTED = ("P196.Direct196Overflow.AZeroLowGSmallDelay",)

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

def check_nested(archive, spec, files):
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == spec["transport"]["artifact_bytes"] and
         digest(archive) == spec["transport"]["artifact_sha256"],
         "exact original nested archive bytes")
    need(set(spec["files"]) == files, "complete fixed nested member scope")

def export_config(spec):
    return {"original":spec["original"],"files":spec["files"],
        "prefix":"centreloop-isolated/","export_status":"EXACT_PARTIAL_RUN_OUTPUTS_EXTRACTED"}

def validation_policy(root, cfg, policy, loader):
    need(cfg["label"] == "Centre5" and cfg["selected_inputs"] == list(SELECTED) and
         policy["required_centre_modules"] == list(SELECTED) and
         cfg["expected_original_inputs"] == 8 and
         cfg["expected_original_completed_endpoints"] == 12 and
         cfg["validation_policy_path"] == VALIDATION_POLICY and
         cfg["validation_policy_sha256"] == VALIDATION_SHA,
         "one selected input from five original contracts")
    for path,wanted in ((FINAL_VALIDATOR,FINAL_SHA),(TWO_VALIDATOR,TWO_SHA),
                        (ONE_VALIDATOR,ONE_SHA),(VALIDATION_POLICY,VALIDATION_SHA)):
        need(policy["program_sha256"][path] == wanted and
             (root/path).is_file() and not (root/path).is_symlink() and
             digest(root/path) == wanted, "unchanged original five-contract validation input")
    validation = jread(root/VALIDATION_POLICY)
    spec = validation["resume_five"]
    for key in ("modules","source_repairs","original","transport","original_policy_sha256",
                "original_execution_sha256","files","targets","expected_original_targets"):
        need(cfg[key] == spec[key], "exact reviewed original binding descriptor: " + key)
    final = loader(root/FINAL_VALIDATOR,FINAL_SHA,"unchanged_original_centre5_validator")
    previous = final.load_previous(root,validation)
    earliest = previous.load_previous(root,validation)
    need(cfg["modules"] == list(final.MODULES) and len(cfg["modules"]) == 5 and
         SELECTED[0] in cfg["modules"], "fixed five original completed modules")
    return validation,final,previous,earliest

def contract(root, dest, cfg, policy, packages, loader, utility, create,
             validation, final, previous, earliest):
    records = {name:jread(dest/name) for name in cfg["files"] if name.endswith(".json")}
    old, full, runtime = records["policy.json"],records["execution.json"],records["runtime.json"]
    for filename,key in (("policy.json","original_policy_sha256"),
                         ("execution.json","original_execution_sha256"),
                         ("runtime.json","original_runtime_sha256"),
                         ("accepted_inputs.json","original_input_map_sha256")):
        need(digest(dest/filename) == cfg[key], "exact original centre metadata: " + filename)
    packages.check_environment(runtime,old,policy)
    need(old["isolated_packages"] == policy["isolated_packages"] and
         old["global_original"] == policy["global_original"] and
         len(records["accepted_inputs.json"]) == 8 and
         set(records["accepted_inputs.json"]) == set(old["required_original_modules"]),
         "original complete eight-input package bindings")
    need(all(records["original_pins.json"][key] == policy["original"][key]
             for key in ("zip_sha256","report_sha256","manifest_sha256","binding_sha256",
                         "ledger_sha256","source_commit","run_id")),
         "same authenticated original History metadata")

    spec2 = old["resume_final"]
    need(spec2 == validation["resume_final"], "same exact earlier-two descriptor")
    previous.check_transport_spec(spec2["transport"])
    text2,binary2 = previous.fixed_members()
    need(len(text2) == 19 and len(binary2) == 2, "fixed earlier-two member scope")
    archive2 = dest/"complete_resume/original-outputs.zip"
    check_nested(archive2,spec2,text2|binary2)
    dir2 = dest.parent/"nested_two"
    if create:
        dir2.mkdir()
    rr2 = packages.unpack_fixed(archive2,dir2,spec2["files"],create)
    packages.validate_export(dir2,export_config(spec2),final.check_api)
    need(digest(dir2/"policy.json") == spec2["original_policy_sha256"] and
         digest(dir2/"execution.json") == spec2["original_execution_sha256"],
         "exact earlier-two policy and incomplete execution")

    spec1 = rr2["policy.json"]["resume_completed"]
    need(spec1 == old["resume_completed"] == validation["resume_completed"],
         "same exact earliest descriptor")
    text1,binary1 = earliest.fixed_members()
    need(len(text1) == 18 and len(binary1) == 1, "fixed earliest member scope")
    archive1 = dir2/"complete_resume/original-outputs.zip"
    check_nested(archive1,spec1,text1|binary1)
    dir1 = dest.parent/"nested_one"
    if create:
        dir1.mkdir()
    rr1 = packages.unpack_fixed(archive1,dir1,spec1["files"],create)
    packages.validate_export(dir1,export_config(spec1),final.check_api)
    need(digest(dir1/"policy.json") == spec1["original_policy_sha256"] and
         (dest/"accepted_inputs.json").read_bytes() ==
         (dir2/"accepted_inputs.json").read_bytes() ==
         (dir1/"accepted_inputs.json").read_bytes(),
         "same eight original input bytes across three attempts")
    leaves = final.validate_contracts(records,old,runtime,validation,
                                      rr2,previous,rr1,earliest)
    need(list(leaves) == cfg["modules"] and full["targets"] == leaves and
         full["targets"] == cfg["expected_original_targets"] and
         sum(len(x["endpoints"]) for x in leaves.values()) == 12,
         "exact five original complete contracts with whole failure retained")
    views = {}
    for name in cfg["modules"]:
        pin = cfg["targets"][name]
        if name in previous.PRIOR_MODULES:
            view,current = dir1,rr1
        elif name in final.PRIOR_MODULES:
            view,current = dir2,rr2
        else:
            view,current = dest,records
        original = current["policy.json"]
        b,leaf = original["targets"][name],leaves[name]
        need(b == old["targets"][name], "exact accepted source/import/type binding")
        native,local = current[pin["target_receipt"]],current[pin["local_receipt"]]
        axioms = packages.native_actions(name,native,local,original,current["runtime.json"],
                                          view,utility)
        need(leaf["source_sha256"] == native["source_sha256"] == b["source_sha256"] and
             leaf["object_sha256"] == native["object_sha256"] == pin["object_sha256"] and
             leaf["full_type_audit_sha256"] == b["audit_sha256"] == pin["audit_sha256"] and
             leaf["endpoints"] == b["endpoints"] and leaf["axioms"] == axioms and
             digest(view/pin["local_receipt"]) == leaf["receipt_sha256"],
             "exact original four-action accepted contract")
        need(digest(view/pin["source_member"]) == leaf["source_sha256"] and
             digest(view/pin["object_member"]) == leaf["object_sha256"] and
             digest(view/pin["audit_source"]) == leaf["full_type_audit_sha256"],
             "original accepted source object and complete expected-type bytes")
        views[name] = view
    return {"policy":old,"execution":full,"runtime":runtime,
        "inputs":records["accepted_inputs.json"],"directory":dest,"directories":views,
        "original_contracts_authenticated":5,"repeated_native_actions":0,
        "original_whole_gate_status":"FAILED_INCOMPLETE"}

def prepare(root, out, policy, archive_helper, reader, packages, create):
    cfg = policy["centre_loop_package"]
    loader = archive_helper.load_module
    validation,final,previous,earliest = validation_policy(root,cfg,policy,loader)
    text,binary = final.fixed_members()
    need(len(text) == 37 and len(binary) == 4 and set(cfg["files"]) == text|binary,
         "fixed original five-contract output scope")
    folder = out/"accepted_packages/Centre5"
    dest,archive = folder/"original",folder/"original-outputs.zip"
    if create:
        folder.mkdir(parents=True)
        dest.mkdir()
    api = "https://api.github.com/repos/" + policy["repository"]
    origins = {"original":cfg["original"],"transport":cfg["transport"],
        "prior-original":validation["resume_final"]["original"],
        "prior-transport":validation["resume_final"]["transport"],
        "earliest-original":validation["resume_completed"]["original"],
        "earliest-transport":validation["resume_completed"]["transport"]}
    for kind,expected in origins.items():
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
    final.check_transport_spec(cfg["transport"])
    if create:
        raw = reader.get(api+"/actions/artifacts/"+str(cfg["transport"]["artifact_id"])+"/zip")
        need(len(raw) == cfg["transport"]["artifact_bytes"] and
             hashlib.sha256(raw).hexdigest() == cfg["transport"]["artifact_sha256"],
             "exact complete five-contract transport")
        archive.write_bytes(raw)
        archive.chmod(0o444)
        del raw
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == cfg["transport"]["artifact_bytes"] and
         digest(archive) == cfg["transport"]["artifact_sha256"],
         "unchanged complete five-contract transport")
    packages.unpack_fixed(archive,dest,cfg["files"],create)
    packages.validate_export(dest,export_config(cfg),final.check_api)
    utility = loader(root/policy["utility_path"],policy["utility_sha256"],
                      "unchanged_centre5_axiom_reader")
    return contract(root,dest,cfg,policy,packages,loader,utility,create,
                    validation,final,previous,earliest)
