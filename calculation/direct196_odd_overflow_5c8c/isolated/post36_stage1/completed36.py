#!/usr/bin/env python3
"""Authenticate all 36 original post17 contracts; select eleven inputs without Lean."""
import hashlib, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
NESTED_MEMBER = "complete_resume/original-outputs.zip"
NESTED_BYTES = 18797714
NESTED_SHA = "5ba9ff56320e0b13dbc0b2eb0763333e511d7fb17df660d467217e07486e3693"
TRANSPORT_BYTES = 19449298
TRANSPORT_SHA = "533b408d08a6537f6943da47379a8b4b3e52197916318bf1905e51e2e85a865a"
LAYERS = ["resume_thirty_three","resume_thirty","resume_twenty_six","resume_twenty_five","resume_twenty_four","resume_twenty_three","resume_twenty_one","resume_twenty","resume_eighteen","resume_fourteen","resume_five","resume_completed"]
API_LABELS = ("original","close","near","newest","latest","immediate",
              "preceding","prior","recent","earlier","older","earliest")
SELECTED = ["P196.Direct196Overflow.AZeroLowGThirdNine","P196.Direct196Overflow.AZeroBalanceZeroNext","P196.Direct196Overflow.AZeroUpperResetExclusion","P196.Direct196Overflow.AZeroLowHUpperNine","P196.Direct196Overflow.AZeroLowHDoubleNine","P196.Direct196Overflow.AZeroLowHUpperFour","P196.Direct196Overflow.AZeroHighIResetNext","P196.Direct196Overflow.AZeroHighIResetFourContinuation","P196.Direct196Overflow.AZeroFourFollowerZero","P196.Direct196Overflow.AZeroZeroDelayFourteen","P196.Direct196Overflow.AZeroFourteenNineNext"]

def need(ok, message):
    if not ok:
        raise ValueError(message)

def unpack_exact_outer_container(archive, dest, files, create, packages):
    need, checked_name = packages.need, packages.checked_name
    digest, jread = packages.digest, packages.jread
    META, CHUNK = packages.META, packages.CHUNK
    need(files.get(NESTED_MEMBER) == {"bytes": NESTED_BYTES, "sha256": NESTED_SHA},
         "one exact historical container pin")
    expected = set(files) | set(META)
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        names = [i.filename for i in infos]
        need(len(names) <= 250 and len(names) == len(set(names)) and
             {i.filename for i in infos if not i.is_dir()} == expected and
             sum(i.file_size for i in infos) <= 128*CHUNK, "complete bounded unique package")
        for name in sorted(expected):
            checked_name(name)
            info = z.getinfo(name)
            limit = 16*CHUNK if name.endswith((".olean", ".zip")) else CHUNK
            if name == NESTED_MEMBER:
                need(info.file_size == NESTED_BYTES, "exact historical container size")
                limit = NESTED_BYTES
            need(info.file_size <= limit and not info.is_dir(), "bounded original member")
            path = dest / name
            if create:
                path.parent.mkdir(parents=True, exist_ok=True)
                with z.open(name) as source, path.open("xb") as output:
                    total, h = 0, hashlib.sha256()
                    for block in iter(lambda: source.read(CHUNK), b""):
                        total += len(block)
                        need(total <= info.file_size, "declared original member size")
                        h.update(block)
                        output.write(block)
                need(total == info.file_size, "complete original member")
                path.chmod(0o444)
            else:
                need(path.is_file() and not path.is_symlink(), "saved original member")
                h = hashlib.sha256()
                with z.open(name) as source:
                    for block in iter(lambda: source.read(CHUNK), b""):
                        h.update(block)
                need(path.stat().st_size == info.file_size and digest(path) == h.hexdigest(),
                     "saved original bytes unchanged")
            if name in files:
                need(path.stat().st_size == files[name]["bytes"] and
                     digest(path) == files[name]["sha256"], "exact original file pin: "+name)
            if name == NESTED_MEMBER:
                need(path.stat().st_size == NESTED_BYTES and digest(path) == NESTED_SHA,
                     "exact immutable historical container bytes")
    return {name:jread(dest/name) for name in files if name.endswith(".json")}


def check_spec(cfg):
    need(cfg["transport"]["artifact_bytes"] == TRANSPORT_BYTES and
         cfg["transport"]["artifact_sha256"] == TRANSPORT_SHA and
         cfg["files"].get(NESTED_MEMBER) == {"bytes":NESTED_BYTES,"sha256":NESTED_SHA},
         "two exact reviewed completed containers")
    need(cfg["selected_modules"] == SELECTED and cfg["legacy_layer_keys"] == LAYERS and
         len(cfg["files"]) == 40 and cfg["original_total_modules"] == 36 and
         cfg["original_total_full_assertions"] == 62 and cfg["original_total_actions"] == 144 and
         cfg["selected_total_modules"] == 11 and cfg["native_actions_repeated"] == 0,
         "fixed 36 originals and eleven selected inputs")
    need(cfg["export_status"] == "EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED" and
         cfg["prefix"] == "post17-36-isolated/" and
         cfg["canonical_full_gate_pass"] is False and cfg["p196_status"] == "UNDECIDED",
         "original completed isolated scope")

def load_layers(root, old, common):
    module = common.load(root,common.OLD_RESUME,common.OLD_RESUME_SHA,
                         "unchanged_final_thirty_three_validator")
    result = []
    for i,key in enumerate(LAYERS):
        need(len(module.MODULES) == len(old[key]["modules"]) and
             list(module.MODULES) == old[key]["modules"], "exact old layer module order")
        result.append((key,module))
        if i+1 < len(LAYERS):
            module = module.load_previous(root,old)
    return result

def origins(old):
    result = []
    for key,label in zip(LAYERS,API_LABELS):
        for kind in ("original","transport"):
            actual = kind if label == "original" else label + "-" + kind
            result.append((actual,old[key][kind]))
    return result

def collect_api(reader, directory, label, cfg, check):
    api = "https://api.github.com/repos/taco-jpg/p196-algorithm"
    got = {}
    for kind,suffix in (("artifact","/actions/artifacts/"+str(cfg["artifact_id"])),
                        ("run","/actions/runs/"+str(cfg["run_id"])),
                        ("job","/actions/jobs/"+str(cfg["job_id"]))):
        raw = reader.get(api+suffix)
        need(len(raw) <= 1048576, "bounded original API metadata")
        target = directory/("api-"+label+"-"+kind+".json")
        with target.open("xb") as stream:
            stream.write(raw)
        target.chmod(0o444)
        got[kind] = json.loads(raw)
    check(got["artifact"],got["run"],got["job"],cfg)

def check_api_saved(directory, label, cfg, check, common):
    check(common.jread(directory/("api-"+label+"-artifact.json")),
          common.jread(directory/("api-"+label+"-run.json")),
          common.jread(directory/("api-"+label+"-job.json")),cfg)

def restore_tree(root, legacy, old, common, create):
    layers = load_layers(root,old,common)
    packages = layers[0][1].load_packages(root,old)
    base, views = legacy, {}
    for i,(key,module) in enumerate(layers):
        spec = old[key]
        archive, dest = base/"complete_resume/original-outputs.zip",base/"complete_resume/original"
        need(archive.is_file() and not archive.is_symlink() and
             archive.stat().st_size == spec["transport"]["artifact_bytes"] and
             common.digest(archive) == spec["transport"]["artifact_sha256"],
             "exact nested original archive: "+key)
        text,binary = module.fixed_members()
        need(set(spec["files"]) == text|binary, "unchanged original member allowlist")
        if create:
            need(not dest.exists() and not dest.is_symlink(), "fresh nested original directory")
            dest.mkdir(parents=True)
        if i == 0:
            records = module.unpack_exact_outer_container(archive,dest,spec["files"],create,packages)
        else:
            records = packages.unpack_fixed(archive,dest,spec["files"],create)
        need(common.digest(dest/"policy.json") == spec["original_policy_sha256"],
             "exact original policy at each layer")
        if "original_execution_sha256" in spec:
            need(common.digest(dest/"execution.json") == spec["original_execution_sha256"],
                 "exact original execution at each layer")
        packages.validate_export(dest,layers[0][1].export_config(spec),module.check_api)
        if i+1 < len(layers):
            nextkey = LAYERS[i+1]
            need(records["policy.json"][nextkey] == old[nextkey],
                 "unchanged next original descriptor")
        for name in module.MODULES:
            views[name] = dest
        base = dest
    return layers,views

def check_complete_records(records, old, cfg, prior, old_resume):
    full = records["execution.json"]
    order = old["target_order"]
    need(len(order) == 36 and full["target_order"] == full["completed_targets"] ==
         full["completed_full_type_audits"] == order and
         full["status"] == "ISOLATED_ACCEPTANCE" and full["targets"] == cfg["original_targets"],
         "all 36 original complete contracts")
    need(full["source_commit"] == cfg["original"]["source_commit"] and
         str(full["run_id"]) == str(cfg["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == cfg["original_policy_sha256"] and
         full["fresh_native_modules"] == order[33:] and full["reused_native_modules"] == order[:33] and
         full["fresh_native_targets"] == 3 and full["reused_native_targets"] == 33 and
         full["endpoint_count"] == 62 and full["full_type_audit_count"] == 36 and
         full["nonempty_full_type_audit_count"] == 36 and
         full["zero_endpoint_support_import_audit_count"] == 0 and
         full["new_mathematical_module_count"] == 33 and full["new_mathematical_endpoint_count"] == 58 and
         full["cumulative_source_successor_count"] == 3 and
         full["retained_previous_endpoint_count"] == 4 and
         full["context_revalidation_module_count"] == full["context_revalidation_endpoint_count"] == 0 and
         full["accepted_inputs"] == 314 and full["p196_status"] == "UNDECIDED",
         "exact original final source, action and assertion accounting")
    need(full["canonical_full_gate_pass"] is False and full["native_ledger_entries_created"] is False and
         full["accepted_dependency_compilation"] is False and
         full["accepted_dependency_replay"] is False, "no canonical or repeated-proof promotion")
    need(list(prior) == order[:33], "same thirty-three original predecessors")
    for name,leaf in prior.items():
        expected = dict(leaf,native_verification="original_four_actions_reused",
            original_run=leaf.get("original_run",old["resume_thirty_three"]["original"]["run_id"]),
            receipt="complete_resume/original/"+leaf["receipt"])
        need(full["targets"][name] == expected, "unchanged original predecessor binding")
    expected = old_resume.stage_record(old,prior)
    expected["source_commit"] = cfg["original"]["source_commit"]
    expected["policy_sha256"] = cfg["original_policy_sha256"]
    need(records["complete_resume/receipt.json"] == expected,
         "original final staging receipt and original native origins")
    return full["targets"]

def check_native_record(name,native,local,old,runtime,dest,utility,packages,leaf,common):
    axioms = packages.native_actions(name,native,local,old,runtime,dest,utility)
    index = old["target_order"].index(name)
    prefix = "targets/"+str(index).zfill(2)+"_"+name.rsplit(".",1)[1]+"/"
    b = old["targets"][name]
    need(native["source_sha256"] == leaf["source_sha256"] == b["source_sha256"] and
         native["object_sha256"] == leaf["object_sha256"] and
         native["endpoints"] == leaf["endpoints"] == b["endpoints"] and
         axioms == leaf["axioms"] and
         leaf["full_type_audit_sha256"] == b["audit_sha256"] and
         leaf["receipt"] == prefix+"execution.json" and
         leaf["receipt_sha256"] == common.digest(dest/(prefix+"execution.json")),
         "same original final-three receipt, source, object and full-type binding")
    return axioms

def stage_record(policy,cfg,selected):
    return {"status":"ORIGINAL_36_AUTHENTICATED_11_SELECTED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":os.environ["PINS_SHA256"],
        "original_run":cfg["original"]["run_id"],"transport_run":cfg["transport"]["run_id"],
        "original_total_modules":36,"original_total_full_assertions":62,
        "original_total_actions":144,"selected_modules":SELECTED,
        "bindings":{n:x["binding"] for n,x in selected.items()},
        "native_phases_repeated":False,"full_type_audits_repeated":False,
        "Lean_invocations":0,"ledger_writes":0,"traces_created":False,
        "new_mathematical_acceptance_claimed":False,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED"}

def validate(root,out,policy,old,common,receipt_required=True):
    cfg = common.jread(common.pinned(root,policy["completed36_file"],policy["completed36_sha256"]))
    check_spec(cfg)
    base,original,legacy = out/"completed36",out/"completed36/original",out/"original_post17"
    archive = base/"original-outputs.zip"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == TRANSPORT_BYTES and common.digest(archive) == TRANSPORT_SHA,
         "exact final original36 archive")
    layers,views = restore_tree(root,legacy,old,common,False)
    old_resume = layers[0][1]
    packages = old_resume.load_packages(root,old)
    records = unpack_exact_outer_container(archive,original,cfg["files"],False,packages)
    packages.validate_export(original,cfg,old_resume.check_api)
    for label in ("original","transport"):
        check_api_saved(base,label,cfg[label],old_resume.check_api,common)
    for label,spec in origins(old):
        check_api_saved(legacy/"complete_resume",label,spec,old_resume.check_api,common)
    need(common.digest(original/"policy.json") == cfg["original_policy_sha256"] ==
         common.OLD_POLICY_SHA and records["policy.json"] == old and
         common.digest(original/"execution.json") == cfg["original_execution_sha256"] and
         common.digest(original/"accepted_inputs.json") == cfg["original_accepted_inputs_sha256"] and
         (original/"accepted_inputs.json").read_bytes() == (legacy/"accepted_inputs.json").read_bytes(),
         "same final original policy and all 314 input bindings")
    packages.check_environment(records["runtime.json"],old,old)
    prior = old_resume.validate_saved(root,legacy,old,object_required=False)
    leaves = check_complete_records(records,old,cfg,prior,old_resume)
    utility = common.load(root,old["utility_path"],old["utility_sha256"],"unchanged_four_action_audit")
    for index,name in enumerate(old["target_order"][33:],start=33):
        b = old["targets"][name]
        prefix = "targets/"+str(index).zfill(2)+"_"+name.rsplit(".",1)[1]+"/"
        local = records[prefix+"execution.json"]
        native = records[prefix+"target-0.json"]
        leaf = leaves[name]
        axioms = check_native_record(name,native,local,old,records["runtime.json"],
                                     original,utility,packages,leaf,common)
        need(leaf == {"status":"ISOLATED_ACCEPTANCE","verification_role":b["verification_role"],
             "new_mathematical_credit":bool(b["new_endpoints"]),
             "new_module_name":name in old["new_mathematical_modules"],
             "new_endpoints":b["new_endpoints"],"retained_endpoints":b["retained_endpoints"],
             "source_sha256":b["source_sha256"],
             "object_sha256":common.digest(original/"payload"/b["object"]),
             "endpoints":b["endpoints"],"axioms":axioms,
             "full_type_audit_sha256":b["audit_sha256"],"receipt":prefix+"execution.json",
             "receipt_sha256":common.digest(original/(prefix+"execution.json"))},
             "exact final-three original source/object/four-action receipt")
        need(common.digest(original/"payload"/b["source"]) == b["source_sha256"] ==
             common.digest(root/b["source_file"]) and
             common.digest(original/("audits/"+name.rsplit(".",1)[1]+".lean")) == b["audit_sha256"] ==
             common.digest(root/b["audit_file"]), "original final-three source and full type")
        views[name] = original
    selected = {}
    selected_pins = {b["module"]:b for b in cfg["selected_bindings"]}
    need(list(selected_pins) == SELECTED and len(views) == 36, "exact selected original module set")
    for name in SELECTED:
        pin,b,leaf,view = selected_pins[name],old["targets"][name],leaves[name],views[name]
        source,obj = view/"payload"/b["source"],view/"payload"/b["object"]
        need(common.digest(source) == pin["source_sha256"] == leaf["source_sha256"] and
             common.digest(obj) == pin["object_sha256"] == leaf["object_sha256"] and
             pin["audit_sha256"] == leaf["full_type_audit_sha256"] and
             pin["endpoints"] == leaf["endpoints"] and pin["axioms"] == leaf["axioms"] and
             pin["original_receipt"] == leaf["receipt"] and
             pin["original_receipt_sha256"] == leaf["receipt_sha256"] and
             pin["original_run_id"] == leaf.get("original_run",cfg["original"]["run_id"]),
             "exact selected original source, object, complete type and native origin")
        binding = {"source":b["source"],"source_sha256":pin["source_sha256"],
            "object":b["object"],"object_sha256":pin["object_sha256"],"imports":b["imports"],
            "acceptance_source":"original_Post17_36_isolated_contract",
            "original_run":pin["original_run_id"],
            "original_full_type_audit_sha256":pin["audit_sha256"],
            "original_receipt":pin["original_receipt"],
            "original_receipt_sha256":pin["original_receipt_sha256"],
            "original_stored_kernel_key":None,"original_trace":None,
            "new_compilation":False,"new_replay":False}
        selected[name] = {"binding":binding,"source":source,"object":obj}
    record = stage_record(policy,cfg,selected)
    if receipt_required:
        need(common.jread(base/"staging_receipt.json") == record, "unchanged selected original staging")
    return {"selected":selected,"receipt":record}

def prepare(root,out,policy,old,reader,common):
    cfg = common.jread(common.pinned(root,policy["completed36_file"],policy["completed36_sha256"]))
    check_spec(cfg)
    base,legacy = out/"completed36",out/"original_post17"
    need(not base.exists() and not (legacy/"complete_resume").exists(), "fresh completed36 restoration")
    base.mkdir()
    (legacy/"complete_resume").mkdir()
    layers = load_layers(root,old,common)
    old_resume = layers[0][1]
    for label in ("original","transport"):
        collect_api(reader,base,label,cfg[label],old_resume.check_api)
    for label,spec in origins(old):
        collect_api(reader,legacy/"complete_resume",label,spec,old_resume.check_api)
    raw = reader.get("https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"+
                     str(cfg["transport"]["artifact_id"])+"/zip")
    need(len(raw) == TRANSPORT_BYTES and hashlib.sha256(raw).hexdigest() == TRANSPORT_SHA,
         "fixed complete original36 transport bytes")
    archive = base/"original-outputs.zip"
    with archive.open("xb") as stream:
        stream.write(raw)
    archive.chmod(0o444)
    del raw
    original = base/"original"
    original.mkdir()
    packages = old_resume.load_packages(root,old)
    unpack_exact_outer_container(archive,original,cfg["files"],True,packages)
    common.copy_exact(original/NESTED_MEMBER,legacy/NESTED_MEMBER,NESTED_SHA)
    restore_tree(root,legacy,old,common,True)
    result = validate(root,out,policy,old,common,False)
    common.atomic(base/"staging_receipt.json",result["receipt"])
    return result
