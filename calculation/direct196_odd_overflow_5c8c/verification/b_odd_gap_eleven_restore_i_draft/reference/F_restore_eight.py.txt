#!/usr/bin/env python3
"""Authenticate eight original finite contracts before any new payload object copy."""
import hashlib, json, os
from pathlib import Path
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
PRIOR_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
ORIGINAL_OUT = Path("/home/runner/work/_temp/finite8-stage-isolated")
ACTION_NAMES = ("strict-build-0", "official-same-object-replay-0",
                "audit-imported-endpoints-0", "explicit-full-type-and-axiom-audit")
CACHE = "original_eight"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def same(left, right):
    return json.dumps(left,sort_keys=True,separators=(",",":")) == json.dumps(right,sort_keys=True,separators=(",",":"))

def fields(actual, expected, label):
    need(isinstance(actual,dict) and all(k in actual and same(actual[k],v)
         for k,v in expected.items()), label)

def node_for(index, name):
    return "targets/" + str(index).zfill(2) + "_" + name.rsplit(".",1)[1]

def prior_helper(root, common, policy):
    path = PRIOR_CONTROL+"/resume_four.py"
    return common.load(root,path,policy["program_sha256"][path],"unchanged_finite8_original_four_validator")

def load_descriptor(root, common, policy):
    common.scope(policy)
    cfg = policy["reuse_eight"]
    descriptor = common.jread(common.pinned(root,cfg["descriptor_file"],cfg["descriptor_sha256"]))
    fields(descriptor,{"schema":"p196.finite8.completed-eight-fixed-inputs.v1",
        "repository":policy["repository"],"completed_modules":cfg["completed_modules"]},
        "exact completed-eight input descriptor")
    need(len(descriptor["completed_modules"]) == 8 and
         set(descriptor["source_targets"]) == set(descriptor["completed_modules"]) and
         len(descriptor["text_pins"]) == 46 and len(descriptor["binary_pins"]) == 5 and
         len(descriptor["object_pins"]) == 8, "eight original contracts and fixed compact members")
    fields(descriptor["transport"],{"source_commit":cfg["transport_source_commit"],
        "run_id":cfg["transport_run_id"],"job_id":cfg["transport_job_id"],"run_attempt":1,
        "status":"completed","conclusion":"success","artifact_id":cfg["artifact_id"],
        "artifact_name":cfg["artifact_name"],"artifact_bytes":cfg["artifact_bytes"],
        "artifact_sha256":cfg["artifact_sha256"],"artifact_expired":False},
        "exact original-eight compact carrier")
    fields(descriptor["original_success"],{"source_commit":cfg["original_source_commit"],
        "run_id":cfg["original_run_id"],"job_id":cfg["original_job_id"],"run_attempt":1,
        "native_status":"ISOLATED_ACCEPTANCE"}, "exact original successful native run")
    need(cfg["fresh_modules"] == policy["target_order"][1:] and cfg["fresh_actions"] == 8 and
         cfg["fresh_mathematical_assertions"] == 9 and cfg["original_actions"] == 32 and
         cfg["original_mathematical_assertions"] == 19 and
         cfg["original_definition_signatures"] == 2 and
         cfg["original_definition_theorem_credit"] == 0 and
         cfg["accepted_original_context"] == 331, "original eight and two fresh target boundaries")
    need(descriptor["prior_four"]["completed_modules"] == descriptor["completed_modules"][:4] and
         descriptor["accepted323"]["sha256"] ==
            "269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4",
         "unchanged nested first-four and original323 authority")
    return descriptor

def archive_view(descriptor):
    return {"transport":descriptor["transport"],"text_pins":descriptor["text_pins"],
            "object_pins":descriptor["binary_pins"]}

def validate_texts(texts, descriptor):
    need(set(texts) == set(descriptor["text_pins"]) and len(texts) == 46,
         "exact 46 completed-eight original texts")
    for path,pin in descriptor["text_pins"].items():
        raw = texts[path]
        need(isinstance(raw,bytes) and len(raw) == pin["bytes"] <= 1048576 and
             sha(raw) == pin["sha256"], "exact original text: "+path)

def original_success_metadata(meta, descriptor):
    n = descriptor["original_success"]
    fields(meta["artifact"],{"id":n["artifact_id"],
        "name":"direct196-finite8-stage-isolated-"+str(n["run_id"])+"-1",
        "size_in_bytes":n["artifact_bytes"],"digest":"sha256:"+n["artifact_sha256"]},
        "original successful native artifact")
    fields(meta["artifact"]["workflow_run"],{"id":n["run_id"],"head_sha":n["source_commit"]},
        "original native artifact producer")
    fields(meta["run"],{"id":n["run_id"],"head_sha":n["source_commit"],"run_attempt":1,
        "status":"completed","conclusion":"success"}, "original successful native run")
    fields(meta["job"],{"id":n["job_id"],"run_id":n["run_id"],
        "status":"completed","conclusion":"success"}, "original successful native job")

def validate_new_contracts(texts, records, descriptor, audit_axioms):
    order = descriptor["completed_modules"]
    original, old = records["execution.json"], records["policy.json"]
    objects, origins = {}, {}
    for index, name in enumerate(order[4:], 4):
        binding = old["targets"][name]
        need(same(binding, descriptor["source_targets"][name]) and
             same(binding, old["targets"][name]), "unchanged original target contract: "+name)
        node = node_for(index, name)
        local = records[node+"/execution.json"]
        target = records[node+"/target-0.json"]
        leaf = original["targets"][name]
        fields(local, {"status":"ISOLATED_ACCEPTANCE", "completed_targets":[name]},
               "original complete local acceptance")
        need(set(local["targets"]) == {name} and same(local["targets"][name], target),
             "same original local and target-zero record")
        fields(target, {"status":"passed", "stage":"complete", "module":name,
            "source":str(ORIGINAL_OUT/"payload"/binding["source"]),
            "source_sha256":binding["source_sha256"],
            "object":str(ORIGINAL_OUT/"payload"/binding["object"]),
            "endpoints":binding["endpoints"], "completed_predecessors":[],
            "predecessor_objects":{}, "object_unchanged_after_replay":True,
            "strict_object_and_replayed_object_identical":True,
            "source_unchanged":True, "object_unchanged":True},
            "genuine one-target utility schema and same object")
        object_path = "payload/"+binding["object"]
        object_pin = descriptor["object_pins"][object_path]
        need(0 < object_pin["bytes"] <= 16*1048576 and
             target["object_sha256"] == object_pin["sha256"] == leaf["object_sha256"],
             "original object receipt identity")
        fields(leaf, {"status":"ISOLATED_ACCEPTANCE",
            "verification_role":binding["verification_role"],
            "new_mathematical_credit":bool(binding["new_endpoints"]),
            "definition_support_credit":bool(binding["definition_endpoints"]),
            "new_module_name":True, "definition_endpoints":binding["definition_endpoints"],
            "new_endpoints":binding["new_endpoints"], "retained_endpoints":[],
            "endpoints":binding["endpoints"], "source_sha256":binding["source_sha256"],
            "full_type_audit_sha256":binding["audit_sha256"],
            "receipt":node+"/execution.json",
            "receipt_sha256":sha(texts[node+"/execution.json"])},
            "exact original mathematical and definition credit")
        need(sha(texts["payload/"+binding["source"]]) == binding["source_sha256"] and
             sha(texts["audits/"+name.rsplit(".",1)[1]+".lean"]) == binding["audit_sha256"] and
             sha(texts[node+"/AuditTarget0.lean"]) == target["audit_source_sha256"],
             "exact source, complete audit and imported endpoint audit")
        actions = local["actions"]+[local["full_type_audit"]]
        need(len(local["actions"]) == 3 and len(actions) == 4 and
             same(local["actions"], [target["build"],target["replay"],target["endpoint_audit"]]),
             "original three phases and separate fourth full audit")
        compiler, checker = records["runtime.json"]["compiler"], records["runtime.json"]["checker"]
        commands = [
            [compiler,"-j1","-DwarningAsError=true","-o",
             str(ORIGINAL_OUT/"payload"/binding["object"]),str(ORIGINAL_OUT/"payload"/binding["source"])],
            [checker,name],
            [compiler,"-j1","-DwarningAsError=true",str(ORIGINAL_OUT/node/"AuditTarget0.lean")],
            [compiler,"-j1","-DwarningAsError=true",str(ORIGINAL_OUT/"audits"/(name.rsplit(".",1)[1]+".lean"))]]
        for action, action_name, command in zip(actions, ACTION_NAMES, commands):
            log = node+"/"+action_name+".log"
            fields(action, {"name":action_name, "command":command, "status":"passed", "exit_code":0,
                "wall_timeout":False, "cwd":str(ORIGINAL_OUT/"payload/sources"),
                "log":str(ORIGINAL_OUT/log), "log_sha256":sha(texts[log]),
                "LEAN_NUM_THREADS":"1", "LEAN_PATH":str(ORIGINAL_OUT/"payload/lib"),
                "cpu_limit_seconds":1200, "wall_limit_seconds":1200,
                "address_space_limit_bytes":8589934592}, "original bounded passed action")
            need(isinstance(action["cpu_affinity"],list) and len(action["cpu_affinity"]) == 1 and
                 type(action["cpu_affinity"][0]) is int, "one original CPU")
        for log_name, expected in (
                ("strict-build-0",target["build_axioms"]),
                ("audit-imported-endpoints-0",target["axioms"]),
                ("explicit-full-type-and-axiom-audit",target["axioms"])):
            found = audit_axioms(texts[node+"/"+log_name+".log"].decode("utf-8"),binding["endpoints"])
            need(same(found,expected), "all original declared endpoint axioms")
        need(same(leaf["axioms"],target["axioms"]), "same full-audit axiom map")
        objects[name] = object_pin["sha256"]
        origins[name] = {"source_commit":original["source_commit"], "run_id":original["run_id"],
            "run_attempt":original["run_attempt"], "job_id":descriptor["original_success"]["job_id"],
            "policy_sha256":original["policy_sha256"], "receipt":leaf["receipt"],
            "receipt_sha256":leaf["receipt_sha256"],
            "transport_source_commit":descriptor["transport"]["source_commit"],
            "transport_run_id":descriptor["transport"]["run_id"],
            "transport_artifact_id":descriptor["transport"]["artifact_id"]}
    need(len(objects) == 4 and sum(len(old["targets"][n]["new_endpoints"])
         for n in order[4:]) == 10, "four final original contracts and ten assertions")
    return {n:original["targets"][n] for n in order[4:]}, objects, origins

def validate_outer_contracts(texts, records, descriptor, policy, prior_result, prior_records, audit_axioms):
    validate_texts(texts,descriptor)
    order = descriptor["completed_modules"]
    original, old = records["execution.json"], records["policy.json"]
    prior_leaves, prior_objects, prior_origins = prior_result
    fields(original,descriptor["original_global_fields"],"exact original completed whole-eight boundary")
    need(same(original["targets"],descriptor["original_global_bindings"]) and
         same(old["targets"],descriptor["source_targets"]) and
         old["target_order"] == order and sha(texts["policy.json"]) == descriptor["source_policy_sha256"] and
         descriptor["source_policy_sha256"] == policy["retained_finite8"]["policy_sha256"],
         "complete original target contracts and source policy")
    fields(original,{"schema":"p196.finite8-isolated-execution.v1",
        "fresh_native_modules":order[4:],"reused_native_modules":order[:4],
        "fresh_native_targets":4,"reused_native_targets":4,
        "fresh_full_type_audit_count":4,"reused_full_type_audit_count":4,
        "fresh_mathematical_module_count":4,"fresh_mathematical_endpoint_count":10,
        "reused_mathematical_module_count":3,"reused_mathematical_endpoint_count":9,
        "reused_definition_signature_check_count":2,"new_mathematical_targets":order[1:],
        "new_definition_targets":order[:1],"new_mathematical_module_count":7,
        "new_mathematical_endpoint_count":19,"new_definition_support_module_count":1,
        "definition_signature_check_count":2,"endpoint_count":21,
        "cumulative_source_successors":[],"context_revalidation_targets":[],
        "cumulative_source_successor_count":0,"retained_previous_endpoint_count":0,
        "context_revalidation_module_count":0,"context_revalidation_endpoint_count":0,
        "full_type_audit_count":8,"nonempty_full_type_audit_count":8,
        "zero_endpoint_support_import_audit_count":0,"definition_support_audit_count":1,
        "original_completed_actions_reused":16,"original_actions_repeated":0,
        "reused_contract_origins":prior_origins,"reused_mixed_phase_origins":{},
        "accepted_inputs":323,"accepted_provenance_counts":old["expected_provenance_counts"],
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,
        "native_ledger_entries_created":False,"stage1_target_objects_restored":0,
        "preserved_stage1":policy["retained_stage1"],"utility_sha256":policy["utility_sha256"],
        "original_four_restoration_sha256":sha(texts["original_four/restoration.json"])},
        "unchanged original four-plus-four acceptance accounting")
    need(old["runtime"] == policy["runtime"] and old["limits"] == policy["limits"] and
         old["input_modules"] == {k:policy["input_modules"][k]
                                 for k in ("original314","completed36","fullhigh")} and
         same(old["retained_stage1"],policy["retained_stage1"]) and
         all(same(original["targets"][n],prior_leaves[n]) for n in order[:4]),
         "original runtime, original323 and prior four whole leaves")
    fields(records["acceptance.json"],{"schema":"p196.finite8-isolated-acceptance.v1",
        "status":"ISOLATED_ACCEPTANCE","source_commit":original["source_commit"],
        "run_id":original["run_id"],"policy_sha256":original["policy_sha256"],
        "execution_sha256":sha(texts["execution.json"]),"accepted_inputs":323,
        "native_targets":8,"fresh_actions":16,"reused_actions":16,
        "fresh_native_targets":4,"reused_native_targets":4,
        "fresh_mathematical_modules":4,"fresh_mathematical_endpoints":10,
        "reused_mathematical_modules":3,"reused_mathematical_endpoints":9,
        "reused_definition_signature_checks":2,"reused_contract_origins":prior_origins,
        "new_mathematical_modules":7,"new_mathematical_endpoints":19,
        "new_definition_support_modules":1,"definition_signature_checks":2,"full_type_audits":8,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "original_input_actions_repeated":0,"stage1_original_actions_repeated":0,
        "stage1_complete_originals_preserved":23,"stage1_status":"FAILED_INCOMPLETE"},
        "original whole-eight final acceptance, not a new acceptance")
    fields(records["intake.json"],{"schema":"p196.finite8-original-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN","source_commit":original["source_commit"],
        "policy_sha256":original["policy_sha256"],"accepted_inputs":323,
        "accepted_provenance_counts":old["expected_provenance_counts"],
        "parsed_closure_count":331,"fresh_source_targets":8,"full_type_assertions":19,
        "definition_signature_checks":2,"new_mathematical_modules":7,
        "new_definition_support_modules":1,"stage1_target_objects_restored":0,
        "preserved_stage1":policy["retained_stage1"],"authenticated_completed36_original_contracts":36,
        "authenticated_completed36_original_actions":144,"earlier_nine_original_actions":68,
        "external_original_fullhigh_actions":3,"external_original_scope":"TARGET_ONLY",
        "Lean_invocations":0,"accepted_sources_recompiled":False,"accepted_objects_replayed":False,
        "ledger_writes":False,"traces_created":False}, "original complete331 source context")
    fields(records["runtime.json"],{"status":"passed",
        "compiler_sha256":policy["runtime"]["compiler_sha256"],
        "checker_sha256":policy["runtime"]["checker_sha256"]}, "same original runtime bytes")
    fields(records["original_four/restoration.json"],{
        "schema":"p196.finite8.original-four-restoration.v1","status":"ORIGINAL_FOUR_RESTORED_NO_LEAN",
        "source_commit":original["source_commit"],"run_id":original["run_id"],"run_attempt":1,
        "policy_sha256":original["policy_sha256"],
        "descriptor_sha256":old["resume_four"]["descriptor_sha256"],
        "completed_modules":order[:4],"original_actions_reused":16,"original_actions_repeated":0,
        "original_mathematical_assertions":9,"original_definition_signatures":2,
        "definitions_theorem_credit":0,"new_acceptance_claimed":False,"Lean_invocations":0,
        "ledger_writes":0,"original_whole_gate_status":"FAILED_INCOMPLETE","origins":prior_origins},
        "actual original-four restoration and original failed prefix remain separate")
    graph = records["parsed_imports.json"]
    accepted = prior_records["accepted_inputs.json"]
    need(same(graph,prior_records["parsed_imports.json"]) and len(graph) == 331 and
         set(graph) == set(accepted)|set(order) and
         all(graph[n] == b["imports"] for n,b in dict(accepted,**old["targets"]).items()) and
         all(dep in graph for deps in graph.values() for dep in deps if dep.startswith("P196.")),
         "unchanged import-closed original331 graph")
    new_leaves,new_objects,new_origins = validate_new_contracts(texts,records,descriptor,audit_axioms)
    leaves,objects = dict(prior_leaves,**new_leaves),dict(prior_objects,**new_objects)
    need(same(leaves,original["targets"]) and len(objects) == 8 and
         all(objects[n] == descriptor["object_pins"]["payload/"+old["targets"][n]["object"]]["sha256"]
             for n in order), "all eight original objects and complete contracts")
    for name in order:
        origin = descriptor["original_contract_origins"][name]
        actual = prior_origins[name] if name in prior_origins else new_origins[name]
        fields(origin,{k:actual[k] for k in ("source_commit","run_id","run_attempt","job_id",
            "policy_sha256","receipt","receipt_sha256")}, "actual original action origin")
        fields(origin,{"source_sha256":old["targets"][name]["source_sha256"],
            "audit_sha256":old["targets"][name]["audit_sha256"],
            "object":descriptor["object_pins"]["payload/"+old["targets"][name]["object"]]},
            "original source, full audit and object binding")
    return leaves,objects,descriptor["original_contract_origins"]

def validate_all(root, out, common, policy, descriptor, previous, utility):
    cache,outer,inner = out/CACHE,out/CACHE/"original",out/CACHE/"prior_four"
    texts = {}
    for path in descriptor["text_pins"]:
        source = outer/path
        need(source.is_file() and not source.is_symlink(),"original outer text")
        texts[path] = source.read_bytes()
    validate_texts(texts,descriptor)
    records = {path:json.loads(raw) for path,raw in texts.items() if path.endswith(".json")}
    prior_result,prior_records = previous.validate_original(
        inner,descriptor["prior_four"],records["policy.json"],utility.audit_axioms)
    need(same(descriptor["prior_four"],common.jread(common.pinned(
        root,PRIOR_CONTROL+"/original_four.json",records["policy.json"]["resume_four"]["descriptor_sha256"]))),
        "whole unchanged original-four descriptor")
    need(sha((inner/"accepted_inputs.json").read_bytes()) == descriptor["accepted323"]["sha256"] and
         len(prior_records["accepted_inputs.json"]) == 323,
         "original323 raw catalog retained inside its authentic carrier")
    result = validate_outer_contracts(texts,records,descriptor,policy,prior_result,prior_records,
                                      utility.audit_axioms)
    for path,pin in descriptor["binary_pins"].items():
        source = outer/path
        need(source.is_file() and not source.is_symlink() and source.stat().st_size == pin["bytes"] and
             sha(source.read_bytes()) == pin["sha256"], "exact outer object or opaque original-four carrier")
    original_success_metadata({key:common.jread(outer/(key+".original.json"))
                               for key in ("artifact","run","job")},descriptor)
    previous.transport_api_metadata({key:records["original_four/"+key+".current.json"]
                                     for key in ("artifact","run","job")},descriptor["prior_four"])
    previous.transport_api_metadata({key:common.jread(cache/(key+".current.json"))
                                     for key in ("artifact","run","job")},descriptor)
    need(same(common.jread(outer/"receipt.json"),descriptor["original_transport_receipt"]) and
         sha((outer/"receipt.json").read_bytes()) == descriptor["receipt_writer"]["sha256"],
         "authentic transport receipt and exact selected writer bytes")
    actual = set()
    for path in outer.rglob("*"):
        need(not path.is_symlink(),"no outer cache symlink")
        if path.is_file():
            actual.add(path.relative_to(outer).as_posix())
    need(actual == previous.expected_archive_files(archive_view(descriptor)),
         "complete exact outer cache inventory")
    for path,pin in ((cache/"original.zip",descriptor["transport"]),
                     (outer/"original_four/original.zip",descriptor["prior_four"]["transport"])):
        need(path.is_file() and not path.is_symlink() and path.stat().st_size == pin["artifact_bytes"] and
             sha(path.read_bytes()) == pin["artifact_sha256"], "both entire fixed original containers")
    return result,prior_records["accepted_inputs.json"]

def bindings_and_locations(out, descriptor):
    bindings,locations = {},{}
    for index,name in enumerate(descriptor["completed_modules"]):
        source = descriptor["source_targets"][name]
        origin = descriptor["original_contract_origins"][name]
        base = out/CACHE/("prior_four" if index < 4 else "original")
        bindings[name] = {"source":source["source"],"object":source["object"],
            "source_sha256":source["source_sha256"],"object_sha256":origin["object"]["sha256"],
            "imports":source["imports"],"endpoints":source["endpoints"],
            "acceptance_source":"original_finite8_isolated_contract",
            "new_compilation":False,"new_replay":False,
            "original_source_commit":origin["source_commit"],"original_run_id":origin["run_id"],
            "original_job_id":origin["job_id"],"original_policy_sha256":origin["policy_sha256"],
            "original_receipt_sha256":origin["receipt_sha256"],
            "original_full_type_audit_sha256":source["audit_sha256"],
            "original_verification_role":source["verification_role"],
            "original_mathematical_endpoints":source["new_endpoints"],
            "original_definition_endpoints":source["definition_endpoints"],
            "original_definition_theorem_credit":0,"original_origin":origin}
        locations[name] = {kind:base/"payload"/source[kind] for kind in ("source","object")}
    return bindings,locations

def restoration_fields(policy, descriptor):
    return {"schema":"p196.b-finite3.original-eight-restoration.v1",
        "status":"ORIGINAL_EIGHT_AUTHENTICATED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":1,
        "policy_sha256":os.environ["PINS_SHA256"],
        "descriptor_sha256":policy["reuse_eight"]["descriptor_sha256"],
        "completed_modules":descriptor["completed_modules"],"original_actions_reused":32,
        "original_actions_repeated":0,"original_mathematical_modules":7,
        "original_mathematical_assertions":19,"original_definition_signatures":2,
        "definition_theorem_credit":0,"new_acceptance_claimed":False,"Lean_invocations":0,"ledger_writes":0,
        "original_whole_gate_status":"ISOLATED_ACCEPTANCE",
        "origins":descriptor["original_contract_origins"]}

def fixed_inputs(out, descriptor, previous):
    cache = out/CACHE
    expected = {"original.zip","restoration.json","artifact.current.json","run.current.json","job.current.json"}
    expected.update("original/"+p for p in previous.expected_archive_files(archive_view(descriptor)))
    expected.update("prior_four/"+p for p in previous.expected_archive_files(descriptor["prior_four"]))
    actual,pins = set(),{}
    for path in cache.rglob("*"):
        need(not path.is_symlink(),"no original-eight cache symlink")
        if path.is_file():
            actual.add(path.relative_to(cache).as_posix())
            pins[path] = sha(path.read_bytes())
    need(actual == expected,"complete original-eight and nested original-four evidence")
    return pins

def validate_restored(root, out, common, policy, descriptor, utility):
    previous = prior_helper(root,common,policy)
    result,accepted323 = validate_all(root,out,common,policy,descriptor,previous,utility)
    need(same(common.jread(out/CACHE/"restoration.json"),restoration_fields(policy,descriptor)),
         "current original-eight authentication receipt")
    fixed_inputs(out,descriptor,previous)
    bindings,locations = bindings_and_locations(out,descriptor)
    return bindings,locations,accepted323

def restore(root, out, common, policy, descriptor, reader, utility):
    common.verify(root,out,root/CONTROL/"policy.json",policy)
    previous = prior_helper(root,common,policy)
    need(not (out/"payload").exists() and not (out/"execution.json").exists() and
         not (out/"acceptance.json").exists(), "authenticate all eight before any new payload object")
    cache = out/CACHE
    need(not cache.exists() and not cache.is_symlink(),"fresh original-eight cache")
    cache.mkdir()
    api,t = "https://api.github.com/repos/"+policy["repository"],descriptor["transport"]
    meta = {}
    for key,endpoint in (("artifact","/actions/artifacts/"+str(t["artifact_id"])),
                         ("run","/actions/runs/"+str(t["run_id"])),
                         ("job","/actions/jobs/"+str(t["job_id"]))):
        raw = reader.get(api+endpoint)
        need(len(raw) <= 1048576,"bounded original carrier metadata")
        with (cache/(key+".current.json")).open("xb") as stream:
            stream.write(raw)
        meta[key] = json.loads(raw)
    previous.transport_api_metadata(meta,descriptor)
    raw = reader.get(api+"/actions/artifacts/"+str(t["artifact_id"])+"/zip")
    need(len(raw) == t["artifact_bytes"] <= 2*1048576 and sha(raw) == t["artifact_sha256"],
         "exact bounded original-eight container")
    archive = cache/"original.zip"
    with archive.open("xb") as stream:
        stream.write(raw)
    archive.chmod(0o444)
    del raw
    previous.unpack(archive,cache/"original",archive_view(descriptor))
    previous.unpack(cache/"original/original_four/original.zip",cache/"prior_four",descriptor["prior_four"])
    validate_all(root,out,common,policy,descriptor,previous,utility)
    common.atomic(cache/"restoration.json",restoration_fields(policy,descriptor))
    return validate_restored(root,out,common,policy,descriptor,utility)
