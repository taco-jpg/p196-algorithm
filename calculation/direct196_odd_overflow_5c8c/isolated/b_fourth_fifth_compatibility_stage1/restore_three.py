#!/usr/bin/env python3
"""Authenticate complete original BFive/W/Y and all nested finite8 contracts before copies."""
import hashlib, json, os
from pathlib import Path
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_fourth_fifth_compatibility_stage1"
HISTORICAL_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
CACHE = "original_three"
ORIGINAL_OUT = Path("/home/runner/work/_temp/b-finite3-stage-isolated")
BFIVE = "P196.Direct196Overflow.BFiveMinimalGapParity"
WNAME = "P196.Direct196Overflow.BGrowingWMinimalGap"
NAME = "P196.Direct196Overflow.BGrowingYEightObstruction"
COMPLETED = [BFIVE,WNAME,NAME]
NODE = "targets/02_BGrowingYEightObstruction"
ACTION_NAMES = ["strict-build-0","official-same-object-replay-0",
                "audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"]

def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def same(left, right):
    return json.dumps(left,sort_keys=True,separators=(",",":")) == json.dumps(right,sort_keys=True,separators=(",",":"))


def fields(actual, expected, label):
    need(isinstance(actual,dict) and all(k in actual and same(actual[k],v)
         for k,v in expected.items()),label)


def archive_view(descriptor):
    return {"transport":descriptor["transport"],"text_pins":descriptor["text_pins"],
            "object_pins":descriptor["binary_pins"]}

def historical_helpers(root, common, policy):
    historical_common, historical = common.historical_context(root,policy)
    modules = {}
    for name in ("restore_eight","resume_one","resume_two"):
        path = HISTORICAL_CONTROL+"/"+name+".py"
        modules[name] = common.load(root,path,policy["program_sha256"][path],
                                    "b_fourth_fifth_compatibility_historical_"+name)
    eight,one,two = modules["restore_eight"],modules["resume_one"],modules["resume_two"]
    eight_descriptor = eight.load_descriptor(root,historical_common,historical)
    one_descriptor = one.load_descriptor(root,historical_common,historical)
    two_descriptor = two.load_descriptor(root,historical_common,historical,one)
    previous = eight.prior_helper(root,historical_common,historical)
    return historical_common,historical,eight,one,two,eight_descriptor,one_descriptor,two_descriptor,previous

def load_descriptor(root, common, policy):
    common.scope(policy)
    cfg = policy["reuse_three"]
    descriptor = common.jread(common.pinned(root,cfg["descriptor_file"],cfg["descriptor_sha256"]))
    historical_common,historical,eight,one,two,d8,d1,d2,previous = historical_helpers(root,common,policy)
    fields(descriptor,{"schema":"p196.b-finite3.original-three-custody.v1",
        "repository":policy["repository"],
        "status":"AUTHENTICATED_ORIGINAL_THREE_WHOLE_F_ISOLATED_ACCEPTANCE",
        "completed_modules":COMPLETED,"outer_completed_modules":[NAME],
        "outer_object_modules":[NAME]}, "complete original F custody descriptor")
    need(historical["target_order"] == COMPLETED and
         same(descriptor["source_targets"],historical["targets"]) and
         len(descriptor["text_pins"]) == 27 and len(descriptor["binary_pins"]) == 2 and
         set(descriptor["object_pins"]) == set(COMPLETED),
         "all three original sources, full audits and fixed compact members")
    fields(descriptor["transport"],{"source_commit":cfg["transport_source_commit"],
        "run_id":cfg["transport_run_id"],"job_id":cfg["transport_job_id"],"run_attempt":1,
        "status":"completed","conclusion":"success","artifact_id":cfg["artifact_id"],
        "artifact_name":cfg["artifact_name"],"artifact_bytes":cfg["artifact_bytes"],
        "artifact_sha256":cfg["artifact_sha256"],"artifact_expired":False},
        "exact whole-three compact carrier")
    fields(descriptor["original_native"],{"source_commit":cfg["original_source_commit"],
        "run_id":cfg["original_run_id"],"execution_run_id":str(cfg["original_run_id"]),
        "job_id":cfg["original_job_id"],"run_attempt":1,"status":"completed",
        "conclusion":"success","global_status":"ISOLATED_ACCEPTANCE"},
        "original successful Y-only completion")
    need(cfg["completed_modules"] == COMPLETED and cfg["original_actions"] == 12 and
         cfg["original_mathematical_assertions"] == 15 and
         cfg["fresh_modules"] == policy["target_order"] and cfg["fresh_actions"] == 4 and
         cfg["fresh_mathematical_assertions"] == 5 and
         cfg["fresh_definition_signatures"] == 0 and cfg["definition_theorem_credit"] == 0 and
         cfg["accepted_original_context"] == 334 and cfg["complete_context"] == 335 and
         cfg["nested_archive_acquisitions"] == 0, "three reused inputs and one genuinely new target")
    need(descriptor["source_policy_sha256"] == policy["retained_b_finite3"]["policy_sha256"] and
         descriptor["prior_two"]["descriptor_pin"]["sha256"] == historical["resume_two"]["descriptor_sha256"] and
         descriptor["prior_two"]["installed_descriptor_file"] == historical["resume_two"]["descriptor_file"] and
         descriptor["prior_two"]["installed_descriptor_source_commit"] == descriptor["original_native"]["source_commit"] and
         descriptor["prior_two"]["materialization"] == {"member":"original_two/original.zip"} and
         same(descriptor["prior_two"]["transport"],d2["transport"]) and
         same(descriptor["accepted331"],d2["accepted331"]), "exact nested two and original331 authority")
    for name in (BFIVE,WNAME):
        need(same(descriptor["original_global_bindings"][name],d2["original_global_bindings"][name]) and
             same(descriptor["original_contract_origins"][name],d2["original_contract_origins"][name]) and
             same(descriptor["object_pins"][name],d2["object_pins"][name]),
             "whole prior completed leaf, origin and object preserved")
    need(descriptor["binary_pins"]["original_two/original.zip"] ==
         {"bytes":d2["transport"]["artifact_bytes"],"sha256":d2["transport"]["artifact_sha256"]},
         "exact opaque original-two container")
    return descriptor

def validate_texts(texts, descriptor):
    need(set(texts) == set(descriptor["text_pins"]) and len(texts) == 27,
         "exact twenty-seven original completion texts")
    for path,pin in descriptor["text_pins"].items():
        raw = texts[path]
        need(isinstance(raw,bytes) and len(raw) == pin["bytes"] <= 1048576 and
             sha(raw) == pin["sha256"], "exact original-three text: "+path)

def validate_y_contract(texts, records, descriptor, policy, two_descriptor, audit_axioms):
    original,old = records["execution.json"],records["policy.json"]
    native = descriptor["original_native"]
    binding = descriptor["source_targets"][NAME]
    need(same({k:v for k,v in original.items() if k != "targets"},descriptor["original_global_fields"]) and
         same(original["targets"],descriptor["original_global_bindings"]) and
         same(old,policy) and sha(texts["policy.json"]) == descriptor["source_policy_sha256"],
         "whole original final execution and exact historical F policy")
    fields(original,{"schema":"p196.b-finite3-isolated-execution.v1","status":"ISOLATED_ACCEPTANCE",
        "source_commit":native["source_commit"],"run_id":native["execution_run_id"],
        "run_attempt":1,"policy_sha256":descriptor["source_policy_sha256"],
        "accepted_inputs":331,"target_order":COMPLETED,"completed_targets":COMPLETED,
        "completed_full_type_audits":COMPLETED,"fresh_native_modules":[NAME],
        "reused_native_modules":[BFIVE,WNAME],"fresh_action_count":4,"reused_action_count":8,
        "endpoint_count":15,"new_mathematical_endpoint_count":15,"full_type_audit_count":3,
        "fresh_mathematical_endpoint_count":5,"reused_mathematical_endpoint_count":10,
        "original_actions_repeated":0,"original_completed_actions_reused":40,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,
        "native_ledger_entries_created":False,"stage1_target_objects_restored":0},
        "complete original three-contract acceptance boundary")
    need(set(original["targets"]) == set(COMPLETED) and
         same(descriptor["source_targets"],policy["targets"]), "exact original targets")
    for name in (BFIVE,WNAME):
        need(same(original["targets"][name],two_descriptor["original_global_bindings"][name]) and
             same(descriptor["original_contract_origins"][name],
                  two_descriptor["original_contract_origins"][name]) and
             same(original["reused_contract_origins"][name],
                  two_descriptor["original_contract_origins"][name]),
             "prior BFive and W whole leaves and origins unchanged")
    local,target,leaf = records[NODE+"/execution.json"],records[NODE+"/target-0.json"],original["targets"][NAME]
    fields(local,{"status":"ISOLATED_ACCEPTANCE","completed_targets":[NAME]},
        "complete original local acceptance")
    need(set(local["targets"]) == {NAME} and same(local["targets"][NAME],target),
         "one-target record is exact")
    fields(target,{"status":"passed","stage":"complete","module":NAME,
        "source":str(ORIGINAL_OUT/"payload"/binding["source"]),
        "object":str(ORIGINAL_OUT/"payload"/binding["object"]),
        "source_sha256":binding["source_sha256"],"endpoints":binding["endpoints"],
        "completed_predecessors":[],"predecessor_objects":{},
        "object_unchanged_after_replay":True,"strict_object_and_replayed_object_identical":True,
        "source_unchanged":True,"object_unchanged":True}, "same-object original target record")
    object_pin = descriptor["object_pins"][NAME]
    object_path = "payload/"+binding["object"]
    need(descriptor["contract_locations"][NAME]["object_member"] == object_path and
         0 < object_pin["bytes"] <= 16*1048576 and
         target["object_sha256"] == object_pin["sha256"] == leaf["object_sha256"] and
         same(descriptor["binary_pins"][object_path],
              {"bytes":object_pin["bytes"],"sha256":object_pin["sha256"]}),
         "original object identity")
    fields(leaf,{"status":"ISOLATED_ACCEPTANCE","verification_role":binding["verification_role"],
        "new_mathematical_credit":True,"new_module_name":True,"definition_support_credit":False,
        "definition_endpoints":[],"new_endpoints":binding["new_endpoints"],"retained_endpoints":[],
        "endpoints":binding["endpoints"],"source_sha256":binding["source_sha256"],
        "full_type_audit_sha256":binding["audit_sha256"],"receipt":NODE+"/execution.json",
        "receipt_sha256":sha(texts[NODE+"/execution.json"]),"axioms":target["axioms"]},
        "original full5 leaf retains original meanings")
    need(len(binding["endpoints"]) == 5 and binding["new_endpoints"] == binding["endpoints"] and
         sha(texts["payload/"+binding["source"]]) == binding["source_sha256"] and
         sha(texts["audits/BGrowingYEightObstruction.lean"]) == binding["audit_sha256"],
         "complete original source and full5 audit")
    expected_audit = ("import "+NAME+"\n"+"".join("#print axioms "+e+"\n" for e in binding["endpoints"])).encode()
    need(texts[NODE+"/AuditTarget0.lean"] == expected_audit and
         target["audit_source_sha256"] == sha(expected_audit), "original imported audit source")
    runtime = records["runtime.json"]
    fields(runtime,{"status":"passed","checker_build_required":True,
        "compiler_sha256":old["runtime"]["compiler_sha256"],
        "checker_sha256":old["runtime"]["checker_sha256"]}, "original runtime binding")
    need(same(old["runtime"],policy["runtime"]) and same(old["limits"],policy["limits"]),
         "unchanged runtime and resource policy")
    compiler,checker = runtime["compiler"],runtime["checker"]
    commands = [
        [compiler,"-j1","-DwarningAsError=true","-o",str(ORIGINAL_OUT/"payload"/binding["object"]),
         str(ORIGINAL_OUT/"payload"/binding["source"])],
        [checker,NAME],
        [compiler,"-j1","-DwarningAsError=true",str(ORIGINAL_OUT/NODE/"AuditTarget0.lean")],
        [compiler,"-j1","-DwarningAsError=true",str(ORIGINAL_OUT/"audits/BGrowingYEightObstruction.lean")]]
    actions = local["actions"]+[local["full_type_audit"]]
    need(len(actions) == 4 and same(local["actions"],
         [target["build"],target["replay"],target["endpoint_audit"]]),
         "three original actions and a separate full audit")
    for action,name,command in zip(actions,ACTION_NAMES,commands):
        fields(action,{"name":name,"command":command,"status":"passed","exit_code":0,
            "wall_timeout":False,"cwd":str(ORIGINAL_OUT/"payload/sources"),
            "log":str(ORIGINAL_OUT/NODE/(name+".log")),"LEAN_NUM_THREADS":"1",
            "LEAN_PATH":str(ORIGINAL_OUT/"payload/lib"),"cpu_limit_seconds":1200,
            "wall_limit_seconds":1200,"address_space_limit_bytes":8589934592},
            "original successful fixed action")
        need(isinstance(action["cpu_affinity"],list) and len(action["cpu_affinity"]) == 1 and
             sha(texts[NODE+"/"+name+".log"]) == action["log_sha256"],
             "original log bytes and singleton CPU affinity")
    for name in (ACTION_NAMES[0],ACTION_NAMES[2],ACTION_NAMES[3]):
        need(same(audit_axioms(texts[NODE+"/"+name+".log"].decode(),binding["endpoints"]),
                  target["axioms"]), "all complete original endpoint audits agree")
    need(same(target["build_axioms"],target["axioms"]) and
         texts[NODE+"/official-same-object-replay-0.log"] == b"",
         "original strict audit and empty official replay log")
    origin = descriptor["original_contract_origins"][NAME]
    fields(origin,{"source_commit":native["source_commit"],"run_id":native["execution_run_id"],
        "job_id":native["job_id"],"run_attempt":1,"policy_sha256":descriptor["source_policy_sha256"],
        "receipt":NODE+"/execution.json","receipt_sha256":leaf["receipt_sha256"],
        "source_sha256":binding["source_sha256"],"audit_sha256":binding["audit_sha256"],
        "object":{"bytes":object_pin["bytes"],"sha256":object_pin["sha256"]},
        "transport_source_commit":descriptor["transport"]["source_commit"],
        "transport_run_id":descriptor["transport"]["run_id"],
        "transport_job_id":descriptor["transport"]["job_id"],
        "transport_artifact_id":descriptor["transport"]["artifact_id"],
        "materialization":{"member":NODE+"/execution.json"},
        "source_materialization":{"member":"payload/"+binding["source"]},
        "audit_materialization":{"member":"audits/BGrowingYEightObstruction.lean"},
        "object_materialization":{"member":object_path}}, "whole original contract origin")
    need(descriptor["contract_locations"][NAME] == {"carrier_members":[],"receipt_member":NODE+"/execution.json",
        "source_member":"payload/"+binding["source"],"audit_member":"audits/BGrowingYEightObstruction.lean",
        "object_member":object_path}, "exact outer Y materialization")
    need(set(descriptor["original_contract_origins"]) == set(COMPLETED),
         "exact three distinct original contract origins")
    acceptance = records["acceptance.json"]
    need(same(acceptance,descriptor["original_acceptance"]) and
         acceptance["execution_sha256"] == sha(texts["execution.json"]),
         "whole original acceptance bound to exact final execution bytes")
    fields(acceptance,{"schema":"p196.b-finite3-isolated-acceptance.v1",
        "status":"ISOLATED_ACCEPTANCE","source_commit":native["source_commit"],
        "run_id":native["execution_run_id"],"policy_sha256":descriptor["source_policy_sha256"],
        "accepted_inputs":331,"complete_object_context":334,"native_targets":3,
        "fresh_actions":4,"reused_actions":8,"fresh_native_targets":1,"reused_native_targets":2,
        "new_mathematical_modules":3,"new_mathematical_endpoints":15,"full_type_audits":3,
        "original_input_actions_repeated":0,"stage1_original_actions_repeated":0,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "stage1_status":"FAILED_INCOMPLETE","prior_finite8_status":"ISOLATED_ACCEPTANCE"},
        "actual complete334 inventory and twelve original proof actions")
    fields(records["intake.json"],{"schema":"p196.b-finite3-original-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":native["source_commit"],"policy_sha256":descriptor["source_policy_sha256"],
        "accepted_inputs":331,"parsed_closure_count":334,"fresh_source_targets":1,
        "fresh_full_type_assertions":5,"reused_source_targets":2,
        "original_target_actions_reused":8,"original_target_mathematical_assertions":10,
        "full_type_assertions":15,"Lean_invocations":0,
        "accepted_sources_recompiled":False,"accepted_objects_replayed":False,
        "ledger_writes":False,"traces_created":False}, "original unchanged331 intake")
    for context,pin in descriptor["current_restoration_records"].items():
        path = context+"/restoration.json"
        need(pin["path"] == path and sha(texts[path]) == pin["sha256"] and
             len(texts[path]) == pin["bytes"] and same(records[path],pin["fields"]) and
             records[path]["source_commit"] == native["source_commit"] and
             records[path]["run_id"] == native["execution_run_id"] and
             records[path]["policy_sha256"] == descriptor["source_policy_sha256"] and
             original[context+"_restoration_sha256"] == pin["sha256"],
             "all three current restoration contexts remain original")
    need(set(descriptor["current_restoration_records"]) ==
         {"original_eight","original_one","original_two"} and
         acceptance["original_one_restoration_sha256"] ==
            descriptor["current_restoration_records"]["original_one"]["sha256"] and
         acceptance["original_two_restoration_sha256"] ==
            descriptor["current_restoration_records"]["original_two"]["sha256"],
         "acceptance binds both current continuation receipts")
    return leaf,object_pin,origin

def bindings_and_locations(out, descriptor):
    bindings,locations = {},{}
    expected_carriers = {BFIVE:["original_two/original.zip","original_one/original.zip"],
                         WNAME:["original_two/original.zip"],NAME:[]}
    bases = {BFIVE:out/"original_one/original",WNAME:out/"original_two/original",
             NAME:out/CACHE/"original"}
    for name in COMPLETED:
        source,origin = descriptor["source_targets"][name],descriptor["original_contract_origins"][name]
        route = descriptor["contract_locations"][name]
        need(route == {"carrier_members":expected_carriers[name],
            "receipt_member":origin["receipt"],"source_member":"payload/"+source["source"],
            "audit_member":"audits/"+name.rsplit(".",1)[1]+".lean",
            "object_member":"payload/"+source["object"]}, "exact original contract materialization route")
        bindings[name] = {"source":source["source"],"object":source["object"],
            "source_sha256":source["source_sha256"],"object_sha256":origin["object"]["sha256"],
            "imports":source["imports"],"endpoints":source["endpoints"],
            "acceptance_source":"original_b_finite3_isolated_contract",
            "new_compilation":False,"new_replay":False,
            "original_source_commit":origin["source_commit"],"original_run_id":origin["run_id"],
            "original_job_id":origin["job_id"],"original_policy_sha256":origin["policy_sha256"],
            "original_receipt_sha256":origin["receipt_sha256"],
            "original_full_type_audit_sha256":source["audit_sha256"],
            "original_verification_role":source["verification_role"],
            "original_mathematical_endpoints":source["new_endpoints"],
            "original_definition_endpoints":source["definition_endpoints"],
            "original_definition_theorem_credit":0,"original_origin":origin}
        locations[name] = {kind:bases[name]/"payload"/source[kind] for kind in ("source","object")}
    need(same(bindings,descriptor["accepted334"]["original_three_bindings"]),
         "three complete reuse bindings preserve each original identity")
    return bindings,locations

def original_success_metadata(meta, descriptor):
    native = descriptor["original_native"]
    fields(meta["artifact"],{"id":native["artifact_id"],
        "name":"direct196-b-finite3-stage-isolated-"+str(native["run_id"])+"-1",
        "size_in_bytes":native["artifact_bytes"],"digest":"sha256:"+native["artifact_sha256"]},
        "original successful native artifact identity")
    fields(meta["artifact"]["workflow_run"],{"id":native["run_id"],"head_sha":native["source_commit"]},
           "original successful artifact producer")
    fields(meta["run"],{"id":native["run_id"],"head_sha":native["source_commit"],"run_attempt":1,
        "status":"completed","conclusion":"success"}, "original successful native run")
    fields(meta["job"],{"id":native["job_id"],"run_id":native["run_id"],
        "status":"completed","conclusion":"success"}, "original successful native job")

def validate_all(root, out, common, policy, descriptor, utility):
    historical_common,historical,eight,one,two,d8,d1,d2,previous = historical_helpers(root,common,policy)
    cache,outer = out/CACHE,out/CACHE/"original"
    texts = {}
    for path in descriptor["text_pins"]:
        source = outer/path
        need(source.is_file() and not source.is_symlink(), "original-three text file")
        texts[path] = source.read_bytes()
    validate_texts(texts,descriptor)
    records = {path:json.loads(raw) for path,raw in texts.items() if path.endswith(".json")}
    eight.validate_all(root,out,historical_common,historical,d8,previous,utility)
    finite8,finite_locations = eight.bindings_and_locations(out,d8)
    accepted323 = common.jread(out/eight.CACHE/"prior_four/accepted_inputs.json")
    _,one_records = one.validate_all(root,out,historical_common,historical,d1,previous,utility)
    _,two_records = two.validate_all(root,out,historical_common,historical,d2,one,d1,previous,utility)
    original331 = two.validate_base(d2,two_records,d1,one_records,accepted323,
                                    finite8,d8,historical,one)
    validate_y_contract(texts,records,descriptor,historical,d2,utility.audit_axioms)
    need(same(descriptor["accepted331"],d2["accepted331"]) and
         same(descriptor["accepted331"]["original_eight_bindings"],finite8) and
         sha((out/eight.CACHE/"prior_four/accepted_inputs.json").read_bytes()) ==
             descriptor["accepted331"]["original323"]["sha256"] and
         len(accepted323) == 323 and len(original331) == 331,
         "exact raw323 plus eight original bindings reconstruct331")
    graph = records["parsed_imports.json"]
    need(len(graph) == 334 and set(graph) == set(original331)|set(COMPLETED) and
         all(graph[n] == b["imports"] for n,b in original331.items()) and
         all(graph[n] == historical["targets"][n]["imports"] for n in COMPLETED),
         "original complete334 graph contains unchanged331 plus three original targets")
    for path,pin in descriptor["binary_pins"].items():
        source = outer/path
        need(source.is_file() and not source.is_symlink() and
             source.stat().st_size == pin["bytes"] <= 16*1048576 and
             common.digest(source) == pin["sha256"], "exact original-three binary member")
    original_success_metadata({key:common.jread(outer/(key+".original.json"))
                               for key in ("artifact","run","job")},descriptor)
    previous.transport_api_metadata({key:common.jread(cache/(key+".current.json"))
                                     for key in ("artifact","run","job")},descriptor)
    for context,prior in (("two",d2),("one",d1),("eight",d8)):
        previous.transport_api_metadata({key:records["original_"+context+"/"+key+".current.json"]
                                         for key in ("artifact","run","job")},prior)
    need(same(common.jread(outer/"receipt.json"),descriptor["original_transport_receipt"]) and
         common.digest(outer/"receipt.json") == descriptor["receipt_writer"]["sha256"],
         "original stdout receipt and exact selected writer bytes")
    actual = set()
    for path in outer.rglob("*"):
        need(not path.is_symlink(), "no original-three cache symlink")
        if path.is_file():
            actual.add(path.relative_to(outer).as_posix())
    need(actual == previous.expected_archive_files(archive_view(descriptor)),
         "complete original-three carrier inventory")
    archive = cache/"original.zip"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == descriptor["transport"]["artifact_bytes"] <= 2*1048576 and
         common.digest(archive) == descriptor["transport"]["artifact_sha256"],
         "whole completed-three compact carrier remains exact")
    three,three_locations = bindings_and_locations(out,descriptor)
    combined = dict(original331,**three)
    need(len(combined) == 334 and descriptor["accepted334"]["total"] == 334 and
         all(b["new_compilation"] is False and b["new_replay"] is False for b in combined.values()),
         "all334 original inputs and zero repeated proof actions")
    counts = {}
    for binding in combined.values():
        key = binding["acceptance_source"]
        counts[key] = counts.get(key,0)+1
    need(counts == descriptor["accepted334"]["provenance_counts"] ==
         policy["expected_provenance_counts"], "exact complete334 original provenance")
    all_locations = dict(finite_locations,**three_locations)
    for name in list(finite8)+COMPLETED:
        b = combined[name]
        for kind in ("source","object"):
            source = all_locations[name][kind]
            need(source.is_file() and not source.is_symlink() and
                 common.digest(source) == b[kind+"_sha256"], "all eleven originals validated before copy")
    return finite8,finite_locations,three,three_locations,accepted323,combined

def fetch_current_metadata(cache, descriptor, reader, previous, repository):
    meta = {}
    api,t = "https://api.github.com/repos/"+repository,descriptor["transport"]
    for key,endpoint in (("artifact","/actions/artifacts/"+str(t["artifact_id"])),
                         ("run","/actions/runs/"+str(t["run_id"])),
                         ("job","/actions/jobs/"+str(t["job_id"]))):
        raw = reader.get(api+endpoint)
        need(len(raw) <= 1048576, "bounded current carrier metadata")
        with (cache/(key+".current.json")).open("xb") as stream:
            stream.write(raw)
        meta[key] = json.loads(raw)
    previous.transport_api_metadata(meta,descriptor)

def seed_nested(out, source, cache_name, descriptor, common, policy, reader, previous):
    cache = out/cache_name
    need(not cache.exists() and not cache.is_symlink(), "fresh nested original cache")
    cache.mkdir()
    pin = descriptor["transport"]
    need(source.is_file() and not source.is_symlink() and
         source.stat().st_size == pin["artifact_bytes"] <= 2*1048576 and
         common.digest(source) == pin["artifact_sha256"], "authenticated nested carrier before materialization")
    fetch_current_metadata(cache,descriptor,reader,previous,policy["repository"])
    common.copy_exact(source,cache/"original.zip",pin["artifact_sha256"])
    previous.unpack(cache/"original.zip",cache/"original",archive_view(descriptor))

def restoration_fields(policy, descriptor):
    return {"schema":"p196.b-fourth-fifth-compatibility.original-three-restoration.v1",
        "status":"ORIGINAL334_CONTEXT_AUTHENTICATED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":1,
        "policy_sha256":os.environ["PINS_SHA256"],"descriptor_sha256":policy["reuse_three"]["descriptor_sha256"],
        "completed_modules":COMPLETED,"original_actions_reused":12,"original_actions_repeated":0,
        "original_mathematical_modules":3,"original_mathematical_assertions":15,
        "prior_finite8_actions_reused":32,"prior_finite8_actions_repeated":0,
        "prior_finite8_mathematical_assertions":19,"prior_finite8_definition_signatures":2,
        "definition_theorem_credit":0,"accepted_inputs":334,"fresh_modules":policy["target_order"],
        "fresh_actions":4,"fresh_mathematical_assertions":5,"fresh_definition_signatures":0,
        "complete_context":335,
        "historical_F_policy_sha256":policy["retained_b_finite3"]["policy_sha256"],
        "original_global_status":"ISOLATED_ACCEPTANCE","origins":descriptor["original_contract_origins"],
        "historical_current_restoration_records":descriptor["current_restoration_records"],
        "historical_child_plans_retained":True,"new_acceptance_claimed":False,"Lean_invocations":0,
        "ledger_writes":0,"nested_archive_acquisitions":0}

def validate_restored(root, out, common, policy, descriptor, utility):
    result = validate_all(root,out,common,policy,descriptor,utility)
    need(same(common.jread(out/CACHE/"restoration.json"),restoration_fields(policy,descriptor)),
         "current fourth/fifth actual-column compatibility restoration is separate from historical F current-context receipts")
    return result

def restore(root, out, common, policy, descriptor, reader, utility):
    common.verify(root,out,root/CONTROL/"policy.json",policy)
    need(not (out/"payload").exists() and not (out/"execution.json").exists() and
         not (out/"acceptance.json").exists(), "all original contracts precede any payload copy")
    historical_common,historical,eight,one,two,d8,d1,d2,previous = historical_helpers(root,common,policy)
    cache_names = (CACHE,two.CACHE,one.CACHE,eight.CACHE)
    need(all(not (out/name).exists() and not (out/name).is_symlink() for name in cache_names),
         "fresh whole-three and all nested custody caches before requests")
    cache = out/CACHE
    cache.mkdir()
    fetch_current_metadata(cache,descriptor,reader,previous,policy["repository"])
    t = descriptor["transport"]
    raw = reader.get("https://api.github.com/repos/"+policy["repository"]+
                     "/actions/artifacts/"+str(t["artifact_id"])+"/zip")
    need(len(raw) == t["artifact_bytes"] <= 2*1048576 and sha(raw) == t["artifact_sha256"],
         "one exact bounded whole-three archive acquisition")
    with (cache/"original.zip").open("xb") as stream:
        stream.write(raw)
    (cache/"original.zip").chmod(0o444)
    del raw
    previous.unpack(cache/"original.zip",cache/"original",archive_view(descriptor))
    seed_nested(out,cache/"original/original_two/original.zip",two.CACHE,d2,
                common,policy,reader,previous)
    seed_nested(out,out/two.CACHE/"original/original_one/original.zip",one.CACHE,d1,
                common,policy,reader,previous)
    seed_nested(out,out/one.CACHE/"original/original_eight/original.zip",eight.CACHE,d8,
                common,policy,reader,previous)
    previous.unpack(out/eight.CACHE/"original/original_four/original.zip",
                    out/eight.CACHE/"prior_four",d8["prior_four"])
    result = validate_all(root,out,common,policy,descriptor,utility)
    common.atomic(cache/"restoration.json",restoration_fields(policy,descriptor))
    return result

def fixed_inputs(out):
    result = {}
    for name in (CACHE,"original_two","original_one","original_eight"):
        folder = out/name
        need(folder.is_dir() and not folder.is_symlink(), "all retained original caches")
        for path in folder.rglob("*"):
            need(not path.is_symlink(), "no mutable original-cache symlink")
            if path.is_file():
                result[path] = sha(path.read_bytes())
    return result
