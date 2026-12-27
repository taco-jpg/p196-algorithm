#!/usr/bin/env python3
"""Restore both original B contracts and execute only the remaining Y target."""
import hashlib, json, os
from pathlib import Path
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
ORIGINAL_OUT = Path("/home/runner/work/_temp/b-finite3-stage-isolated")
CACHE = "original_two"
BFIVE = "P196.Direct196Overflow.BFiveMinimalGapParity"
NAME = "P196.Direct196Overflow.BGrowingWMinimalGap"
YNAME = "P196.Direct196Overflow.BGrowingYEightObstruction"
COMPLETED = [BFIVE, NAME]
NODE = "targets/01_BGrowingWMinimalGap"
ACTION_NAMES = ("strict-build-0", "official-same-object-replay-0",
                "audit-imported-endpoints-0", "explicit-full-type-and-axiom-audit")
NODE_FILES = ("execution.json", "target-0.json", "AuditTarget0.lean") + tuple(n+".log" for n in ACTION_NAMES)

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

def load_descriptor(root, common, policy, one):
    common.scope(policy)
    cfg = policy["resume_two"]
    descriptor = common.jread(common.pinned(root,cfg["descriptor_file"],cfg["descriptor_sha256"]))
    old = one.load_descriptor(root,common,policy)
    fields(descriptor,{"schema":"p196.b-finite3.original-two-custody.v1",
        "repository":policy["repository"],
        "status":"AUTHENTICATED_ORIGINAL_TARGETS_ONLY_WHOLE_F_INCOMPLETE",
        "completed_modules":COMPLETED,"outer_completed_modules":[NAME],
        "outer_object_modules":[NAME]}, "exact original-two descriptor")
    need(policy["target_order"] == COMPLETED+[YNAME] and
         set(descriptor["source_targets"]) == set(COMPLETED) and
         all(same(descriptor["source_targets"][n],policy["targets"][n]) for n in COMPLETED) and
         len(descriptor["text_pins"]) == 23 and len(descriptor["binary_pins"]) == 2 and
         set(descriptor["object_pins"]) == set(COMPLETED), "fixed two-completed scope")
    fields(descriptor["transport"],{"source_commit":cfg["transport_source_commit"],
        "run_id":cfg["transport_run_id"],"job_id":cfg["transport_job_id"],"run_attempt":1,
        "status":"completed","conclusion":"success","artifact_id":cfg["artifact_id"],
        "artifact_name":cfg["artifact_name"],"artifact_bytes":cfg["artifact_bytes"],
        "artifact_sha256":cfg["artifact_sha256"],"artifact_expired":False},
        "fixed original-two carrier")
    fields(descriptor["original_native"],{"source_commit":cfg["original_source_commit"],
        "run_id":cfg["original_run_id"],"execution_run_id":str(cfg["original_run_id"]),
        "job_id":cfg["original_job_id"],"run_attempt":1,"status":"completed",
        "conclusion":"failure","global_status":"FAILED_INCOMPLETE"},
        "original Y failure remains distinct from completed W")
    need(cfg["completed_modules"] == COMPLETED and cfg["fresh_modules"] == [YNAME] and
         cfg["original_actions"] == 8 and cfg["original_mathematical_assertions"] == 10 and
         cfg["fresh_actions"] == 4 and cfg["fresh_mathematical_assertions"] == 5 and
         cfg["accepted_original_context"] == 331 and cfg["complete_context"] == 334,
         "two reused contracts and only Y fresh")
    need(descriptor["prior_one"]["descriptor_file"] == policy["resume_one"]["descriptor_file"] and
         descriptor["prior_one"]["descriptor_pin"]["sha256"] == policy["resume_one"]["descriptor_sha256"] and
         descriptor["prior_one"]["materialization"] == {"member":"original_one/original.zip"} and
         same(descriptor["prior_one"]["transport"],old["transport"]) and
         same(descriptor["prior_one"]["original_contract_origins"],old["original_contract_origins"]) and
         same(descriptor["prior_eight"],old["prior_eight"]) and
         same(descriptor["accepted331"],old["accepted331"]),
         "whole unchanged one/eight/331 authority")
    need(same(descriptor["original_global_bindings"][BFIVE],old["original_global_bindings"][BFIVE]) and
         same(descriptor["original_contract_origins"][BFIVE],old["original_contract_origins"][BFIVE]) and
         same(descriptor["object_pins"][BFIVE],old["original_contract_origins"][BFIVE]["object"]),
         "unchanged nested BFive leaf origin and object")
    need(descriptor["binary_pins"]["original_one/original.zip"] ==
         {"bytes":old["transport"]["artifact_bytes"],"sha256":old["transport"]["artifact_sha256"]},
         "exact nested original-one carrier")
    return descriptor

def archive_view(descriptor):
    return {"transport":descriptor["transport"],"text_pins":descriptor["text_pins"],
            "object_pins":descriptor["binary_pins"]}

def validate_texts(texts, descriptor):
    need(set(texts) == set(descriptor["text_pins"]) and len(texts) == 23,
         "exact twenty-three original texts")
    for path,pin in descriptor["text_pins"].items():
        raw = texts[path]
        need(isinstance(raw,bytes) and len(raw) == pin["bytes"] <= 1048576 and
             sha(raw) == pin["sha256"],"exact original-two text: "+path)

def validate_contract(texts, records, descriptor, policy, one_descriptor, audit_axioms):
    original,old = records["execution.json"],records["policy.json"]
    native = descriptor["original_native"]
    binding = descriptor["source_targets"][NAME]
    need(same(original,descriptor["original_global_fields"]) and
         same(original["targets"],descriptor["original_global_bindings"]),
         "complete original failed execution and both completed leaves")
    fields(original,{"schema":"p196.b-finite3-isolated-execution.v1","status":"FAILED_INCOMPLETE",
        "source_commit":native["source_commit"],"run_id":native["execution_run_id"],
        "run_attempt":1,"policy_sha256":descriptor["source_policy_sha256"],
        "accepted_inputs":331,"completed_targets":COMPLETED,"completed_full_type_audits":COMPLETED,
        "fresh_native_modules":[NAME],"reused_native_modules":[BFIVE],
        "active_target":"P196.Direct196Overflow.BGrowingYEightObstruction",
        "original_completed_actions_reused":36,"original_actions_repeated":0,
        "original_bfive_actions_reused":4,"original_bfive_actions_repeated":0,
        "original_finite8_actions_reused":32,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,
        "native_ledger_entries_created":False,"stage1_target_objects_restored":0},
        "genuine original completed boundary")
    need(sha(texts["policy.json"]) == descriptor["source_policy_sha256"] and
         same(old["targets"][NAME],binding) and same(policy["targets"][NAME],binding) and
         original["target_order"] == old["target_order"] == policy["target_order"] and
         set(original["targets"]) == set(COMPLETED), "same W source contract in original and current scope")
    need(same(descriptor["original_global_bindings"][BFIVE],one_descriptor["original_global_bindings"][BFIVE]) and
         same(original["targets"][BFIVE],one_descriptor["original_global_bindings"][BFIVE]) and
         same(descriptor["source_targets"][BFIVE],one_descriptor["source_targets"][BFIVE]) and
         same(old["targets"][BFIVE],policy["targets"][BFIVE]) and
         same(policy["targets"][BFIVE],one_descriptor["source_targets"][BFIVE]) and
         same(descriptor["original_contract_origins"][BFIVE],one_descriptor["original_contract_origins"][BFIVE]) and
         same(descriptor["object_pins"][BFIVE],one_descriptor["original_contract_origins"][BFIVE]["object"]),
         "whole nested original BFive contract and origin stay exact")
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
        "original full4 leaf retains original meanings")
    need(len(binding["endpoints"]) == 4 and binding["new_endpoints"] == binding["endpoints"] and
         sha(texts["payload/"+binding["source"]]) == binding["source_sha256"] and
         sha(texts["audits/BGrowingWMinimalGap.lean"]) == binding["audit_sha256"],
         "complete original source and full4 audit")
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
        [compiler,"-j1","-DwarningAsError=true",str(ORIGINAL_OUT/"audits/BGrowingWMinimalGap.lean")]]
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
        "audit_materialization":{"member":"audits/BGrowingWMinimalGap.lean"},
        "object_materialization":{"member":object_path}}, "whole original contract origin")
    need(descriptor["contract_locations"][NAME] == {"receipt_member":NODE+"/execution.json",
        "source_member":"payload/"+binding["source"],"audit_member":"audits/BGrowingWMinimalGap.lean",
        "object_member":object_path}, "exact outer W materialization")
    need(set(descriptor["original_contract_origins"]) == set(COMPLETED) and
         same(original["reused_contract_origins"][BFIVE],one_descriptor["original_contract_origins"][BFIVE]),
         "both distinct complete original origins")
    eight = descriptor["prior_eight"]
    restoration = records["original_eight/restoration.json"]
    fields(restoration,{"schema":"p196.b-finite3.original-eight-restoration.v1",
        "status":"ORIGINAL_EIGHT_AUTHENTICATED_NO_LEAN",
        "source_commit":native["source_commit"],"run_id":native["execution_run_id"],"run_attempt":1,
        "policy_sha256":descriptor["source_policy_sha256"],
        "descriptor_sha256":eight["descriptor_pin"]["sha256"],
        "completed_modules":policy["reuse_eight"]["completed_modules"],
        "original_actions_reused":32,"original_actions_repeated":0,
        "original_mathematical_modules":7,"original_mathematical_assertions":19,
        "original_definition_signatures":2,"definition_theorem_credit":0,
        "new_acceptance_claimed":False,"Lean_invocations":0,"ledger_writes":0,
        "original_whole_gate_status":"ISOLATED_ACCEPTANCE","origins":eight["original_contract_origins"]},
        "historical original-eight context")
    need(original["original_eight_restoration_sha256"] ==
            sha(texts["original_eight/restoration.json"]) and
         same(original["reused_contract_origins"],dict(eight["original_contract_origins"],
              **one_descriptor["original_contract_origins"])), "original nested provenance")
    one_restoration = records["original_one/restoration.json"]
    fields(one_restoration,{"schema":"p196.b-finite3.original-one-restoration.v1",
        "status":"ORIGINAL_BFIVE_AUTHENTICATED_NO_LEAN",
        "source_commit":native["source_commit"],"run_id":native["execution_run_id"],"run_attempt":1,
        "policy_sha256":descriptor["source_policy_sha256"],
        "descriptor_sha256":descriptor["prior_one"]["descriptor_pin"]["sha256"],
        "completed_modules":[BFIVE],"original_actions_reused":4,"original_actions_repeated":0,
        "original_mathematical_assertions":6,"definition_theorem_credit":0,
        "prior_eight_actions_reused":32,"prior_eight_actions_repeated":0,
        "fresh_modules":policy["target_order"][1:],"fresh_actions":8,"fresh_mathematical_assertions":9,
        "original_whole_gate_status":"FAILED_INCOMPLETE",
        "origins":one_descriptor["original_contract_origins"],
        "new_acceptance_claimed":False,"Lean_invocations":0,"ledger_writes":0},
        "original current-one receipt preserves its historical two-fresh plan")
    need(original["original_one_restoration_sha256"] == sha(texts["original_one/restoration.json"]),
         "original current-one receipt byte binding")
    fields(records["intake.json"],{"schema":"p196.b-finite3-original-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":native["source_commit"],"policy_sha256":descriptor["source_policy_sha256"],
        "accepted_inputs":331,"parsed_closure_count":334,"fresh_source_targets":2,
        "fresh_full_type_assertions":9,"reused_source_targets":1,
        "original_bfive_actions_reused":4,"original_bfive_actions_repeated":0,
        "original_bfive_mathematical_assertions":6,
        "full_type_assertions":15,"selected_original_finite8_modules":8,
        "original_finite8_actions_reused":32,"original_finite8_actions_repeated":0,
        "original_finite8_mathematical_assertions":19,"original_finite8_definition_signatures":2,
        "original_finite8_definition_theorem_credit":0,
        "Lean_invocations":0,"accepted_sources_recompiled":False,
        "accepted_objects_replayed":False,"ledger_writes":False,"traces_created":False},
        "original unchanged331 intake")
    need(sha(texts["targets/02_BGrowingYEightObstruction/strict-build-0.log"]) ==
         "189855722e28fc443abd58775d4a44b5ab2acc35f44ff825a9717b3130d2eb6f",
         "complete original failed Y diagnostic remains exact")
    return leaf,object_pin,origin

def validate_base(descriptor, records, one_descriptor, one_records, accepted323,
                  eight_bindings, eight_descriptor, policy, one):
    combined = one.validate_base(one_descriptor,one_records,accepted323,
                                 eight_bindings,eight_descriptor,policy)
    need(same(descriptor["accepted331"],one_descriptor["accepted331"]) and
         same(descriptor["prior_eight"],one_descriptor["prior_eight"]),
         "whole original331 descriptor remains unchanged")
    graph = records["parsed_imports.json"]
    need(set(graph) == set(combined) | set(policy["target_order"]) and len(graph) == 334 and
         all(graph[n] == b["imports"] for n,b in combined.items()) and
         all(graph[n] == policy["targets"][n]["imports"] for n in policy["target_order"]),
         "same complete original331 plus three source import graph")
    return combined

def validate_all(root, out, common, policy, descriptor, one, one_descriptor, previous, utility):
    cache,outer = out/CACHE,out/CACHE/"original"
    texts = {}
    for path in descriptor["text_pins"]:
        source = outer/path
        need(source.is_file() and not source.is_symlink(),"original-two text file")
        texts[path] = source.read_bytes()
    validate_texts(texts,descriptor)
    records = {path:json.loads(raw) for path,raw in texts.items() if path.endswith(".json")}
    result = validate_contract(texts,records,descriptor,policy,one_descriptor,utility.audit_axioms)
    for path,pin in descriptor["binary_pins"].items():
        source = outer/path
        need(source.is_file() and not source.is_symlink() and
             source.stat().st_size == pin["bytes"] <= 16*1048576 and
             common.digest(source) == pin["sha256"], "exact original-two binary member")
    one.original_metadata({key:common.jread(outer/(key+".original.json"))
                           for key in ("artifact","run","job")},descriptor)
    previous.transport_api_metadata({key:common.jread(cache/(key+".current.json"))
                                     for key in ("artifact","run","job")},descriptor)
    for context in ("one","eight"):
        previous.transport_api_metadata(
            {key:records["original_"+context+"/"+key+".current.json"]
             for key in ("artifact","run","job")},descriptor["prior_"+context])
    need(same(common.jread(outer/"receipt.json"),descriptor["original_transport_receipt"]) and
         common.digest(outer/"receipt.json") == descriptor["receipt_writer"]["sha256"],
         "original stdout value and exact selected receipt writer bytes")
    actual = set()
    for path in outer.rglob("*"):
        need(not path.is_symlink(),"no original-two cache symlink")
        if path.is_file():
            actual.add(path.relative_to(outer).as_posix())
    need(actual == previous.expected_archive_files(archive_view(descriptor)),
         "complete original-two cache inventory")
    archive = cache/"original.zip"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == descriptor["transport"]["artifact_bytes"] <= 2*1048576 and
         common.digest(archive) == descriptor["transport"]["artifact_sha256"],
         "whole original-two compact carrier retained")
    return result,records

def acquire(root, out, common, policy, descriptor, one, one_descriptor, reader, previous, utility):
    common.verify(root,out,root/CONTROL/"policy.json",policy)
    need(not (out/"payload").exists() and not (out/"execution.json").exists() and
         not (out/"acceptance.json").exists(), "authenticate original two before any payload copy")
    cache = out/CACHE
    need(not cache.exists() and not cache.is_symlink(),"fresh original-two cache")
    cache.mkdir()
    api,t = "https://api.github.com/repos/"+policy["repository"],descriptor["transport"]
    meta = {}
    for key,endpoint in (("artifact","/actions/artifacts/"+str(t["artifact_id"])),
                         ("run","/actions/runs/"+str(t["run_id"])),
                         ("job","/actions/jobs/"+str(t["job_id"]))):
        raw = reader.get(api+endpoint)
        need(len(raw) <= 1048576,"bounded original-two carrier metadata")
        with (cache/(key+".current.json")).open("xb") as stream:
            stream.write(raw)
        meta[key] = json.loads(raw)
    previous.transport_api_metadata(meta,descriptor)
    raw = reader.get(api+"/actions/artifacts/"+str(t["artifact_id"])+"/zip")
    need(len(raw) == t["artifact_bytes"] <= 2*1048576 and sha(raw) == t["artifact_sha256"],
         "exact original-two compact archive")
    archive = cache/"original.zip"
    with archive.open("xb") as stream:
        stream.write(raw)
    archive.chmod(0o444)
    del raw
    previous.unpack(archive,cache/"original",archive_view(descriptor))
    return validate_all(root,out,common,policy,descriptor,one,one_descriptor,previous,utility)

def seed_original_one(root, out, common, policy, descriptor, one, one_descriptor,
                      reader, previous, utility):
    common.verify(root,out,root/CONTROL/"policy.json",policy)
    need(not (out/"payload").exists() and not (out/"execution.json").exists() and
         not (out/"acceptance.json").exists(), "nested one authentication precedes payload")
    cache = out/one.CACHE
    need(not cache.exists() and not cache.is_symlink(),"fresh nested original-one cache")
    cache.mkdir()
    api,t = "https://api.github.com/repos/"+policy["repository"],one_descriptor["transport"]
    meta = {}
    for key,endpoint in (("artifact","/actions/artifacts/"+str(t["artifact_id"])),
                         ("run","/actions/runs/"+str(t["run_id"])),
                         ("job","/actions/jobs/"+str(t["job_id"]))):
        raw = reader.get(api+endpoint)
        need(len(raw) <= 1048576,"bounded unchanged original-one metadata")
        with (cache/(key+".current.json")).open("xb") as stream:
            stream.write(raw)
        meta[key] = json.loads(raw)
    previous.transport_api_metadata(meta,one_descriptor)
    nested = out/CACHE/"original/original_one/original.zip"
    need(nested.is_file() and not nested.is_symlink() and
         nested.stat().st_size == t["artifact_bytes"] <= 2*1048576 and
         common.digest(nested) == t["artifact_sha256"] and
         same(descriptor["prior_one"]["transport"],t), "authenticated nested one carrier")
    archive = cache/"original.zip"
    common.copy_exact(nested,archive,t["artifact_sha256"])
    previous.unpack(archive,cache/"original",one.archive_view(one_descriptor))
    return one.validate_all(root,out,common,policy,one_descriptor,previous,utility)

def acquire_and_restore_context(root, out, common, policy, eight_descriptor, eight,
                                one, reader, utility):
    descriptor = load_descriptor(root,common,policy,one)
    one_descriptor = one.load_descriptor(root,common,policy)
    previous = eight.prior_helper(root,common,policy)
    _,records = acquire(root,out,common,policy,descriptor,one,one_descriptor,reader,previous,utility)
    _,one_records = seed_original_one(root,out,common,policy,descriptor,one,
                                      one_descriptor,reader,previous,utility)
    bindings,locations,accepted323 = one.acquire_and_restore_eight(
        root,out,common,policy,eight_descriptor,eight,reader,utility,use_authenticated_cache=True)
    validate_base(descriptor,records,one_descriptor,one_records,accepted323,
                  bindings,eight_descriptor,policy,one)
    return bindings,locations,accepted323

def restoration_fields(policy, descriptor):
    return {"schema":"p196.b-finite3.original-two-restoration.v1",
        "status":"ORIGINAL_BFIVE_AND_W_AUTHENTICATED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":1,"policy_sha256":os.environ["PINS_SHA256"],
        "descriptor_sha256":policy["resume_two"]["descriptor_sha256"],
        "completed_modules":COMPLETED,"original_actions_reused":8,"original_actions_repeated":0,
        "original_mathematical_assertions":10,"definition_theorem_credit":0,
        "original_bfive_actions_reused":4,"original_w_actions_reused":4,
        "prior_eight_actions_reused":32,"prior_eight_actions_repeated":0,
        "fresh_modules":[YNAME],"fresh_actions":4,"fresh_mathematical_assertions":5,
        "original_whole_gate_status":"FAILED_INCOMPLETE",
        "origins":descriptor["original_contract_origins"],
        "child_original_one_context":{"kind":"UNCHANGED_LEGACY_RESTORE_PROTOCOL",
            "planned_fresh_modules":[NAME,YNAME],"planned_fresh_actions":8,
            "planned_fresh_mathematical_assertions":9,
            "current_execution_plan_owner":"resume_two"},
        "new_acceptance_claimed":False,"Lean_invocations":0,"ledger_writes":0}

def fixed_inputs(out, descriptor, previous):
    cache = out/CACHE
    expected = {"original.zip","restoration.json","artifact.current.json","run.current.json","job.current.json"}
    expected.update("original/"+p for p in previous.expected_archive_files(archive_view(descriptor)))
    actual,pins = set(),{}
    for path in cache.rglob("*"):
        need(not path.is_symlink(),"no original-two evidence symlink")
        if path.is_file():
            actual.add(path.relative_to(cache).as_posix())
            pins[path] = sha(path.read_bytes())
    need(actual == expected,"complete fixed original-two cache")
    for name in NODE_FILES:
        path = out/NODE/name
        need(path.is_file() and not path.is_symlink() and
             sha(path.read_bytes()) == descriptor["text_pins"][NODE+"/"+name]["sha256"],
             "unchanged copied original W node")
        pins[path] = sha(path.read_bytes())
    return pins

def validate_restored(root, out, common, policy, descriptor, one, one_descriptor,
                      eight, eight_descriptor, utility, accepted323, eight_bindings):
    previous = eight.prior_helper(root,common,policy)
    result,records = validate_all(root,out,common,policy,descriptor,one,one_descriptor,previous,utility)
    one_result,one_records = one.validate_all(root,out,common,policy,one_descriptor,previous,utility)
    validate_base(descriptor,records,one_descriptor,one_records,accepted323,
                  eight_bindings,eight_descriptor,policy,one)
    one_result = one.validate_restored(root,out,common,policy,one_descriptor,eight,
                                      eight_descriptor,utility,accepted323,eight_bindings)
    need(same(common.jread(out/CACHE/"restoration.json"),restoration_fields(policy,descriptor)),
         "current original-two Y-only restoration identity")
    need(same(one_result[0],descriptor["original_global_bindings"][BFIVE]) and
         same(one_result[2],descriptor["original_contract_origins"][BFIVE]) and
         same({k:one_result[1][k] for k in ("bytes","sha256")},descriptor["object_pins"][BFIVE]),
         "nested BFive whole leaf object and origin")
    binding = descriptor["source_targets"][NAME]
    need(out == ORIGINAL_OUT,"same original W command and output paths")
    for source,relative,wanted in (
        (out/"payload"/binding["source"],"payload/"+binding["source"],binding["source_sha256"]),
        (out/"payload"/binding["object"],"payload/"+binding["object"],result[1]["sha256"]),
        (out/"audits/BGrowingWMinimalGap.lean","audits/BGrowingWMinimalGap.lean",binding["audit_sha256"])):
        need(source.is_file() and not source.is_symlink() and common.digest(source) == wanted and
             common.digest(out/CACHE/"original"/relative) == wanted,
             "same restored original W source audit and object")
    fixed_inputs(out,descriptor,previous)
    need({p.name for p in (out/NODE).iterdir() if p.is_file()} == set(NODE_FILES) and
         all(p.is_file() and not p.is_symlink() for p in (out/NODE).iterdir()),
         "exact restored seven-file W target node")
    return ({BFIVE:one_result[0],NAME:result[0]},
            {BFIVE:one_result[1],NAME:result[1]},descriptor["original_contract_origins"])

def install(root, out, common, policy, descriptor, one, one_descriptor,
            eight, eight_descriptor, utility, accepted323, eight_bindings):
    common.verify(root,out,root/CONTROL/"policy.json",policy)
    previous = eight.prior_helper(root,common,policy)
    result,records = validate_all(root,out,common,policy,descriptor,one,one_descriptor,previous,utility)
    _,one_records = one.validate_all(root,out,common,policy,one_descriptor,previous,utility)
    validate_base(descriptor,records,one_descriptor,one_records,accepted323,
                  eight_bindings,eight_descriptor,policy,one)
    need(out == ORIGINAL_OUT and not (out/"execution.json").exists() and
         not (out/"acceptance.json").exists() and not (out/CACHE/"restoration.json").exists(),
         "fresh current stage and exact original W paths")
    binding = descriptor["source_targets"][NAME]
    need(common.digest(out/"payload"/binding["source"]) == binding["source_sha256"] and
         common.digest(out/"audits/BGrowingWMinimalGap.lean") == binding["audit_sha256"],
         "current selected W source and full4 audit remain exact")
    need(not (out/NODE).exists() and not (out/NODE).is_symlink() and
         not (out/"payload"/binding["object"]).exists() and
         not (out/"payload"/binding["object"]).is_symlink(), "never replace an original W output")
    # Both complete B contracts and original331 are authenticated before the first target object copy.
    one.install(root,out,common,policy,one_descriptor,eight,eight_descriptor,utility,
                accepted323,eight_bindings)
    common.copy_exact(out/CACHE/"original/payload"/binding["object"],
                      out/"payload"/binding["object"],result[1]["sha256"])
    for name in NODE_FILES:
        common.copy_exact(out/CACHE/"original"/NODE/name,out/NODE/name,
                          descriptor["text_pins"][NODE+"/"+name]["sha256"])
    common.atomic(out/CACHE/"restoration.json",restoration_fields(policy,descriptor))
    return validate_restored(root,out,common,policy,descriptor,one,one_descriptor,eight,
                             eight_descriptor,utility,accepted323,eight_bindings)
