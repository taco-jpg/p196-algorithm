#!/usr/bin/env python3
"""Restore four authenticated original contracts without a Lean invocation."""
import argparse, hashlib, importlib.util, json, os, stat, sys, zipfile
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
ORIGINAL_OUT = Path("/home/runner/work/_temp/finite8-stage-isolated")
ACTION_NAMES = ("strict-build-0", "official-same-object-replay-0",
                "audit-imported-endpoints-0", "explicit-full-type-and-axiom-audit")
NODE_FILES = ("execution.json", "target-0.json", "AuditTarget0.lean") + tuple(n+".log" for n in ACTION_NAMES)
EXTRA_FILES = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
CACHE = "original_four"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def same(left, right):
    return json.dumps(left, sort_keys=True, separators=(",",":")) == json.dumps(right, sort_keys=True, separators=(",",":"))

def fields(actual, expected, label):
    need(isinstance(actual, dict) and all(k in actual and same(actual[k],v)
         for k,v in expected.items()), label)

def node_for(index, name):
    return "targets/" + str(index).zfill(2) + "_" + name.rsplit(".",1)[1]

def load_descriptor(root, common, policy):
    common.scope(policy)
    cfg = policy["resume_four"]
    path = common.pinned(root, cfg["descriptor_file"], cfg["descriptor_sha256"])
    descriptor = common.jread(path)
    fields(descriptor, {"schema":"p196.finite8.original-four-fixed-inputs.v1",
        "repository":policy["repository"], "completed_modules":policy["target_order"][:4]},
        "fixed original-four descriptor")
    need(set(descriptor["source_targets"]) == set(descriptor["completed_modules"]) and
         len(descriptor["text_pins"]) == 51 and len(descriptor["object_pins"]) == 4,
         "exact original-four file and contract scope")
    fields(descriptor["transport"], {"source_commit":cfg["transport_source_commit"],
        "run_id":cfg["transport_run_id"], "job_id":cfg["transport_job_id"], "run_attempt":1,
        "status":"completed", "conclusion":"success", "artifact_id":cfg["artifact_id"],
        "artifact_name":cfg["artifact_name"], "artifact_bytes":cfg["artifact_bytes"],
        "artifact_sha256":cfg["artifact_sha256"], "artifact_expired":False},
        "fixed compact carrier identity")
    fields(descriptor["original_native"], {"source_commit":cfg["original_source_commit"],
        "run_id":cfg["original_run_id"], "job_id":cfg["original_job_id"], "run_attempt":1},
        "fixed original native identity")
    need(cfg["completed_modules"] == descriptor["completed_modules"] and
         cfg["fresh_modules"] == policy["target_order"][4:] and
         cfg["original_actions"] == 16 and cfg["fresh_actions"] == 16 and
         cfg["original_mathematical_assertions"] == 9 and
         cfg["original_definition_signatures"] == 2 and
         cfg["fresh_mathematical_assertions"] == 10, "four reused and four fresh contracts")
    return descriptor

def validate_text_pins(texts, descriptor):
    pins = descriptor["text_pins"]
    need(set(texts) == set(pins), "exact 51 original text names")
    for path, pin in pins.items():
        raw = texts[path]
        need(isinstance(raw, bytes) and len(raw) == pin["bytes"] <= 1048576 and
             sha(raw) == pin["sha256"], "exact original text: " + path)

def validate_contracts(texts, records, descriptor, policy, audit_axioms):
    order = descriptor["completed_modules"]
    original = records["execution.json"]
    old = records["policy.json"]
    fields(original, descriptor["original_global_fields"], "original failed whole-gate boundary")
    fields(original, {"schema":"p196.finite8-isolated-execution.v1",
        "target_order":policy["target_order"], "fresh_native_modules":order,
        "reused_native_modules":[], "original_completed_actions_reused":0,
        "original_actions_repeated":0, "reused_contract_origins":{},
        "reused_mixed_phase_origins":{}, "accepted_inputs":323,
        "accepted_dependency_compilation":False, "accepted_dependency_replay":False,
        "canonical_full_gate_pass":False, "native_ledger_entries_created":False,
        "stage1_target_objects_restored":0, "p196_status":"UNDECIDED",
        "preserved_stage1":policy["retained_stage1"],
        "utility_sha256":policy["utility_sha256"]}, "genuine original execution schema")
    need(set(original["targets"]) == set(order) and
         same(original["targets"], descriptor["original_global_bindings"]),
         "whole original four leaves remain exact")
    need(old["target_order"] == policy["target_order"] and
         old["runtime"] == policy["runtime"] and old["limits"] == policy["limits"] and
         old["input_modules"] == policy["input_modules"] and
         old["expected_provenance_counts"] == policy["expected_provenance_counts"] and
         same(old["retained_stage1"], policy["retained_stage1"]),
         "same original runtime, original323 and retained Stage1")
    need(sha(texts["accepted_inputs.json"]) == descriptor["original323_sha256"] and
         len(records["accepted_inputs.json"]) == 323 and
         all(b["new_compilation"] is False and b["new_replay"] is False
             for b in records["accepted_inputs.json"].values()),
         "unchanged original323 raw bindings")
    fields(records["intake.json"], {"source_commit":original["source_commit"],
        "policy_sha256":original["policy_sha256"], "accepted_inputs":323,
        "parsed_closure_count":331, "fresh_source_targets":8,
        "full_type_assertions":19, "definition_signature_checks":2,
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "Lean_invocations":0, "new_proof_acceptance_claimed":False,
        "stage1_target_objects_restored":0, "preserved_stage1":policy["retained_stage1"]},
        "original preparation, not whole-gate acceptance")
    fields(records["runtime.json"], {"status":"passed",
        "compiler_sha256":policy["runtime"]["compiler_sha256"],
        "checker_sha256":policy["runtime"]["checker_sha256"]}, "original pinned runtime")
    graph = records["parsed_imports.json"]
    need(len(graph) == 331 and all(graph[n] == b["imports"]
         for n,b in policy["targets"].items()), "unchanged complete original graph")
    objects, origins = {}, {}
    for index, name in enumerate(order):
        binding = policy["targets"][name]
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
            "run_attempt":original["run_attempt"], "job_id":descriptor["original_native"]["job_id"],
            "policy_sha256":original["policy_sha256"], "receipt":leaf["receipt"],
            "receipt_sha256":leaf["receipt_sha256"],
            "transport_source_commit":descriptor["transport"]["source_commit"],
            "transport_run_id":descriptor["transport"]["run_id"],
            "transport_artifact_id":descriptor["transport"]["artifact_id"]}
    need(len(objects) == 4 and sum(len(policy["targets"][n]["new_endpoints"]) for n in order) == 9 and
         sum(len(policy["targets"][n]["definition_endpoints"]) for n in order) == 2 and
         policy["targets"][order[0]]["new_endpoints"] == [],
         "nine original theorem assertions and two non-theorem API checks")
    return original["targets"], objects, origins

def original_api_metadata(meta, descriptor):
    n = descriptor["original_native"]
    fields(meta["artifact"], {"id":n["artifact_id"],
        "name":"direct196-finite8-stage-isolated-"+str(n["run_id"])+"-1",
        "size_in_bytes":n["artifact_bytes"], "digest":"sha256:"+n["artifact_sha256"]},
        "original failed-run artifact metadata")
    fields(meta["artifact"]["workflow_run"], {"id":n["run_id"], "head_sha":n["source_commit"]},
           "original artifact source")
    fields(meta["run"], {"id":n["run_id"], "head_sha":n["source_commit"], "run_attempt":1,
        "status":"completed", "conclusion":"failure"}, "original failed whole run")
    fields(meta["job"], {"id":n["job_id"], "run_id":n["run_id"],
        "status":"completed", "conclusion":"failure"}, "original failed whole job")

def transport_api_metadata(meta, descriptor):
    t = descriptor["transport"]
    fields(meta["artifact"], {"id":t["artifact_id"], "name":t["artifact_name"],
        "size_in_bytes":t["artifact_bytes"], "digest":"sha256:"+t["artifact_sha256"],
        "expired":False}, "exact unexpired compact artifact")
    fields(meta["artifact"]["workflow_run"], {"id":t["run_id"], "head_sha":t["source_commit"]},
           "compact artifact producer")
    fields(meta["run"], {"id":t["run_id"], "head_sha":t["source_commit"], "run_attempt":1,
        "status":"completed", "conclusion":"success"}, "exact successful transport run")
    fields(meta["job"], {"id":t["job_id"], "run_id":t["run_id"],
        "status":"completed", "conclusion":"success"}, "exact successful transport job")

def expected_archive_files(descriptor):
    return set(descriptor["text_pins"]) | set(descriptor["object_pins"]) | set(EXTRA_FILES)

def safe_archive_names(infos, expected):
    names = [i.filename for i in infos]
    need(len(names) <= 10000 and len(names) == len(set(names)), "bounded unique ZIP names")
    files = set()
    for info in infos:
        path = PurePosixPath(info.filename)
        need(not path.is_absolute() and ".." not in path.parts and
             "\\" not in info.filename and path.as_posix() == info.filename.rstrip("/") and
             stat.S_IFMT(info.external_attr >> 16) in (0,stat.S_IFREG,stat.S_IFDIR),
             "safe regular ZIP member")
        if info.is_dir():
            need(any(n.startswith(info.filename) for n in expected), "declared ZIP directory")
        else:
            need(info.filename in expected, "no unselected ZIP file")
            files.add(info.filename)
    need(files == expected, "all exact compact ZIP files")

def unpack(archive, destination, descriptor):
    t = descriptor["transport"]
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == t["artifact_bytes"] <= 2*1048576 and
         sha(archive.read_bytes()) == t["artifact_sha256"], "entire fixed compact archive")
    need(not destination.exists(), "fresh original cache")
    with zipfile.ZipFile(archive) as z:
        safe_archive_names(z.infolist(), expected_archive_files(descriptor))
        for path in sorted(expected_archive_files(descriptor)):
            pin = descriptor["text_pins"].get(path,descriptor["object_pins"].get(path))
            limit = 16*1048576 if path in descriptor["object_pins"] else 1048576
            info = z.getinfo(path)
            need(info.file_size <= limit, "bounded selected original member")
            raw = z.read(path)
            need(len(raw) == info.file_size, "complete selected original member")
            if pin is not None:
                need(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
                     "exact original member before cache copy")
            target = destination/path
            target.parent.mkdir(parents=True,exist_ok=True)
            with target.open("xb") as stream:
                stream.write(raw)
            target.chmod(0o444)

def validate_original(original, descriptor, policy, audit_axioms):
    texts = {}
    for path in descriptor["text_pins"]:
        source = original/path
        need(source.is_file() and not source.is_symlink(), "original text file")
        texts[path] = source.read_bytes()
    validate_text_pins(texts,descriptor)
    records = {path:json.loads(raw) for path,raw in texts.items() if path.endswith(".json")}
    result = validate_contracts(texts,records,descriptor,policy,audit_axioms)
    for path,pin in descriptor["object_pins"].items():
        source=original/path
        need(source.is_file() and not source.is_symlink() and source.stat().st_size == pin["bytes"] and
             sha(source.read_bytes()) == pin["sha256"], "authenticated original object")
    meta = {key:json.loads((original/(key+".original.json")).read_bytes())
            for key in ("artifact","run","job")}
    original_api_metadata(meta,descriptor)
    need(same(json.loads((original/"receipt.json").read_bytes()),
              descriptor["original_transport_receipt"]), "whole original extraction receipt")
    actual = set()
    for path in original.rglob("*"):
        need(not path.is_symlink(), "no symlink in original cache")
        if path.is_file():
            actual.add(path.relative_to(original).as_posix())
    need(actual == expected_archive_files(descriptor), "exact original cache files")
    return result, records

def restoration_fields(policy, descriptor, origins):
    return {"schema":"p196.finite8.original-four-restoration.v1",
        "status":"ORIGINAL_FOUR_RESTORED_NO_LEAN", "source_commit":os.environ["GITHUB_SHA"],
        "run_id":os.environ["GITHUB_RUN_ID"], "run_attempt":1,
        "policy_sha256":os.environ["PINS_SHA256"],
        "descriptor_sha256":policy["resume_four"]["descriptor_sha256"],
        "completed_modules":descriptor["completed_modules"], "original_actions_reused":16,
        "original_actions_repeated":0, "original_mathematical_assertions":9,
        "original_definition_signatures":2, "definitions_theorem_credit":0,
        "new_acceptance_claimed":False, "Lean_invocations":0, "ledger_writes":0,
        "original_whole_gate_status":"FAILED_INCOMPLETE", "origins":origins}

def current_context(out, descriptor, records, common):
    need(out == ORIGINAL_OUT and common.digest(out/"accepted_inputs.json") ==
         descriptor["original323_sha256"], "same isolated path and exact original323")
    current = common.jread(out/"runtime.json")
    fields(current, {key:records["runtime.json"][key] for key in
        ("status","compiler","checker","compiler_sha256","checker_sha256")},
        "same runtime paths and bytes without replaying original actions")
    for key in ("compiler","checker"):
        need(common.digest(Path(current[key])) == current[key+"_sha256"], "actual pinned runtime")

def validate_restored(root, out, common, policy, descriptor, utility):
    cache = out/CACHE
    archive = cache/"original.zip"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == descriptor["transport"]["artifact_bytes"] and
         common.digest(archive) == descriptor["transport"]["artifact_sha256"],
         "fixed compact archive retained")
    result, records = validate_original(cache/"original",descriptor,policy,utility.audit_axioms)
    current_context(out,descriptor,records,common)
    leaves, objects, origins = result
    meta = {key:common.jread(cache/(key+".current.json")) for key in ("artifact","run","job")}
    transport_api_metadata(meta,descriptor)
    need(same(common.jread(cache/"restoration.json"),
              restoration_fields(policy,descriptor,origins)), "exact current reuse receipt")
    for index,name in enumerate(descriptor["completed_modules"]):
        node=node_for(index,name)
        for filename in NODE_FILES:
            path=node+"/"+filename
            common.pinned(out,path,descriptor["text_pins"][path]["sha256"])
        common.pinned(out,"payload/"+policy["targets"][name]["source"],policy["targets"][name]["source_sha256"])
        common.pinned(out,"audits/"+name.rsplit(".",1)[1]+".lean",policy["targets"][name]["audit_sha256"])
        common.pinned(out,"payload/"+policy["targets"][name]["object"],objects[name])
    return leaves, objects, origins

def fixed_inputs(out, descriptor):
    cache=out/CACHE
    expected={"original.zip","restoration.json","artifact.current.json","run.current.json","job.current.json"}
    expected.update("original/"+p for p in expected_archive_files(descriptor))
    actual=set()
    pins={}
    for path in cache.rglob("*"):
        need(not path.is_symlink(),"no symlink in restored input cache")
        if path.is_file():
            actual.add(path.relative_to(cache).as_posix())
            pins[path]=sha(path.read_bytes())
    need(actual == expected,"complete exact restoration input cache")
    for index,name in enumerate(descriptor["completed_modules"]):
        for filename in NODE_FILES:
            path=out/node_for(index,name)/filename
            pins[path]=descriptor["text_pins"][path.relative_to(out).as_posix()]["sha256"]
    return pins

def restore(root, out, policy_path, policy, common, descriptor, reader, utility):
    common.verify(root,out,policy_path,policy)
    need(not (out/"execution.json").exists() and not (out/"acceptance.json").exists(),
         "no prior attempt or acceptance to overwrite")
    cache=out/CACHE
    need(not cache.exists() and not cache.is_symlink(),"fresh original-four cache")
    cache.mkdir()
    api="https://api.github.com/repos/"+policy["repository"]
    t=descriptor["transport"]
    meta={}
    for key,endpoint in (("artifact","/actions/artifacts/"+str(t["artifact_id"])),
                         ("run","/actions/runs/"+str(t["run_id"])),
                         ("job","/actions/jobs/"+str(t["job_id"]))):
        raw=reader.get(api+endpoint)
        need(len(raw)<=1048576,"bounded original carrier metadata")
        (cache/(key+".current.json")).write_bytes(raw)
        meta[key]=json.loads(raw)
    transport_api_metadata(meta,descriptor)
    raw=reader.get(api+"/actions/artifacts/"+str(t["artifact_id"])+"/zip")
    need(len(raw)==t["artifact_bytes"]<=2*1048576 and sha(raw)==t["artifact_sha256"],
         "exact bounded original-four carrier")
    archive=cache/"original.zip"
    with archive.open("xb") as stream:
        stream.write(raw)
    archive.chmod(0o444)
    del raw
    original=cache/"original"
    unpack(archive,original,descriptor)
    result,records=validate_original(original,descriptor,policy,utility.audit_axioms)
    current_context(out,descriptor,records,common)
    leaves,objects,origins=result
    # Authenticate all four complete contracts before any payload object becomes ready.
    for index,name in enumerate(descriptor["completed_modules"]):
        node=out/node_for(index,name)
        need(not node.exists() and not node.is_symlink(),"fresh original target receipt directory")
        b=policy["targets"][name]
        need(not (out/"payload"/b["object"]).exists() and
             not (out/"payload"/b["object"]).is_symlink(),"no target object before original authentication")
        common.pinned(out,"payload/"+b["source"],b["source_sha256"])
        common.pinned(out,"audits/"+name.rsplit(".",1)[1]+".lean",b["audit_sha256"])
    for index,name in enumerate(descriptor["completed_modules"]):
        node=node_for(index,name)
        for filename in NODE_FILES:
            path=node+"/"+filename
            common.copy_exact(original/path,out/path,descriptor["text_pins"][path]["sha256"])
        path="payload/"+policy["targets"][name]["object"]
        common.copy_exact(original/path,out/path,objects[name])
    common.atomic(cache/"restoration.json",restoration_fields(policy,descriptor,origins))
    checked=validate_restored(root,out,common,policy,descriptor,utility)
    need(same(checked,result),"original-four restoration readback")
    fixed_inputs(out,descriptor)
    return common.jread(cache/"restoration.json")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--policy",required=True)
    ap.add_argument("--out",required=True)
    args=ap.parse_args()
    root=Path.cwd().resolve()
    out=Path(args.out).resolve()
    policy_path=Path(args.policy).resolve()
    policy=json.loads(policy_path.read_bytes())
    path=root/CONTROL/"common.py"
    need(sha(path.read_bytes())==policy["program_sha256"][CONTROL+"/common.py"],"pinned common controller")
    spec=importlib.util.spec_from_file_location("finite8_resume_common",path)
    common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
    common.verify(root,out,policy_path,policy)
    descriptor=load_descriptor(root,common,policy)
    reader=common.load(root,common.READER,common.READER_SHA,"original_four_unchanged_reader")
    utility=common.load(root,policy["utility_path"],policy["utility_sha256"],"original_four_unchanged_utility")
    result=restore(root,out,policy_path,policy,common,descriptor,reader,utility)
    print(json.dumps(result,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()
