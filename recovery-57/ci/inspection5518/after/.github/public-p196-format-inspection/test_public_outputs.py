#!/usr/bin/env python3
"""Owned, offline tests for the exact public-output publication boundary."""
import argparse, base64, contextlib, copy, gzip, hashlib, io, json, os, shutil, sys, tempfile, unittest, urllib.error
from unittest import mock
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import publish_public_outputs as P

def write(path, raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(raw)
    return P.pin(raw)

def inventory_bytes(leaves):
    return b"".join((row["mode"]+" "+row["type"]+" "+row["sha"]+"\t"+name).encode()+b"\0"
                    for name,row in sorted(leaves.items()))

def stamp_terminal(evidence,state,index,result_raw,operation):
    terminal = {"schema":"p196.public-manifest-binding-cli.v1.terminal","status":"PASS",
                "operation":operation,"result":P.pin(result_raw),"map_written":True,"native_acceptance":False}
    phase = state["commands"][index]
    body = (json.dumps(terminal,sort_keys=True)+"\n").encode()
    stdout = Path(phase["streams"]["stdout"]["path"])
    phase["streams"]["stdout"]["identity"] = write(stdout,body)
    phase["captured_bytes"] = len(body)+phase["streams"]["stderr"]["identity"]["bytes"]
    saved = copy.deepcopy(phase);saved.pop("scope")
    write(evidence/"phases"/(phase["label"]+".result.json"),P.R.encoded(saved))

def multipart_fixture(folder):
    folder.mkdir()
    logical = P.encoded({"owned":True,"payload":"\u4f60"*5000})
    limit = min(4194304,P.BLOB_CAP)
    parts,records = [],{}
    name = "map-forward-inverse.json"
    for number,offset in enumerate(range(0,len(logical),limit)):
        relative = name+".parts/%04d.bin"%number
        identity = write(folder/relative,logical[offset:offset+limit])
        row = {"file":relative,"offset":offset,"identity":identity,"mode":"100644"}
        parts.append(row);records[relative] = {k:row[k] for k in ("file","identity","mode")}
    descriptor = {"schema":"p196.public-manifest-binding-cli.v1.multipart-json","original_name":name,
                  "encoding":"utf-8","whole":P.pin(logical),"parts":parts,"part_byte_limit":limit,
                  "complete_byte_inverse":True,"qualification":"Owned exact finite transport model."}
    records[name] = {"file":name,"identity":write(folder/name,P.encoded(descriptor)),"mode":"100644"}
    return logical,descriptor,records

def model(root):
    repo,controls,evidence = root/"repo",root/"controls",root/"evidence"
    for folder in (repo,controls,evidence):
        folder.mkdir()
    source = b"owned public source\n"
    source_pin = write(repo/"tools/public.py",source)
    control_pin = write(controls/"public_cli.py",b"owned control, never executed\n")
    plan_pin = write(controls/"public_binding_plan.json",b"owned exact plan, never executed\n")
    domains = {"catalog":P.CATALOG.copy(),
               "references":["docs/audit/checkpoint_inventory.tsv","docs/audit/external_links.tsv",
                             "docs/audit/reference_audit.json"],
               "checkpoints":P.CHECKPOINTS.copy()}
    paths = sorted(sum(domains.values(),[]))+[P.MANIFEST]
    before,after,old_bodies,new_bodies = {},{}, {},{}
    for path in paths:
        old = ("owned before: "+path+"\n").encode()
        new = old
        if path in (P.MANIFEST,P.CATALOG[0],P.CATALOG[1]):
            new = ("owned after: "+path+"\n").encode()
        if path != P.CATALOG[1]:
            old_bodies[path] = old
            before[path] = {"mode":"100644","type":"blob","sha":P.pin(old)["git_blob"]}
        new_bodies[path] = new
        after[path] = {"mode":"100644","type":"blob","sha":write(repo/path,new)["git_blob"]}
    before["tools/public.py"] = after["tools/public.py"] = {"mode":"100644","type":"blob","sha":source_pin["git_blob"]}
    lean_pin = write(repo/"lean/P196.lean",b"owned unchanged source\n")
    before["lean/P196.lean"] = after["lean/P196.lean"] = {"mode":"100644","type":"blob","sha":lean_pin["git_blob"]}
    base_tree = P.hierarchy(before)["root"]
    checked_tree = P.hierarchy(after)["root"]
    maintenance = {"schema":"p196.public.repository-maintenance.v1.config","mode":"final-maintenance",
                   "remote_writes":False,"target":{"commit":"a"*40,"tree":base_tree},
                   "source_pins":{"tools/public.py":source_pin},"control_pins":{"public_cli.py":control_pin,"public_binding_plan.json":plan_pin},
                   "commands":[{"stage":name,"argv":["python3","-B","tools/public.py","--owned-offline-model"],
                                "critical":True} for name in P.STAGES],
                   "declared_obsolete_generated_paths":[],"reviewed_manifest_transformation":True}
    for command in maintenance["commands"]:
        stage = command["stage"]
        if stage == "derive-complete-public-preservation-map":
            command["argv"] += ["--output","<external-evidence>/derive"]
        elif stage.startswith("bind-sweep-"):
            command["argv"] += ["--output","<external-evidence>/"+stage[len("bind-"):]+ "-bind"]
    maintenance_raw = P.encoded(maintenance)
    write(controls/"maintenance.json",maintenance_raw)
    config = {"schema":P.SCHEMA+".configuration","repository":P.REPOSITORY,
              "generated_domains":domains,"manifest_bytes":P.BLOB_CAP,"ref_writes":0,
              "original_endpoint_requests":0,"native_acceptance":False,"current_owner":None,"production_INPUT":None,
              "target":maintenance["target"],"target_files":len(before),
              "source_pins":maintenance["source_pins"],"control_pins":maintenance["control_pins"],
              "maintenance_configuration":P.pin(maintenance_raw)}
    before_raw,after_raw = inventory_bytes(before),inventory_bytes(after)
    state = {"schema":"p196.public.repository-maintenance.v1","status":"PASS_SELECTED_PUBLIC_COMMANDS",
             "mode":"final-maintenance","target":maintenance["target"],"failures":[],
             "configuration":P.pin(maintenance_raw),"runtime":P.RUNTIME_PIN,"driver":P.DRIVER_PIN,
             "native_acceptance":None,"main_publication":False,"direct_native_commands":0,
             "private_operations":0,"remote_writes":0,"checked_tree":checked_tree,
             "before_inventory":P.pin(before_raw),"after_inventory":P.pin(after_raw),
             "changed_paths":P.complete_delta(before,after,paths),
             "generated_sources":{"catalog_authority":"research_catalog.OUTPUTS","catalog":domains["catalog"],
                                  "reference_authority":"reference_audit_support.OUTPUTS","references":domains["references"],
                                  "checkpoint_authority":"unchanged audit_checkpoints.py write branch",
                                  "checkpoints":domains["checkpoints"]},
             "before_generated":[],"after_generated":[],"commands":[],"complete_copied_body_bytes":0}
    python,git = "/owned/python3","/owned/git"
    for label,argv in P.phase_domain(maintenance,repo,controls,evidence,python,git):
        argv = [checked_tree if x is None else x for x in argv]
        stdout = (before_raw if label.endswith("-before-tree-inventory") else
                  after_raw if label.endswith("-after-tree-inventory") else b"owned complete stream\n")
        stderr = b""
        streams = {}
        for name,body in (("stdout",stdout),("stderr",stderr)):
            path = evidence/"phases"/(label+"."+name)
            streams[name] = {"path":str(path),"identity":write(path,body)}
        phase = {"label":label,"argv":argv,"cwd":str(repo),"status":"PASS","exit_code":0,"failure":None,
                 "overflow":False,"stream_complete":True,"limits":P.MAINTENANCE_LIMITS.copy(),
                 "cleanup":{"complete":True,"survivors":[],"errors":[]},"streams":streams,
                 "captured_bytes":len(stdout)+len(stderr)}
        write(evidence/"phases"/(label+".result.json"),P.R.encoded(phase))
        phase["scope"] = "ordinary-public-repository-maintenance"
        state["commands"].append(phase)
    for side,bodies in (("before",old_bodies),("after",new_bodies)):
        for path in paths:
            if path not in bodies:
                state[side+"_generated"].append({"path":path,"present":False})
            else:
                body = bodies[path]
                relative = side+"/"+path
                current = write(evidence/relative,body)
                state[side+"_generated"].append({"path":path,"present":True,"identity":current,
                                                "evidence_path":relative})
                state["complete_copied_body_bytes"] += len(body)
    manifest_pin = P.pin(new_bodies[P.MANIFEST])
    stable = {"schema":"p196.public-manifest-binding-cli.v1.result","operation":"consistent","status":"PASS",
              "target":maintenance["target"],"plan":plan_pin,"map_written":True,"manifest_unchanged":True,
              "all_generated_families_stable":True,"before_manifest":manifest_pin,"after_manifest":manifest_pin,
              "generated_domains":domains,"native_acceptance":False,"private_operations":0,"remote_writes":0,
              "public_validator":{"scope":"unchanged public physical_migration.validate","map":manifest_pin,
                                  "passed":True,"errors":[],"native_acceptance":False}}
    write(evidence/"final-consistency/result.json",P.encoded(stable))
    proof_dirs = []
    for number,command in enumerate(maintenance["commands"]):
        stage = command["stage"]
        if stage == "derive-complete-public-preservation-map" or stage.startswith("bind-sweep-"):
            relative = command["argv"][command["argv"].index("--output")+1].removeprefix("<external-evidence>/")
            folder = evidence/relative
            before_body = old_bodies[P.MANIFEST] if not proof_dirs else new_bodies[P.MANIFEST]
            after_body = new_bodies[P.MANIFEST]
            proof = {"before":P.pin(before_body),"after":P.pin(after_body),"maximum_manifest_bytes":P.BLOB_CAP,
                     "forward":[],"inverse":[],"replacement_rows":0,"appended_rows":{},
                     "all_other_bytes_literal":True,"whole_inverse_exact":True,"decoded_events_compared":0}
            if before_body != after_body:
                proof["forward"] = [{"offset":0,"before":before_body.decode(),"after":after_body.decode()}]
                proof["inverse"] = [{"offset":0,"before":after_body.decode(),"after":before_body.decode()}]
            records = []
            for name,body in (("before-map.json",before_body),("after-map.json",after_body),
                              ("map-forward-inverse.json",P.encoded(proof))):
                records.append({"file":name,"identity":write(folder/name,body),"mode":"100644"})
            result = {"schema":"p196.public-manifest-binding-cli.v1.result","status":"PASS",
                      "operation":"derive" if not proof_dirs else "bind","target":maintenance["target"],
                      "plan":plan_pin,"generated_domains":domains,"map_written":True,
                      "native_acceptance":False,"remote_writes":0,"private_operations":0,
                      "before_manifest":P.pin(before_body),"after_manifest":P.pin(after_body),
                      "evidence_records":records,"complete_evidence_bytes_before_result":sum(x["identity"]["bytes"] for x in records),
                      "public_validator":{"scope":"unchanged public physical_migration.validate","map":P.pin(after_body),
                                          "passed":True,"errors":[],"native_acceptance":False}}
            if proof_dirs:
                result["family"] = stage.split("-")[-1]
            write(folder/"result.json",P.encoded(result))
            proof_dirs.append(relative)
            stamp_terminal(evidence,state,4+number,P.encoded(result),result["operation"])
        elif stage == "require-stable-complete-generated-sweep":
            stamp_terminal(evidence,state,4+number,P.encoded(stable),"consistent")
    write(evidence/"result.json",P.encoded(state))
    return {"root":root,"repo":repo,"controls":controls,"evidence":evidence,"config":config,
            "maintenance":maintenance,"maintenance_raw":maintenance_raw,"state":state,
            "before":before,"after":after,"stable":stable,"proof_dirs":proof_dirs,"python":python,"git":git}

def evaluate(f):
    return P.validate_evidence(f["config"],f["maintenance_raw"],P.encoded(f["state"]),
                               f["repo"],f["controls"],f["evidence"],f["python"],f["git"])

def resave_phase(f,index):
    phase = copy.deepcopy(f["state"]["commands"][index])
    phase.pop("scope")
    write(f["evidence"]/"phases"/(phase["label"]+".result.json"),P.R.encoded(phase))

def control_model(f):
    files = {name:P.pin(("owned-file:"+name).encode()) for name in
             ("publish_public_outputs.py","test_public_outputs.py","recover_public_inspection.py","process_runtime.py","catalog_source_payload.py")}
    activation = {"ref":"refs/heads/organization/synthetic-migration-fixtures-01",
                  "workflow_path":".github/workflows/verify-public-p196-reconcile.yml",
                  "workflow_name":"Reconcile complete public P196 migration metadata","job":"reconcile",
                  "parent":{"commit":"b"*40,"tree":"c"*40},"actor":"sodium-qed","actor_id":"128518157"}
    x = {"schema":P.SCHEMA+".Root-INPUT",
         "status":"ROOT_AUTHORIZED_SINGLE_VALIDATED_PUBLIC_OUTPUT_PUBLICATION",
         "configuration":P.pin(P.encoded(f["config"])),"files":files,
         "current_owner":None,"production_INPUT":None,"native_acceptance":False,
         "original_endpoint_requests":0,"automatic_retry":False,
         "not_before":"2026-12-31T00:00:00Z","expires":"2026-12-31T04:00:00Z",
         "activation":activation,
         "publication":{"mode":"CREATE_DETACHED_VALIDATED_PUBLIC_OUTPUTS","ref_writes":0,
                        "ordered_parents":[f["config"]["target"]],
                        "author":{"name":"Owned Fixture","email":"fixture@example.invalid","date":"2026-12-31T00:00:00Z"},
                        "message":"Owned offline public output fixture; no actual authorization"}}
    env = {"GITHUB_EVENT_NAME":"push","GITHUB_RUN_ATTEMPT":"1","GITHUB_REF":activation["ref"],
           "GITHUB_JOB":"reconcile","GITHUB_REPOSITORY":P.REPOSITORY,"GITHUB_REPOSITORY_ID":"1417407400",
           "GITHUB_REPOSITORY_OWNER_ID":"173271134","GITHUB_ACTOR":"sodium-qed",
           "GITHUB_ACTOR_ID":"128518157","GITHUB_WORKFLOW":activation["workflow_name"],
           "GITHUB_WORKFLOW_SHA":"d"*40,"GITHUB_SHA":"d"*40,"GITHUB_RUN_ID":"9001",
           "GITHUB_WORKFLOW_REF":P.REPOSITORY+"/"+activation["workflow_path"]+"@"+activation["ref"]}
    event = {"before":"b"*40,"after":"d"*40,"ref":activation["ref"],
             "forced":False,"deleted":False,"created":False,
             "repository":{"full_name":P.REPOSITORY,"id":1417407400},"sender":{"id":128518157}}
    return x,files,env,event

class MemoryGit:
    def __init__(self,config,plan,control,corrupt=None):
        self.config,self.plan,self.control = config,plan,control
        self.limits = P.network_config(config)["limits"]
        self.token = "owned-fixture-token-not-a-credential"
        self.calls,self.rows,self.blobs = [],[],{}
        self.corrupt = corrupt
    def journal(self,row):
        self.rows.append(row)
    def json(self,kind,key,method,url,data=None,expected=200,cap=None):
        self.calls.append((kind,key,method,url))
        if kind == "parent_commit":
            obj = {"sha":self.config["target"]["commit"],"tree":{"sha":self.config["target"]["tree"]}}
        elif kind == "parent_tree":
            obj = {"sha":self.config["target"]["tree"],"truncated":False,
                   "tree":self.plan["before_root"]["entries"]}
        elif kind == "blob_posts":
            body = base64.b64decode(data["content"],validate=True)
            sha = P.pin(body)["git_blob"];self.blobs[sha] = body
            obj = {"sha":"0"*40 if self.corrupt == "blob" else sha}
        elif kind == "blob_gets":
            body = self.blobs[key]
            obj = {"sha":key,"size":len(body),"encoding":"base64","content":base64.b64encode(body).decode()}
        elif kind == "tree_posts":
            self.tree_request = copy.deepcopy(data)
            obj = {"sha":self.plan["after_tree"]}
        elif kind == "tree_gets":
            expected_tree = next(v for v in self.plan["after_hierarchy"]["directories"].values() if v["sha"] == key)
            entries = copy.deepcopy(expected_tree["entries"])
            if self.corrupt == "tree" and entries:
                entries[0]["sha"] = "0"*40
            obj = {"sha":key,"truncated":False,"tree":entries}
        elif kind == "commit_posts":
            self.commit_request = copy.deepcopy(data)
            obj = {"sha":"e"*40}
        elif kind == "commit_gets":
            p = self.control["publication"]
            obj = {"sha":"e"*40,"tree":{"sha":self.plan["after_tree"]},
                   "parents":[{"sha":"f"*40 if self.corrupt == "commit" else self.config["target"]["commit"]}],
                   "message":p["message"],"author":p["author"],"committer":p["author"]}
        else:
            raise AssertionError("Unexpected endpoint "+kind)
        return obj,P.encoded(obj)

def real_checkout_fixture(root):
    """Local Git only; every setup child uses the literal reviewed runtime."""
    repo, phases, temporary = root/"real-child-repo", root/"real-child-setup", root/"real-child-tmp"
    for folder in (repo,phases,temporary):
        folder.mkdir(mode=0o700)
    git = shutil.which("git")
    P.need(git is not None,"OWNED_LOCAL_GIT_AVAILABLE")
    env = {"PATH":os.environ.get("PATH","/usr/bin:/bin"),"LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
           "TMPDIR":str(temporary),"GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1",
           "GIT_CONFIG_GLOBAL":"/dev/null","GIT_NO_REPLACE_OBJECTS":"1",
           "GIT_NO_LAZY_FETCH":"1","GIT_OPTIONAL_LOCKS":"0"}
    limits = {"cpu_seconds":1200,"wall_seconds":60,"address_space_bytes":8589934592,
              "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":1048576,
              "object_bytes":P.BLOB_CAP,"cleanup_seconds":5,"max_descendants":128,
              "max_tracked_processes":1024,"max_proc_entries":65536}
    P.R.enable_subreaper()
    cpu, deadline, setup = min(os.sched_getaffinity(0)), P.time.monotonic()+180, []
    def run(argv):
        phase = P.R.run_process("setup-%02d"%len(setup),[git]+argv,repo,env,phases,
                                limits,cpu,deadline)
        setup.append(phase)
        P.need(phase["status"] == "PASS" and phase["cleanup"]["complete"]
               and phase["stream_complete"] and type(phase["exit_code"]) is int
               and phase["exit_code"] == 0,"OWNED_REAL_SETUP_CHILD")
        return P.R.read_path(phase["streams"]["stdout"]["path"],1048576,True)
    run(["init","--quiet"])
    baseline, generated = b"owned baseline object\n", b"owned validated generated output\n"
    write(repo/"tracked.txt",baseline)
    run(["add","--","tracked.txt"])
    run(["-c","user.name=Owned Fixture","-c","user.email=fixture@example.invalid",
         "-c","commit.gpgsign=false","commit","--quiet","-m","Owned isolated baseline"])
    commit = run(["rev-parse","HEAD"]).decode("ascii").strip()
    tree = run(["rev-parse","HEAD^{tree}"]).decode("ascii").strip()
    expected_before = P.hierarchy({"tracked.txt":{"mode":"100644","type":"blob",
                                                "sha":P.pin(baseline)["git_blob"]}})["root"]
    P.need(tree == expected_before,"REAL_BASELINE_TREE_INDEPENDENT_CONSTRUCTOR")
    default_index = P.R.file_pin(str(repo/".git"/"index"),P.BLOB_CAP,True)
    write(repo/"tracked.txt",generated)
    checked = P.hierarchy({"tracked.txt":{"mode":"100644","type":"blob",
                                        "sha":P.pin(generated)["git_blob"]}})["root"]
    output = root/"real-publication"
    output.mkdir(mode=0o700)
    return {"repo":repo,"config":{"target":{"commit":commit,"tree":tree}},
            "plan":{"after_tree":checked},"out":output,"index":default_index,
            "generated":P.pin(generated),"setup":setup,"git":git,"run":run}



def source_fixture_gzip(body):
    compressed = bytearray(gzip.compress(body, compresslevel=9, mtime=0))
    compressed[9] = 255
    return bytes(compressed)

def owned_binary_pair(before, after):
    return {"method":"exact-binary-prefix-middle-suffix", "offset":0,
            "unchanged_suffix_bytes":0, "old_middle_base64":base64.b64encode(before).decode(),
            "new_middle_base64":base64.b64encode(after).decode(),
            "before":P.pin(before), "after":P.pin(after),
            "forward_exact":True, "inverse_exact":True}

def source_binding_record(folder, selector, original, prior, current, previous_path):
    pair = {"selection":copy.deepcopy(selector), "original_path":P.S.LEGACY_PATH,
            "previous_path":previous_path, "current_path":P.S.SOURCE_PATH,
            "relocating":previous_path == P.S.LEGACY_PATH,
            "original":P.pin(original), "prior":P.pin(prior), "current":P.pin(current),
            "decoded":P.S.source_catalog_receipt(current)}
    patches = []
    if prior != current:
        patch = {"path":P.S.SOURCE_PATH, "original_path":P.S.LEGACY_PATH,
                 "original_to_current":owned_binary_pair(original,current),
                 "prior_to_current":owned_binary_pair(prior,current),
                 "restoration_contract":"Owned complete original Git restoration fixture.",
                 "whole_forward_inverse":True}
        if pair["relocating"]:
            patch["path_transition"] = {
                "old_path":P.S.LEGACY_PATH, "new_path":P.S.SOURCE_PATH,
                "before":P.pin(prior), "after":P.pin(current), "selection":copy.deepcopy(selector),
                "decoded":pair["decoded"], "original_owner_preserved":True}
        patches.append(patch)
    records = {}
    for role,name,body in (("original","source-catalog/original.json",original),
                           ("prior","source-catalog/prior.bin",prior),
                           ("current","bound-generated/"+P.S.SOURCE_PATH,current)):
        records[name] = {"file":name, "identity":write(folder/name,body), "mode":"100644"}
    binding = {"family":"catalog", "source_catalog_pair":pair, "payload_patches":patches,
               "before_output_pins":{P.S.SOURCE_PATH:{"identity":P.pin(prior),"mode":"100644"}},
               "after_output_pins":{P.S.SOURCE_PATH:{"identity":P.pin(current),"mode":"100644"}}}
    return binding,records

@contextlib.contextmanager
def canonical_publication_fixture(f):
    original = b'[ {"source":"complete original","scope":"conditional"} ]\n'
    current = source_fixture_gzip(b'[{"source":"current generated","scope":"conditional"}]\n')
    selector = copy.deepcopy(P.S.TRANSITION)
    selector["original"] = selector["prior"] = P.pin(original)
    with mock.patch.object(P.S,"TRANSITION",selector):
        old,new = P.S.LEGACY_PATH,P.S.SOURCE_PATH
        old_bodies = {row["path"]:(f["evidence"]/row["evidence_path"]).read_bytes()
                      for row in f["state"]["before_generated"] if row["present"]}
        new_bodies = {row["path"]:(f["evidence"]/row["evidence_path"]).read_bytes()
                      for row in f["state"]["after_generated"] if row["present"]}
        old_bodies[old] = original
        new_bodies.pop(old); new_bodies[new] = current
        (f["repo"]/old).unlink()
        write(f["repo"]/new,current)
        f["before"][old] = {"mode":"100644","type":"blob","sha":P.pin(original)["git_blob"]}
        f["after"].pop(old)
        f["after"][new] = {"mode":"100644","type":"blob","sha":P.pin(current)["git_blob"]}
        domains = copy.deepcopy(f["config"]["generated_domains"])
        domains["catalog"] = P.CURRENT_CATALOG.copy()
        target = {"commit":"a"*40,"tree":P.hierarchy(f["before"])["root"]}
        maintenance,config,state = f["maintenance"],f["config"],f["state"]
        maintenance["target"] = config["target"] = state["target"] = target
        maintenance["catalog_source_encoding"] = copy.deepcopy(selector)
        maintenance["declared_obsolete_generated_paths"] = [old]
        config["catalog_source_encoding"] = copy.deepcopy(selector)
        config["generated_domains"] = domains
        config["target_files"] = len(f["before"])
        f["maintenance_raw"] = P.encoded(maintenance)
        write(f["controls"]/"maintenance.json",f["maintenance_raw"])
        config["maintenance_configuration"] = state["configuration"] = P.pin(f["maintenance_raw"])
        state["checked_tree"] = P.hierarchy(f["after"])["root"]
        state["generated_sources"]["catalog"] = domains["catalog"]
        paths = P.selected_paths(config)
        state["changed_paths"] = P.complete_delta(f["before"],f["after"],paths,selector)
        inventories = {"before-tree-inventory":inventory_bytes(f["before"]),
                       "after-tree-inventory":inventory_bytes(f["after"])}
        state["before_inventory"] = P.pin(inventories["before-tree-inventory"])
        state["after_inventory"] = P.pin(inventories["after-tree-inventory"])
        expected = P.phase_domain(maintenance,f["repo"],f["controls"],f["evidence"],f["python"],f["git"])
        for index,((label,argv),phase) in enumerate(zip(expected,state["commands"])):
            phase["argv"] = [state["checked_tree"] if x is None else x for x in argv]
            stem = label.split("-",1)[1]
            if stem in inventories:
                phase["streams"]["stdout"]["identity"] = write(Path(phase["streams"]["stdout"]["path"]),
                                                               inventories[stem])
                phase["captured_bytes"] = len(inventories[stem])+phase["streams"]["stderr"]["identity"]["bytes"]
            resave_phase(f,index)
        state["complete_copied_body_bytes"] = 0
        for side,bodies in (("before",old_bodies),("after",new_bodies)):
            state[side+"_generated"] = []
            for path in paths+[old]:
                row = {"path":path,"present":path in bodies}
                if row["present"]:
                    body = bodies[path];relative=side+"/"+path
                    row.update(identity=write(f["evidence"]/relative,body),evidence_path=relative)
                    state["complete_copied_body_bytes"] += len(body)
                state[side+"_generated"].append(row)
        source_number = 0
        for number,command in enumerate(maintenance["commands"]):
            stage = command["stage"]
            if stage != "derive-complete-public-preservation-map" and not stage.startswith("bind-sweep-"):
                continue
            relative = command["argv"][command["argv"].index("--output")+1].removeprefix("<external-evidence>/")
            folder = f["evidence"]/relative
            result = P.parsed((folder/"result.json").read_bytes())
            result["target"],result["generated_domains"] = target,domains
            records = {row["file"]:row for row in result["evidence_records"]}
            if stage.startswith("bind-sweep-"):
                family = stage.split("-")[-1]
                binding = {"family":family,"before_output_pins":{},"after_output_pins":{},
                           "payload_patches":[]}
                for path in domains[family]:
                    body = new_bodies[path]
                    binding["before_output_pins"][path] = {"identity":P.pin(body),"mode":"100644"}
                    binding["after_output_pins"][path] = {"identity":P.pin(body),"mode":"100644"}
                if family == "catalog":
                    prior = original if source_number == 0 else current
                    previous_path = old if source_number == 0 else new
                    source,source_records = source_binding_record(folder,selector,original,prior,current,previous_path)
                    binding.update(source_catalog_pair=source["source_catalog_pair"],
                                   payload_patches=source["payload_patches"])
                    binding["before_output_pins"][new] = source["before_output_pins"][new]
                    binding["after_output_pins"][new] = source["after_output_pins"][new]
                    records.update(source_records)
                    source_number += 1
                records["binding.json"] = {"file":"binding.json",
                                           "identity":write(folder/"binding.json",P.encoded(binding)),
                                           "mode":"100644"}
                result["before_outputs"] = binding["before_output_pins"]
                result["after_outputs"] = binding["after_output_pins"]
            result["evidence_records"] = list(records.values())
            result["complete_evidence_bytes_before_result"] = sum(row["identity"]["bytes"] for row in records.values())
            result_raw=P.encoded(result);write(folder/"result.json",result_raw)
            stamp_terminal(f["evidence"],state,4+number,result_raw,result["operation"])
        f["stable"]["target"],f["stable"]["generated_domains"] = target,domains
        stable_raw = P.encoded(f["stable"])
        write(f["evidence"]/"final-consistency/result.json",stable_raw)
        index = next(i for i,row in enumerate(maintenance["commands"])
                     if row["stage"] == "require-stable-complete-generated-sweep")
        stamp_terminal(f["evidence"],state,4+index,stable_raw,"consistent")
        f["source_original"],f["source_current"],f["source_selector"] = original,current,selector
        yield f


class Cases(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.f = model(Path(self.temp.name))
    def test01_exact_output_authorities_and_twenty_paths(self):
        paths = P.selected_paths(self.f["config"])
        self.assertEqual(len(paths),20);self.assertEqual(paths[-1],P.MANIFEST)
        self.assertEqual(set(paths[:-1]),set(P.CATALOG+self.f["config"]["generated_domains"]["references"]+P.CHECKPOINTS))
    def test02_duplicate_or_extra_output_refuses(self):
        for mode in ("duplicate","extra"):
            c = copy.deepcopy(self.f["config"])
            c["generated_domains"]["references"] = ([P.CATALOG[0],"x","y"] if mode == "duplicate" else ["a","b","c","d"])
            with self.assertRaises(P.C.Refuse):
                P.selected_paths(c)
    def test03_raw_cap_and_boolean_cap_refuse(self):
        for cap in (True,P.BLOB_CAP+1,P.BLOB_CAP-1):
            c = copy.deepcopy(self.f["config"]);c["manifest_bytes"] = cap
            with self.assertRaises(P.C.Refuse):
                P.selected_paths(c)
        self.assertEqual(P.BLOB_CAP,100663296)
    def test04_complete_inventory_and_git_order(self):
        leaf = {"mode":"100644","type":"blob","sha":"1"*40}
        leaves = {"a/child":leaf,"a.c":leaf}
        self.assertEqual(P.inventory(inventory_bytes(leaves)),leaves)
        child = b"100644 child\0"+bytes.fromhex("1"*40)
        child_sha = hashlib.sha1(b"tree "+str(len(child)).encode()+b"\0"+child).hexdigest()
        root = b"100644 a.c\0"+bytes.fromhex("1"*40)+b"40000 a\0"+bytes.fromhex(child_sha)
        expected = hashlib.sha1(b"tree "+str(len(root)).encode()+b"\0"+root).hexdigest()
        self.assertEqual(P.hierarchy(leaves)["root"],expected)
    def test05_incomplete_duplicate_or_unsafe_inventory_refuses(self):
        good = inventory_bytes({"x":{"mode":"100644","type":"blob","sha":"1"*40}})
        for raw in (good[:-1],good+good,good.replace(b"\tx\0",b"\t../x\0"),
                    good.replace(b"100644 blob",b"160000 blob")):
            with self.assertRaises((P.C.Refuse,P.R.Refusal,ValueError)):
                P.inventory(raw)
    def test06_complete_tree_forward_and_inverse(self):
        f = self.f
        rows = P.complete_delta(f["before"],f["after"],P.selected_paths(f["config"]))
        self.assertEqual({x["path"] for x in rows},{P.MANIFEST,P.CATALOG[0],P.CATALOG[1]})
        restored = copy.deepcopy(f["after"])
        for row in rows:
            if row["kind"] == "A":
                del restored[row["path"]]
            else:
                restored[row["path"]] = {"mode":row["old_mode"],"type":"blob","sha":row["old_blob"]}
        self.assertEqual(P.hierarchy(restored)["root"],f["config"]["target"]["tree"])
        self.assertEqual(restored,f["before"])
    def test07_unselected_change_deletion_or_mode_refuses(self):
        for kind in ("source","delete","mode"):
            after = copy.deepcopy(self.f["after"])
            if kind == "source":after["lean/P196.lean"]["sha"] = "0"*40
            if kind == "delete":del after[P.CATALOG[0]]
            if kind == "mode":after[P.CATALOG[0]]["mode"] = "100755"
            with self.assertRaises(P.C.Refuse):
                P.complete_delta(self.f["before"],after,P.selected_paths(self.f["config"]))
    def test08_exact_config_derived_forty_eight_phases(self):
        f = self.f
        rows = P.phase_domain(f["maintenance"],f["repo"],f["controls"],f["evidence"],f["python"],f["git"])
        self.assertEqual(len(rows),4+len(f["maintenance"]["commands"])+5)
        self.assertEqual(rows[4][0],"005-owned-manifest-binding-cases")
        self.assertEqual(rows[-1][0],"048-after-tree-inventory")
    def test09_changed_stage_domain_refuses(self):
        for mode in ("missing","swapped"):
            c = copy.deepcopy(self.f["maintenance"])
            if mode == "missing":c["commands"].pop()
            else:c["commands"][0],c["commands"][1] = c["commands"][1],c["commands"][0]
            with self.assertRaises(P.C.Refuse):
                P.phase_domain(c,self.f["repo"],self.f["controls"],self.f["evidence"],"/p","/g")
    def test10_successful_full_evidence_and_output_pins(self):
        result = evaluate(self.f)
        self.assertEqual(result["checked_phases"],48);self.assertEqual(result["selected_commands"],39)
        self.assertEqual(len(result["outputs"]),20);self.assertEqual(len(result["changes"]),3)
        self.assertEqual(result["after_tree"],self.f["state"]["checked_tree"])
    def test11_failed_or_missing_phase_refuses_before_publication(self):
        before = copy.deepcopy(self.f["state"])
        for mode in ("failed","missing"):
            self.f["state"] = copy.deepcopy(before)
            if mode == "failed":
                self.f["state"]["commands"][20]["status"] = "FAILED";resave_phase(self.f,20)
            else:self.f["state"]["commands"].pop()
            with self.assertRaises(P.C.Refuse):
                evaluate(self.f)
    def test12_boolean_exit_or_incomplete_cleanup_refuses(self):
        before = copy.deepcopy(self.f["state"])
        for mode in ("boolean","cleanup","limit"):
            self.f["state"] = copy.deepcopy(before)
            phase = self.f["state"]["commands"][4]
            if mode == "boolean":phase["exit_code"] = False
            elif mode == "cleanup":phase["cleanup"]["complete"] = False
            else:phase["limits"]["address_space_bytes"] += 1
            resave_phase(self.f,4)
            with self.assertRaises(P.C.Refuse):
                evaluate(self.f)
    def test13_changed_stream_or_phase_body_refuses(self):
        phase = self.f["state"]["commands"][4]
        path = Path(phase["streams"]["stdout"]["path"])
        raw = path.read_bytes()
        write(path,raw+b"changed")
        with self.assertRaises(P.C.Refuse):
            evaluate(self.f)
        write(path,raw)
        saved = self.f["evidence"]/"phases"/(phase["label"]+".result.json")
        write(saved,P.encoded({"status":"PASS"}))
        with self.assertRaises(P.C.Refuse):
            evaluate(self.f)
    def test14_missing_or_changed_output_snapshot_refuses(self):
        path = self.f["evidence"]/"after"/P.MANIFEST
        raw = path.read_bytes()
        write(path,raw+b"changed")
        with self.assertRaises(P.C.Refuse):
            evaluate(self.f)
        write(path,raw)
        self.f["state"]["after_generated"].pop()
        with self.assertRaises(P.C.Refuse):
            evaluate(self.f)
    def test15_unstable_sweep_or_changed_validator_refuses(self):
        for mode in ("unstable","validator"):
            stable = copy.deepcopy(self.f["stable"])
            if mode == "unstable":stable["all_generated_families_stable"] = False
            else:stable["public_validator"]["errors"] = ["owned failing validator"]
            wire = P.encoded(stable)
            write(self.f["evidence"]/"final-consistency/result.json",wire)
            index = next(i for i,row in enumerate(self.f["maintenance"]["commands"]) if row["stage"] == "require-stable-complete-generated-sweep")
            stamp_terminal(self.f["evidence"],self.f["state"],4+index,wire,"consistent")
            with self.assertRaises(P.C.Refuse):
                evaluate(self.f)
    def test16_changed_tree_or_source_identity_refuses(self):
        state = copy.deepcopy(self.f["state"])
        self.f["state"]["checked_tree"] = "0"*40
        with self.assertRaises(P.C.Refuse):
            evaluate(self.f)
        self.f["state"] = state
        write(self.f["repo"]/"tools/public.py",b"changed source\n")
        with self.assertRaises(P.C.Refuse):
            evaluate(self.f)
    def test17_unbound_expired_or_ref_authority_refuses(self):
        x,files,env,event = control_model(self.f)
        raw = P.encoded(x);now = P.C.timestamp("2026-12-31T01:00:00Z")
        _,context = P.control_scope(raw,P.pin(raw),P.encoded(self.f["config"]),files,now,env,event)
        self.assertEqual(context["run_id"],"9001")
        for mode in ("unbound","expired","ref","owner"):
            bad = copy.deepcopy(x);when = now
            if mode == "unbound":bad["publication"]["ordered_parents"] = None
            elif mode == "expired":when = P.C.timestamp("2026-12-31T05:00:00Z")
            elif mode == "ref":bad["publication"]["ref_writes"] = 1
            else:bad["current_owner"] = {"borrowed":879}
            wire = P.encoded(bad)
            with self.assertRaises(P.C.Refuse):
                P.control_scope(wire,P.pin(wire),P.encoded(self.f["config"]),files,when,env,event)
    def test18_complete_current_case_domain_is_required(self):
        files = {"owned":P.pin(b"fixture")};context = {"run_id":"9001"}
        receipt = {"schema":P.SCHEMA+".owned-cases","status":"PASS","source_files":files,"producer":context,
                   "expected":len(P.CASE_NAMES),"run":len(P.CASE_NAMES),"failed":0,"skipped":0,"network_requests":0,
                   "cases":[{"name":name,"status":"PASS"} for name in P.CASE_NAMES]}
        self.assertEqual(P.cases_scope(P.encoded(receipt),files,context),P.pin(P.encoded(receipt)))
        for key,value in (("failed",False),("run",len(P.CASE_NAMES)-1),("cases",receipt["cases"][:-1])):
            bad = copy.deepcopy(receipt);bad[key] = value
            with self.assertRaises(P.C.Refuse):
                P.cases_scope(P.encoded(bad),files,context)
    def test19_zero_original_endpoints_and_one_shot_git(self):
        class Never:
            def open(self,*args,**kwargs):
                raise AssertionError("No external request is permitted in this test")
        c = P.network_config(self.f["config"])
        n = P.C.Network(c,"owned-fixture-token-not-a-credential",self.f["root"],Never())
        for kind,url in (("artifact_metadata",P.C.API+"/actions/artifacts/0"),
                         ("original_zip",P.C.API+"/actions/artifacts/0/zip"),
                         ("storage","https://example.blob.core.windows.net/a"),
                         ("ref_posts",P.C.API+"/git/refs")):
            with self.assertRaises(P.C.Refuse):
                n.once(kind,"owned","GET",url)
        self.assertEqual(n.counts,{})
    def test20_large_blob_framing_and_exact_readback(self):
        plan = evaluate(self.f);control,_,_,_ = control_model(self.f)
        n = MemoryGit(self.f["config"],plan,control)
        raw = bytes(range(256))*(5*1024*1024//256)
        self.assertGreater(len(raw),4194304)
        publisher = P.C.Publisher(n)
        self.assertEqual(publisher.blob(raw),P.pin(raw))
        self.assertEqual(publisher.blob(raw),P.pin(raw))
        self.assertEqual([x[0] for x in n.calls],["blob_posts","blob_gets"])
        self.assertLessEqual(4*((P.BLOB_CAP+2)//3)+2*((4*((P.BLOB_CAP+2)//3)+59)//60)+16384,P.WIRE_CAP)
        n.limits["blob_bytes"] = len(raw)-1
        with self.assertRaises(P.C.Refuse):
            P.C.Publisher(n).blob(raw)
    def test21_complete_immediate_tree_provider_refuses_corruption(self):
        plan = evaluate(self.f);expected = plan["before_root"]
        good = {"sha":expected["sha"],"truncated":False,"tree":expected["entries"]}
        P.provider_tree(good,expected,expected["sha"])
        for mode in ("missing","wrong","truncated"):
            bad = copy.deepcopy(good)
            if mode == "missing":bad["tree"].pop()
            elif mode == "wrong":bad["tree"][0]["sha"] = "0"*40
            else:bad["truncated"] = True
            with self.assertRaises(P.C.Refuse):
                P.provider_tree(bad,expected,expected["sha"])
    def test22_exact_detached_publication_and_unchanged_parent(self):
        plan = evaluate(self.f);control,_,_,_ = control_model(self.f)
        n = MemoryGit(self.f["config"],plan,control)
        out = self.f["root"]/"publication";out.mkdir()
        result = P.publish(n,self.f["config"],control,plan,self.f["evidence"],out)
        self.assertEqual(result["tree"],self.f["state"]["checked_tree"])
        self.assertEqual(result["ordered_parents"],["a"*40]);self.assertEqual(result["ref_updates"],0)
        self.assertEqual(n.tree_request["base_tree"],self.f["config"]["target"]["tree"])
        self.assertEqual(len(n.tree_request["tree"]),3)
        self.assertTrue(all("/actions/" not in row[3] and "/refs" not in row[3] for row in n.calls))
    def test23_wrong_blob_tree_commit_readbacks_refuse(self):
        plan = evaluate(self.f);control,_,_,_ = control_model(self.f)
        for kind in ("blob","tree","commit"):
            n = MemoryGit(self.f["config"],plan,control,kind)
            out = self.f["root"]/("bad-"+kind);out.mkdir()
            with self.assertRaises(P.C.Refuse):
                P.publish(n,self.f["config"],control,plan,self.f["evidence"],out)
    def test24_failed_post_is_consumed_without_retry(self):
        class Failure:
            def __init__(self):self.calls = 0
            def open(self,*args,**kwargs):
                self.calls += 1
                raise urllib.error.URLError("Owned transport failure")
        opener = Failure()
        n = P.C.Network(P.network_config(self.f["config"]),"owned-fixture-token-not-a-credential",
                        self.f["root"],opener)
        with self.assertRaises(urllib.error.URLError):
            n.once("blob_posts","1"*40,"POST",P.C.API+"/git/blobs",b"{}")
        with self.assertRaises(P.C.Refuse):
            n.once("blob_posts","1"*40,"POST",P.C.API+"/git/blobs",b"{}")
        self.assertEqual(opener.calls,1);self.assertEqual(n.counts,{"blob_posts":1})

    def test25_complete_small_json_proof_forward_inverse(self):
        f = self.f;folder = f["evidence"]/f["proof_dirs"][0]
        result = P.parsed((folder/"result.json").read_bytes())
        records = {x["file"]:x for x in result["evidence_records"]}
        proof,receipt = P.proof_json(folder,records)
        before,after = (folder/"before-map.json").read_bytes(),(folder/"after-map.json").read_bytes()
        P.verify_splices(before,after,proof["forward"]);P.verify_splices(after,before,proof["inverse"])
        self.assertEqual(receipt["parts"],[])
        self.assertEqual(receipt["logical_proof"],records["map-forward-inverse.json"]["identity"])
    def test26_complete_typed_multipart_unicode_proof(self):
        with mock.patch.object(P,"BLOB_CAP",4096):
            folder = self.f["root"]/"multipart-positive"
            logical,descriptor,records = multipart_fixture(folder)
            result,receipt = P.proof_json(folder,records)
            self.assertEqual(result,P.parsed(logical))
            self.assertEqual(receipt["logical_proof"],P.pin(logical))
            self.assertEqual(receipt["parts"],descriptor["parts"])
            self.assertTrue(any(len((folder/r["file"]).read_bytes()) == 4096 for r in descriptor["parts"]))
    def test27_missing_wrong_offset_mode_or_part_refuses(self):
        with mock.patch.object(P,"BLOB_CAP",4096):
            for mode in ("missing","offset","mode","body"):
                folder = self.f["root"]/("multipart-"+mode)
                _,descriptor,records = multipart_fixture(folder)
                if mode == "missing":descriptor["parts"].pop()
                elif mode == "offset":descriptor["parts"][0]["offset"] = False
                elif mode == "mode":descriptor["parts"][0]["mode"] = "100755"
                else:
                    path = folder/descriptor["parts"][0]["file"]
                    body = path.read_bytes();write(path,b"x"+body[1:])
                name = "map-forward-inverse.json"
                records[name]["identity"] = write(folder/name,P.encoded(descriptor))
                with self.assertRaises(P.C.Refuse):
                    P.proof_json(folder,records)
    def test28_all_ten_original_proof_stages_are_bound(self):
        result = evaluate(self.f)
        rows = result["complete_map_proofs"]["records"]
        self.assertEqual(len(rows),10)
        self.assertTrue(rows[0]["stage"].startswith("derive-"))
        self.assertEqual([r["stage"] for r in rows[1:]],
                         [x for x in P.STAGES if x.startswith("bind-sweep-")])
        self.assertEqual(rows[-1]["after"],P.pin((self.f["repo"]/P.MANIFEST).read_bytes()))
    def test29_wrong_splice_or_false_whole_identity_refuses(self):
        for rows in ([{"offset":False,"before":"ab","after":"xy"}],
                     [{"offset":0,"before":"ac","after":"xy"}],
                     [{"offset":0,"before":"ab","after":"xz"}]):
            with self.assertRaises(P.C.Refuse):
                P.verify_splices(b"ab",b"xy",rows)
        with mock.patch.object(P,"BLOB_CAP",4096):
            folder = self.f["root"]/"wrong-whole"
            _,descriptor,records = multipart_fixture(folder)
            descriptor["whole"]["sha256"] = "0"*64
            name = "map-forward-inverse.json"
            records[name]["identity"] = write(folder/name,P.encoded(descriptor))
            with self.assertRaises(P.C.Refuse):
                P.proof_json(folder,records)
    def test30_unrecorded_parts_or_false_evidence_totals_refuse(self):
        with mock.patch.object(P,"BLOB_CAP",4096):
            folder = self.f["root"]/"extra-part"
            _,descriptor,records = multipart_fixture(folder)
            write(folder/"map-forward-inverse.json.parts/9999.bin",b"owned extra")
            with self.assertRaises(P.C.Refuse):
                P.proof_json(folder,records)
        folder = self.f["evidence"]/self.f["proof_dirs"][0]
        result = P.parsed((folder/"result.json").read_bytes())
        result["complete_evidence_bytes_before_result"] += 1
        raw = P.encoded(result);write(folder/"result.json",raw)
        command_index = next(i for i,x in enumerate(self.f["maintenance"]["commands"])
                             if x["stage"] == "derive-complete-public-preservation-map")
        stamp_terminal(self.f["evidence"],self.f["state"],4+command_index,raw,"derive")
        with self.assertRaises(P.C.Refuse):
            evaluate(self.f)

    def test31_real_fresh_checkout_preserves_private_index(self):
        f = real_checkout_fixture(self.f["root"])
        phases = P.fresh_checkout(f["repo"],f["config"],f["plan"],f["out"])
        self.assertEqual(len(phases),4)
        for phase in phases:
            self.assertEqual(phase["status"],"PASS")
            self.assertIs(type(phase["exit_code"]),int)
            self.assertEqual(phase["exit_code"],0)
            self.assertEqual(phase["spawn_outcome"],"PROCESS_RETURNED")
            self.assertIs(type(phase["pid"]),int)
            self.assertTrue(phase["stream_complete"])
            self.assertTrue(phase["cleanup"]["complete"])
            self.assertEqual(phase["cleanup"]["survivors"],[])
            self.assertEqual(phase["cleanup"]["errors"],[])
            self.assertEqual(phase["limits"]["cpu_seconds"],1200)
            self.assertEqual(phase["limits"]["address_space_bytes"],8589934592)
            self.assertEqual(phase["limits"]["wall_seconds"],180)
        final = P.R.read_path(phases[-1]["streams"]["stdout"]["path"],P.STREAM_CAP,True)
        self.assertEqual(final.decode("ascii").strip(),f["plan"]["after_tree"])
        self.assertEqual(P.R.file_pin(str(f["repo"]/".git"/"index"),P.BLOB_CAP,True),f["index"])
        self.assertTrue((f["out"]/"private-after.index").is_file())
        self.assertEqual(f["run"](["rev-parse","HEAD"]).decode("ascii").strip(),
                         f["config"]["target"]["commit"])
        self.assertEqual(P.R.file_pin(str(f["repo"]/"tracked.txt"),P.BLOB_CAP,True),f["generated"])

    def test32_real_fresh_checkout_wrong_tree_refuses(self):
        f = real_checkout_fixture(self.f["root"])
        wrong = {"after_tree":f["config"]["target"]["tree"]}
        self.assertNotEqual(wrong["after_tree"],f["plan"]["after_tree"])
        with self.assertRaisesRegex(P.C.Refuse,"STILL_EXACT_VALIDATED_WORKING_TREE"):
            P.fresh_checkout(f["repo"],f["config"],wrong,f["out"])
        saved = sorted((f["out"]/"fresh-checkout").glob("*.result.json"))
        self.assertEqual(len(saved),4)
        phases = [P.parsed(P.R.read_path(str(path),P.REPORT_CAP,True)) for path in saved]
        self.assertTrue(all(row["status"] == "PASS" and row["exit_code"] == 0
                            and row["cleanup"]["complete"] and row["stream_complete"]
                            and row["spawn_outcome"] == "PROCESS_RETURNED" for row in phases))
        final = P.R.read_path(phases[-1]["streams"]["stdout"]["path"],P.STREAM_CAP,True)
        self.assertEqual(final.decode("ascii").strip(),f["plan"]["after_tree"])
        self.assertEqual(P.R.file_pin(str(f["repo"]/".git"/"index"),P.BLOB_CAP,True),f["index"])
        self.assertFalse((f["out"]/"actual-commit.json").exists())



    def test33_canonical_encoding_keeps_twenty_outputs_and_one_named_retirement(self):
        with canonical_publication_fixture(self.f) as f:
            paths = P.selected_paths(f["config"])
            self.assertEqual(len(paths),20)
            self.assertIn(P.S.SOURCE_PATH,paths);self.assertNotIn(P.S.LEGACY_PATH,paths)
            delta = P.complete_delta(f["before"],f["after"],paths,f["source_selector"])
            self.assertEqual([r["path"] for r in delta if r["kind"]=="D"],[P.S.LEGACY_PATH])
            restored = dict(f["after"])
            for row in delta:
                if row["path"] in f["before"]:restored[row["path"]]=f["before"][row["path"]]
                else:restored.pop(row["path"])
            self.assertEqual(restored,f["before"])

    def test34_wrong_old_pin_second_deletion_or_old_path_reappearance_refuses(self):
        with canonical_publication_fixture(self.f) as f:
            paths = P.selected_paths(f["config"])
            for fault in ("old-pin","second-deletion","old-reappears"):
                before,after=copy.deepcopy(f["before"]),copy.deepcopy(f["after"])
                if fault=="old-pin":before[P.S.LEGACY_PATH]["sha"]="0"*40
                elif fault=="second-deletion":after.pop("lean/P196.lean")
                else:after[P.S.LEGACY_PATH]=before[P.S.LEGACY_PATH]
                with self.subTest(fault=fault),self.assertRaises((P.C.Refuse,ValueError)):
                    P.complete_delta(before,after,paths,f["source_selector"])

    def test35_canonical_profile_retains_all_thirty_nine_and_forty_eight_phases(self):
        with canonical_publication_fixture(self.f) as f:
            phases=P.phase_domain(f["maintenance"],f["repo"],f["controls"],f["evidence"],f["python"],f["git"])
            self.assertEqual(len(phases),48)
            self.assertEqual([x["stage"] for x in f["maintenance"]["commands"]],P.STAGES)
            self.assertEqual(len(P.STAGES),39)
            bad=copy.deepcopy(f["maintenance"]);bad["declared_obsolete_generated_paths"].append("other")
            with self.assertRaises(P.C.Refuse):
                P.phase_domain(bad,f["repo"],f["controls"],f["evidence"],f["python"],f["git"])

    def test36_first_and_later_source_pairs_bind_complete_original_and_current_bytes(self):
        with canonical_publication_fixture(self.f) as f:
            previous=f["source_original"];previous_path=P.S.LEGACY_PATH
            for number in range(2):
                folder=f["root"]/("source-pair-%s"%number)
                binding,records=source_binding_record(folder,f["source_selector"],f["source_original"],
                                                      previous,f["source_current"],previous_path)
                actual=P.source_catalog_proof(folder,records,binding,f["source_selector"],
                                              P.pin(previous),previous_path)
                self.assertEqual(actual,P.pin(f["source_current"]))
                previous,previous_path=f["source_current"],P.S.SOURCE_PATH

    def test37_complete_canonical_evidence_requires_all_three_source_inverses(self):
        with canonical_publication_fixture(self.f) as f:
            plan=evaluate(f)
            self.assertEqual(plan["checked_phases"],48)
            self.assertEqual(len(plan["outputs"]),20)
            self.assertEqual(plan["complete_map_proofs"]["stage_count"],10)
            self.assertEqual(plan["after_tree"],P.hierarchy(f["after"])["root"])
            self.assertEqual([r["path"] for r in plan["changes"] if r["kind"]=="D"],[P.S.LEGACY_PATH])

    def test38_missing_original_or_false_consecutive_prior_is_refused(self):
        with canonical_publication_fixture(self.f) as f:
            for fault in ("original","prior"):
                folder=f["root"]/("bad-source-"+fault)
                binding,records=source_binding_record(folder,f["source_selector"],f["source_original"],
                                                      f["source_original"],f["source_current"],P.S.LEGACY_PATH)
                if fault=="original":
                    write(folder/"source-catalog/original.json",b"changed")
                    expected=P.pin(f["source_original"])
                else:expected=P.pin(b"wrong previous")
                with self.subTest(fault=fault),self.assertRaises((P.C.Refuse,ValueError)):
                    P.source_catalog_proof(folder,records,binding,f["source_selector"],expected,P.S.LEGACY_PATH)

    def test39_binary_proof_rejects_typed_identity_offset_and_changed_middle(self):
        before,after=b"complete original\n",b"complete after\n"
        for fault in ("bytes","offset","middle","inverse"):
            proof=owned_binary_pair(before,after)
            if fault=="bytes":proof["before"]["bytes"]=float(proof["before"]["bytes"])
            elif fault=="offset":proof["offset"]=False
            elif fault=="middle":proof["old_middle_base64"]=base64.b64encode(b"wrong").decode()
            else:proof["inverse_exact"]=False
            with self.subTest(fault=fault),self.assertRaises((P.C.Refuse,ValueError)):
                P.verify_binary_pair(before,after,proof)

    def test40_complete_binding_json_multipart_has_its_own_exact_role(self):
        with mock.patch.object(P,"BLOB_CAP",4096):
            folder=self.f["root"]/"binding-multipart"
            logical,descriptor,records=multipart_fixture(folder)
            old_name="map-forward-inverse.json";new_name="binding.json"
            for part in descriptor["parts"]:
                old=part["file"];new=old.replace(old_name,new_name,1)
                body=(folder/old).read_bytes();(folder/old).unlink()
                write(folder/new,body);records.pop(old);part["file"]=new
                records[new]={key:part[key] for key in ("file","identity","mode")}
            (folder/(old_name+".parts")).rmdir();(folder/old_name).unlink();records.pop(old_name)
            descriptor["original_name"]=new_name
            records[new_name]={"file":new_name,"identity":write(folder/new_name,P.encoded(descriptor)),"mode":"100644"}
            value,receipt=P.proof_json(folder,records,new_name)
            self.assertEqual(value,P.parsed(logical))
            self.assertEqual(receipt["logical_proof"],P.pin(logical))
            with self.assertRaises(P.C.Refuse):
                P.proof_json(folder,records,"unselected.json")

    def test41_encoding_does_not_grant_authority_or_raise_physical_caps(self):
        with canonical_publication_fixture(self.f) as f:
            self.assertEqual(P.BLOB_CAP,100663296)
            self.assertEqual(P.S.PHYSICAL_LIMIT,P.BLOB_CAP)
            self.assertEqual(P.MAX_PATHS,124129)
            self.assertEqual(f["config"]["original_endpoint_requests"],0)
            self.assertFalse(f["config"]["native_acceptance"])
            self.assertIsNone(f["config"]["current_owner"])
            self.assertIsNone(f["config"]["production_INPUT"])
            control,files,env,event=control_model(f)
            control["publication"]["ordered_parents"]=None
            raw=P.encoded(control)
            with self.assertRaises(P.C.Refuse):
                P.control_scope(raw,P.pin(raw),P.encoded(f["config"]),files,
                                P.C.timestamp("2026-12-31T01:00:00Z"),env,event)

    def test42_detached_tree_writes_one_named_deletion_and_full_blob_readbacks(self):
        with canonical_publication_fixture(self.f) as f:
            plan=evaluate(f);control,_,_,_=control_model(f)
            network=MemoryGit(f["config"],plan,control)
            output=f["root"]/"canonical-publication";output.mkdir()
            result=P.publish(network,f["config"],control,plan,f["evidence"],output)
            deletions=[row for row in network.tree_request["tree"] if row["sha"] is None]
            self.assertEqual(deletions,[{"path":P.S.LEGACY_PATH,"mode":"100644","type":"blob","sha":None}])
            self.assertEqual(result["whole_changed_blob_readbacks"],len(plan["changes"])-1)
            self.assertEqual(result["ref_updates"],0)
            self.assertEqual(result["ordered_parents"],[f["config"]["target"]["commit"]])
            self.assertTrue(all("/actions/" not in call[3] and "/refs" not in call[3] for call in network.calls))

    def test43_current_gzip_and_decoded_identity_are_both_required(self):
        with canonical_publication_fixture(self.f) as f:
            for fault in ("stream","decoded"):
                folder=f["root"]/("decoded-"+fault)
                binding,records=source_binding_record(folder,f["source_selector"],f["source_original"],
                                                      f["source_original"],f["source_current"],P.S.LEGACY_PATH)
                if fault=="stream":
                    write(folder/("bound-generated/"+P.S.SOURCE_PATH),f["source_current"]+b"trailing")
                else:binding["source_catalog_pair"]["decoded"]["logical"]["sha256"]="0"*64
                with self.subTest(fault=fault),self.assertRaises((P.C.Refuse,ValueError)):
                    P.source_catalog_proof(folder,records,binding,f["source_selector"],
                                           P.pin(f["source_original"]),P.S.LEGACY_PATH)

    def test44_canonical_selection_never_admits_an_unselected_frozen_change(self):
        with canonical_publication_fixture(self.f) as f:
            before,after=copy.deepcopy(f["before"]),copy.deepcopy(f["after"])
            before["research/frozen.json"]={"mode":"100644","type":"blob","sha":"1"*40}
            after["research/frozen.json"]={"mode":"100644","type":"blob","sha":"2"*40}
            with self.assertRaises(P.C.Refuse):
                P.complete_delta(before,after,P.selected_paths(f["config"]),f["source_selector"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence",required=True,type=Path)
    args = parser.parse_args()
    args.evidence.mkdir(mode=0o700,parents=True)
    names = unittest.defaultTestLoader.getTestCaseNames(Cases)
    if names != P.CASE_NAMES:
        raise ValueError("Exact current publisher case domain")
    rows = []
    class Result(unittest.TextTestResult):
        def addSuccess(self,test):
            super().addSuccess(test);rows.append({"name":test._testMethodName,"status":"PASS"})
        def addFailure(self,test,error):
            super().addFailure(test,error);rows.append({"name":test._testMethodName,"status":"FAIL"})
        def addError(self,test,error):
            super().addError(test,error);rows.append({"name":test._testMethodName,"status":"ERROR"})
        def addSkip(self,test,reason):
            super().addSkip(test,reason);rows.append({"name":test._testMethodName,"status":"SKIP"})
    result = unittest.TextTestRunner(verbosity=2,resultclass=Result).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(Cases))
    files = {name:P.pin(Path(__file__).resolve().with_name(name).read_bytes()) for name in
             ("publish_public_outputs.py","test_public_outputs.py","recover_public_inspection.py","process_runtime.py","catalog_source_payload.py")}
    producer = {"run_id":os.environ.get("GITHUB_RUN_ID"),"attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
                "head":os.environ.get("GITHUB_SHA"),"job":os.environ.get("GITHUB_JOB")}
    report = {"schema":P.SCHEMA+".owned-cases","status":"PASS" if result.wasSuccessful() else "FAILED",
              "expected":len(P.CASE_NAMES),"run":result.testsRun,"failed":len(result.failures)+len(result.errors),
              "skipped":len(result.skipped),"cases":rows,"source_files":files,"producer":producer,
              "network_requests":0,"qualification":"Owned offline models only; no real publication or authority."}
    P.C.fresh(args.evidence/"cases.json",P.encoded(report))
    return 0 if result.wasSuccessful() else 1

if __name__ == "__main__":
    raise SystemExit(main())
