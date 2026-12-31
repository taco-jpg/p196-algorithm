#!/usr/bin/env python3
"""Finite combined61 M0/C1 cohort; restore228 exact originals and reuse four literal capped verification leaves."""
from pathlib import Path
import ast,base64,hashlib,importlib.util,io,json,os,re,resource,shutil,signal
import subprocess,sys,tarfile,time,traceback,urllib.request
ROOT=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
ALLOWED={"propext","Classical.choice","Quot.sound"}
TOOLCHAIN="leanprover/lean4:v4.19.0"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
SOURCE_COMMIT=os.environ["GITHUB_SHA"]
def sha(b):return hashlib.sha256(b).hexdigest()
def git_blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def relative(s):
    assert isinstance(s,str) and "\\" not in s
    assert not Path(s).is_absolute() and all(x not in ("",".","..") for x in s.split("/")),s
    return Path(s)
def pin(b):return {"bytes":len(b),"sha256":sha(b),"blob":git_blob(b)}
def match(b,p,label):
    for k,v in pin(b).items():
        if k in p:assert p[k]==v,(label,k,p[k],v)
    return b
def exact(p):
    path=ROOT/relative(p["path"])
    assert path.is_file() and not path.is_symlink(),str(path)
    return match(path.read_bytes(),p,p["path"])
def module_path(root,module,suffix):
    assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*",module),module
    return root/Path(*module.split(".")).with_suffix(suffix)
def save(name,value):
    path=OUT/relative(name);path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_name(path.name+".tmp")
    tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
    tmp.replace(path)
def function(raw,name):
    nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name==name]
    assert len(nodes)==1 and not nodes[0].decorator_list
    n=nodes[0]
    return "\n".join(raw.splitlines()[n.lineno-1:n.end_lineno])+"\n"
manifest_raw=(HERE/"gate_manifest.json").read_bytes()
assert sha(manifest_raw)==os.environ["P196_EXPECTED_MANIFEST_SHA256"]
MANIFEST=json.loads(manifest_raw)
assert MANIFEST["schema"]=="P196_C442_COMBINED61_ORIGINAL228_ACTUAL_V1"
assert MANIFEST["scope"]=={"target_modules":61,"theorem_endpoints":178,"full_explicit_inputs":1190,"import_only_originals":228}
for p in MANIFEST["files"]:exact(p)
assert len({p["path"] for p in MANIFEST["files"]})==len(MANIFEST["files"])
PLAN=json.loads(exact(MANIFEST["input_plan"]))
assert PLAN["counts"]["original_accepted_members"]==228 and len(PLAN["accepted_members"])==228
assert PLAN["target_order"]==[r["module"] for r in MANIFEST["targets"]]
assert len(PLAN["targets"])==len(MANIFEST["targets"])==61
for a,b in zip(PLAN["targets"],MANIFEST["targets"]):
    assert all(a[k]==b[k] for k in ("module","source","audit","imports","endpoints"))
    assert a["full_explicit_inputs"]==b["full_explicit_inputs"]
TARGETS=[r["module"] for r in MANIFEST["targets"]]
EXPECTED_SCOPE={k:MANIFEST["scope"][k] for k in ("target_modules","theorem_endpoints","full_explicit_inputs")}
WORK=OUT/"target-work";SOURCES=WORK/"sources";OBJECTS=WORK/"objects";AUDITS=WORK/"audits"
originals=PLAN["accepted_members"]
BASIS=MANIFEST["function_reuse"]["basis"]
corepath="research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/run_gate.py"
g7path="research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c367-gseven7/run_gate.py"
core=exact(BASIS[corepath]).decode();g7=exact(BASIS[g7path]).decode()
for name in ("run","audit_axioms","official_checker","verify"):
    raw=function(g7 if name=="verify" else core,name)
    match(raw.encode(),MANIFEST["function_reuse"]["functions"][name],name+" literal function")
    exec(compile(raw,"<literal-frozen-"+name+">","exec"),globals())
parserpin=BASIS["tools/lean_source.py"]
exact(parserpin)
ps=importlib.util.spec_from_file_location("p196_exact_lean_source",ROOT/parserpin["path"])
parser=importlib.util.module_from_spec(ps);ps.loader.exec_module(parser)
materializer=exact(MANIFEST["materializer"]).decode()
materializer_nodes=ast.parse(materializer).body
assert all(isinstance(n,ast.FunctionDef) or isinstance(n,ast.Expr) and isinstance(n.value,ast.Constant) and isinstance(n.value.value,str) for n in materializer_nodes)
assert {n.name for n in materializer_nodes if isinstance(n,ast.FunctionDef)}=={
  "transport_pointer","transport_identity","transport_base64","transport_inflate",
  "acquire_original_carrier","original_transport_selftest","acquire_historical_original","restore_original228"}
exec(compile(materializer,"<selected-original228-transport-adapter>","exec"),globals())
def active_tree_unchanged():
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==SOURCE_COMMIT
    assert subprocess.check_output(["git","diff","--name-only",MANIFEST["base_commit"],"--","lean","tools"],cwd=ROOT,text=True).strip()==""
    for p in MANIFEST["files"]:exact(p)
def runtime():
    sysroot=Path(os.environ["LEAN_SYSROOT"])
    for rel,key in (("bin/lean","compiler_sha256"),("lib/lean/libleanshared.so","libleanshared_sha256")):
        p=sysroot/rel;assert p.is_file() and sha(p.read_bytes())==MANIFEST["runtime"][key]
    checker=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    if checker.exists():
        assert sha(checker.read_bytes())=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    return sysroot
def proof_environment():
    sysroot=runtime();env=dict(os.environ)
    checkerlib=ROOT/"lean/.lake/lean4checker/.lake/build/lib/lean"
    assert not list(checkerlib.rglob("P196/**/*.olean"))
    env["PATH"]=str(sysroot/"bin")+os.pathsep+env.get("PATH","")
    env["LEAN_PATH"]=str(OBJECTS)+os.pathsep+str(checkerlib)
    env["LEAN_NUM_THREADS"]="1";env.pop("LEAN_SRC_PATH",None)
    return env
def check_dependencies():
    for row in originals:
        for kind,suffix,root in (("source",".lean",SOURCES),("object",".olean",OBJECTS)):
            p=module_path(root,row["module"],suffix)
            assert p.is_file() and not p.is_symlink(),str(p)
            match(p.read_bytes(),row[kind],row["module"]+" original "+kind)
    for row in MANIFEST["targets"]:
        p=module_path(SOURCES,row["module"],".lean")
        assert p.is_file() and not p.is_symlink()
        match(p.read_bytes(),row["source"],row["module"]+" target source")
    allowed={module_path(OBJECTS,r["module"],".olean") for r in originals}|{module_path(OBJECTS,m,".olean") for m in TARGETS}
    assert set(OBJECTS.rglob("*.olean"))<=allowed
    assert not any(p.is_symlink() for p in OBJECTS.rglob("*"))
    return {"selected_modules":[r["module"] for r in originals]}
def decode_blob(payload,p):
    assert isinstance(payload,dict) and payload.get("encoding")=="base64"
    assert payload.get("sha")==p["blob"] and payload.get("size")==p["bytes"]
    clean="".join(payload["content"].split())
    raw=base64.b64decode(clean,validate=True)
    return match(raw,p,"remote blob "+p["blob"])
def acquire_part(p):
    local=ROOT/relative(p["path"])
    if local.is_file() and not local.is_symlink():return exact(p),"literal checkout"
    url="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+p["blob"]
    headers={"Accept":"application/vnd.github+json","User-Agent":"P196-Root94-finite-native",
      "Authorization":"Bearer "+os.environ["GH_TOKEN"]}
    request=urllib.request.Request(url,headers=headers)
    cap=2*p["bytes"]+100000
    with urllib.request.urlopen(request,timeout=300) as response:
        assert response.status==200 and response.geturl().startswith("https://api.github.com/")
        data=response.read(cap+1)
    assert len(data)<=cap
    return decode_blob(json.loads(data),p),"GitHub blob API"
def require_rejection(call):
    try:call()
    except (AssertionError,ValueError,KeyError):return
    raise AssertionError("invalid input was accepted")
def selftest():
    raw=b"exact\x00native\xff";p=pin(raw)
    encoded={"encoding":"base64","sha":p["blob"],"size":p["bytes"],"content":base64.b64encode(raw).decode()}
    assert decode_blob(encoded,p)==raw
    require_rejection(lambda:decode_blob({**encoded,"content":"!"},p))
    require_rejection(lambda:decode_blob({**encoded,"size":p["bytes"]+1},p))
    require_rejection(lambda:match(raw+b"x",p,"corrupt transport"))
    for bad in ("/tmp/x","a/../b","a//b","a\\b","./a"):
        require_rejection(lambda bad=bad:relative(bad))
    for good in ("a","a/b.lean","research/checkpoints/x"):relative(good)
    save("transport-synthetic-tests.json",{"status":"passed","valid_binary_roundtrip":True,
      "malformed_encoding_rejected":True,"wrong_identity_rejected":True,"unsafe_paths_rejected":True,
      "network_calls":0,"proof_processes":0})

def check_dispatch():
    dispatch=json.loads(exact(MANIFEST["dispatch_ledger"]))
    source_plan=json.loads(exact(MANIFEST["source_plan"]))
    context=json.loads(exact(MANIFEST["source_context"]))
    catalog=json.loads(exact(MANIFEST["source_catalog"]))
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    ready=json.loads(exact(MANIFEST["source_restoration_map"]))
    projection=json.loads(exact(dispatch["actual_original264_projection"]))
    pool=json.loads(exact(dispatch["previous_original264_pool"]))
    coverage=json.loads(exact(dispatch["source_peer_union"]))
    assert dispatch["schema"]=="P196_C442_COMBINED61_DISPATCH_V1"
    assert dispatch["selected_order"]==source_plan["target_order"]==catalog["target_order"]==TARGETS
    assert dispatch["scope"]==MANIFEST["scope"] and PLAN["dispatch_ledger"]==MANIFEST["dispatch_ledger"]
    for key in ("source_plan","source_context","source_catalog","restoration_routes","source_restoration_map"):
        assert PLAN[key]==MANIFEST[key]==dispatch[key]
    assert source_plan["source_catalog"]==MANIFEST["source_catalog"]
    assert source_plan["source_context"]==MANIFEST["source_context"]
    assert source_plan["restoration_map"]==MANIFEST["source_restoration_map"]
    assert source_plan["source_handoff"]==dispatch["source_handoff"]==MANIFEST["source_handoff"]
    assert dispatch["actual_original264_projection"]==routes["authority_projection"]==ready["authority_projection"]==context["current_original264_authority"]
    assert dispatch["previous_original264_pool"]==projection["previous_original264_projection"]==routes["previous_original264_projection"]
    assert originals==routes["rows"] and len(originals)==228
    assert PLAN["original_order"]==routes["original_order"]==source_plan["original_order"]==context["selected_original_order"]==[r["module"] for r in originals]
    assert PLAN["original_archives"]==routes["archives"]==ready["archives"] and len(PLAN["original_archives"])==1
    assert source_plan["scope"]=={
      "nodes":289,"originals":228,"pending":61,"project_edges":495,
      "standard_import_edges":95,"theorem_endpoints":178,"full_explicit_inputs":1190,"predicate_checks":88}
    assert {k:context["counts"][k] for k in ("nodes","original_providers","pending_sources","project_edges","standard_import_edges","holes")}=={
      "nodes":289,"original_providers":228,"pending_sources":61,"project_edges":495,"standard_import_edges":95,"holes":0}
    assert context["holes"]=={} and len(context["pending_modules"])==len(set(context["pending_modules"]))==len(TARGETS)==61 and set(context["pending_modules"])==set(TARGETS)
    nodes={n["module"]:n for n in context["nodes"]}
    assert len(nodes)==289 and len(source_plan["selected_targets"])==len(catalog["targets"])==61
    assert [r["module"] for r in catalog["targets"]]==TARGETS
    assert catalog["counts"]["endpoints"]==178 and catalog["counts"]["full_explicit_inputs"]==1190
    assert catalog["counts"]["audit_examples"]==225 and catalog["counts"]["audit_checks"]==88 and catalog["counts"]["audit_elaborations"]==313
    assert set(TARGETS).isdisjoint(pool["selected_original_order"])
    for i,(row,source,entry) in enumerate(zip(MANIFEST["targets"],source_plan["selected_targets"],catalog["targets"])):
        node=nodes[row["module"]]
        assert all(row[k]==source[k] for k in ("module","source","audit","imports"))
        assert row["module"]==entry["module"]==node["module"] and row["imports"]==entry["imports"]==node["imports"]
        assert transport_identity(row["source"])==transport_identity(entry["source"])==transport_identity(node["source"])
        assert transport_identity(row["audit"])==transport_identity(entry["audit"])
        for kind in ("source","audit"):
            if "path" in entry[kind]:assert entry[kind]["path"]==row[kind]["path"]
        if "audit" in node:assert transport_identity(row["audit"])==transport_identity(node["audit"])
        assert node.get("object") is None
        assert row["endpoints"]==[e["qualified_name"] for e in source["endpoints"]]==[e["qualified_name"] for e in entry["endpoints"]]
        assert row["full_explicit_inputs"]==source["full_explicit_inputs"]==sum(e["full_inputs"] for e in source["endpoints"])==entry["full_explicit_inputs"]
        assert row["full_explicit_inputs"]==sum(e["full_explicit_inputs"] for e in entry["endpoints"])
        assert row["audit_examples"]==entry["audit_examples"] and row["audit_check_directives"]==entry["audit_checks"]
        assert exact(row["source"]).decode()==source["complete_source_raw"]==entry["complete_source_raw"]==node["complete_source_raw"]
        assert exact(row["audit"]).decode()==source["complete_audit_raw"]==entry["complete_audit_raw"]
        if "complete_audit_raw" in node:assert node["complete_audit_raw"]==source["complete_audit_raw"]
        assert source["source_catalog_selector"]=="/targets/"+str(i)
        assert [d for d in row["imports"] if d in TARGETS]==source["pending_dependencies"]
        assert all(TARGETS.index(d)<i for d in source["pending_dependencies"])
        assert any(transport_identity(p)==transport_identity(entry["source_peer"]["pin"]) for p in MANIFEST["source_peers"])
        assert all(not e.endswith(".actual_common_older_history") for e in row["endpoints"])
        assert not re.search(r"\bactual_common_older_history\b",parser.strip(node["complete_source_raw"]))
    pending={r["module"]:[d for d in r["imports"] if d in TARGETS] for r in MANIFEST["targets"]}
    assert pending==PLAN["pending_dependencies"]
    assert dispatch["selected_pending"]==[{**r,"pending_dependencies":pending[r["module"]],
      "native_status":"PREPARED_PENDING_ORIGINAL_ENTRY","proof_stage_invocations":0} for r in MANIFEST["targets"]]
    prior=dispatch["prior_original_run"]
    scheduler=json.loads(exact(prior["scheduler"]));index=json.loads(exact(prior["file_index"]))
    postcheck=json.loads(exact(prior["import_postcheck"]))
    batch=json.loads(exact(prior["batch_incomplete"]))
    previous=json.loads(exact(prior["manifest"]))
    previous_source_plan=json.loads(exact(prior["source_plan"]))
    assert prior["source_commit"]=="fa72aea206d5c2c8ac50d34ac667a61a3a3a1d51"
    assert prior["run_id"]=="52947971810" and prior["attempt"]=="1"
    assert prior["evidence_commit"]=="97416a3d8d2573379bcbc7abd194e6d78b102a22"
    for value in (scheduler,index):
        assert value["source_commit"]==prior["source_commit"] and value["run_id"]==prior["run_id"] and value["attempt"]==prior["attempt"]
    assert scheduler["status"]=="FAILED_WITH_PARTIAL_ACCEPTANCE" and scheduler["global_integrity_confirmed"] is True
    assert postcheck["status"]=="passed" and postcheck["selected_original_count"]==228
    assert scheduler["accepted_dependency_rebuilds"]==scheduler["accepted_dependency_replays"]==0
    assert scheduler["requested_targets"]==[r["module"] for r in previous["targets"]]==previous_source_plan["target_order"]
    assert len(scheduler["requested_targets"])==46
    assert len(scheduler["accepted_modules"])==0 and len(scheduler["failed_modules"])==7 and len(scheduler["skipped_modules"])==39
    assert scheduler["accepted_endpoint_count"]==0 and scheduler["accepted_full_explicit_inputs"]==0
    assert scheduler["accepted_modules"]==[r["module"] for r in dispatch["completed_acceptances"]]
    assert scheduler["failed_modules"]==[r["module"] for r in dispatch["consumed_failures"]]
    assert scheduler["skipped_modules"]==[r["module"] for r in dispatch["preceding_zero_invocation_skips"]]
    assert TARGETS[:46]==[m for m in scheduler["requested_targets"] if m not in scheduler["accepted_modules"]]
    assert len(set(scheduler["accepted_modules"]+scheduler["failed_modules"]+scheduler["skipped_modules"]))==46
    assert batch["status"]=="failed" and batch["individual_complete_acceptances_preserved"] is True and batch["partial_objects_eligible"] is False
    for key in ("requested_targets","accepted_modules","failed_modules","skipped_modules"):assert batch[key]==scheduler[key]
    states={s["module"]:s for s in scheduler["target_states"]}
    assert len(states)==46 and set(states)==set(scheduler["requested_targets"])
    old_targets={r["module"]:r for r in previous["targets"]}
    current_targets={r["module"]:r for r in MANIFEST["targets"]}
    assert projection["accepted_members"]==[] and projection["original_acceptances"]=={}
    assert len(projection["provider_nodes"])==len(projection["module_members"])==264
    assert projection["original264_prefix_count"]==264 and projection["provider_nodes"]==pool["provider_nodes"]
    assert projection["selected_original_order"]==projection["original264_provider_order_literal"]==pool["selected_original_order"]
    assert projection["original264_module_members_literal"]==pool["module_members"]
    assert projection["current_restored_original_order"]==PLAN["original_order"]
    assert projection["archive"]["source_commit"]==prior["source_commit"]
    assert projection["archive"]["run_id"]==prior["run_id"] and projection["archive"]["attempt"]==prior["attempt"]
    assert routes["qualification"]==projection["qualification"]
    assert routes["historical_qualification"]==projection["historical_qualification"]
    assert routes["parent_historical_qualification"]==projection["parent_historical_qualification"]
    assert dispatch["completed_acceptances"]==[]
    assert dispatch["previous13_selected"]==ready["current13_selected_for_restoration"]==context["previous13_selected_for_restoration"]
    assert dispatch["previous13_global_only"]==ready["current13_global_only"]==context["previous13_global_only"]
    assert len(dispatch["previous13_selected"])==9 and len(dispatch["previous13_global_only"])==4
    for item in dispatch["consumed_failures"]:
        module=item["module"];state=states[module];old=old_targets[module];current=current_targets[module]
        assert state==item["original_state"] and state["status"]=="FAILED"
        assert item["source"]==old["source"] and current["source"]==item["replacement"] and current["source"]["blob"]!=old["source"]["blob"]
        assert {k:v for k,v in current.items() if k!="source"}=={k:v for k,v in old.items() if k!="source"}
        assert json.loads(exact(item["failure"]))==state and item["original_invocation_consumed"] is True
        receipt=json.loads(exact(item["compile_receipt"]));log=exact(item["compile_log"])
        assert receipt["status"]=="failed" and (receipt["returncode"]!=0 or receipt["timeout"] is True)
        assert len(log)==receipt["log_bytes"] and sha(log)==receipt["log_sha256"]
        assert "target-work/objects/"+module.replace(".","/")+".olean" not in index["files"]
        assert any(p==item["repair_peer"] for p in MANIFEST["source_peers"])
    for item in dispatch["preceding_zero_invocation_skips"]:
        module=item["module"];old=old_targets[module];current=current_targets[module]
        assert item["source"]==old["source"]
        if "preventive_revision" in item:
            assert current["source"]==item["preventive_revision"] and current["source"]["blob"]!=old["source"]["blob"]
            assert {k:v for k,v in current.items() if k!="source"}=={k:v for k,v in old.items() if k!="source"}
            assert item["preventive_peer"] in MANIFEST["source_peers"]
        else:assert current==old
        assert states[module]==item["original_state"] and states[module]["status"]=="SKIPPED_PENDING_DEPENDENCY"
        skip=json.loads(exact(item["skip"]))
        assert skip["module"]==module and skip["proof_stage_invocations"]==item["proof_stage_invocations"]==0
        assert skip["object_presence_used_for_eligibility"] is False and skip["missing_complete_acceptance"]
        assert "target-work/objects/"+module.replace(".","/")+".olean" not in index["files"]
    future=json.loads(exact(dispatch["frozen15_baseline"]))
    assert dispatch["frozen15_baseline"]==source_plan["frozen15_baseline"]==catalog["frozen15_baseline"]
    assert TARGETS[46:]==future["target_order"] and dispatch["frozen_future15"]==MANIFEST["targets"][46:]
    assert len(future["targets"])==15
    for row,entry,supplied in zip(MANIFEST["targets"][46:],catalog["targets"][46:],future["targets"]):
        assert all(row[k]==supplied[k] for k in ("module","audit","imports"))
        assert row["endpoints"]==[e["qualified_name"] for e in supplied["endpoints"]]
        assert row["full_explicit_inputs"]==supplied["full_explicit_inputs"]
        assert entry["complete_audit_raw"]==supplied["complete_audit_raw"]
        if "selected_source_revision" not in entry:
            assert row["source"]==supplied["source"] and entry["complete_source_raw"]==supplied["complete_source_raw"]
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"][46:])==52
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"][46:])==351
    revisions=dispatch["selected_source_revisions"]
    assert revisions==source_plan["source_revisions"]==catalog["selected_revisions"]==context["selected_source_revisions"]
    assert len(revisions)==12 and len({r["module"] for r in revisions})==12
    measured=[r["module"] for r in revisions if r["kind"]=="MEASURED_REPAIR"]
    preventive=[r["module"] for r in revisions if r["kind"]=="UNINVOKED_SOURCE_PROPAGATION"]
    assert len(measured)==7 and set(measured)==set(scheduler["failed_modules"])
    assert len(preventive)==5 and set(preventive).isdisjoint(measured)
    assert len(set(preventive)&set(scheduler["skipped_modules"]))==1
    previous_catalog=json.loads(exact(previous["source_catalog"]))
    baselines={r["module"]:r for r in previous_catalog["targets"]+future["targets"]}
    entries={r["module"]:r for r in catalog["targets"]}
    for revision in revisions:
        module=revision["module"];entry=entries[module];baseline=baselines[module];selected=current_targets[module]
        assert revision["source"]==entry["source"]==selected["source"] and revision["source"]["blob"]!=baseline["source"]["blob"]
        assert revision["audit"]==baseline["audit"]==entry["audit"]==selected["audit"]
        assert revision["peer"]==entry["source_peer"]["pin"] and revision["peer"] in MANIFEST["source_peers"]
        author=json.loads(exact(revision["author"]))
        assert transport_pointer(author,revision["source_selector"])==revision["source"]
        assert [(e["qualified_name"],e["full_explicit_inputs"],e["complete_header"]) for e in entry["endpoints"]]==[(e["qualified_name"],e["full_explicit_inputs"],e["complete_header"]) for e in baseline["endpoints"]]
        assert all(entry["complete_source_raw"].count(e["complete_header"])==1 for e in entry["endpoints"])
    assert PLAN["source_peer_authorities"]==MANIFEST["source_peers"]==dispatch["current_source_peers"]==coverage["source_peers"]
    assert source_plan["complete_source_peer_union"]==dispatch["source_peer_union"]
    assert coverage["source_catalog"]==MANIFEST["source_catalog"]
    qualifications=[{"module":e["module"],"source_peer":e["source_peer"]} for e in catalog["targets"]]
    assert PLAN["source_review_qualifications"]==source_plan["source_authorities"]==dispatch["source_review_qualification"]==qualifications
    def peer_refs(value,module,path):
        result=[]
        if isinstance(value,dict):
            if isinstance(value.get("pin"),dict) and "blob" in value["pin"]:
                result.append({"module":module,"selector":path+"/pin","pin":value["pin"]})
            for key,item in value.items():
                if key!="pin":result.extend(peer_refs(item,module,path+"/"+key))
        elif isinstance(value,list):
            for i,item in enumerate(value):result.extend(peer_refs(item,module,path+"/"+str(i)))
        return result
    references=[]
    for i,entry in enumerate(catalog["targets"]):
        references.extend(peer_refs(entry["source_peer"],entry["module"],"/targets/"+str(i)+"/source_peer"))
    assert references==[{k:v for k,v in r.items() if k!="operative_pin"} for r in coverage["references"]]
    assert len(references)==75 and len(MANIFEST["source_peers"])==54
    for reference,bound in zip(references,coverage["references"]):
        p=bound["operative_pin"]
        assert p in MANIFEST["source_peers"] and transport_identity(p)==transport_identity(reference["pin"])
        if "path" in reference["pin"]:assert p["path"]==reference["pin"]["path"]
    for p in MANIFEST["source_peers"]:exact(p)
    assert dispatch["excluded_following_roots"]==source_plan["excluded_following_roots"]
    save("successor-dispatch-check.json",{"status":"passed","selected_order":TARGETS,
      "source_plan":MANIFEST["source_plan"],"pending_imports":pending,
      "selected_original228_records_preserved":True,"complete_original264_authority_preserved":True,
      "source_peers_are_native_acceptances":False,"prior_original_run":prior["run_id"],
      "measured_source_successors":7,"preventive_source_successors":5,"unchanged_zero_invocation_sources":38,"frozen_future_sources":15,"new_source_modules":61,
      "original_complete_acceptances_restored":228,"original_new_acceptances_observed":0,
      "previous_thirteen_selected":9,"previous_thirteen_global_only":4,
      "historical15_qualifications_preserved":True,"extra10_original_qualifications_preserved":True,
      "inherited_cross_run_audit_only_qualification_preserved":True,
      "original_unknown_restarts":0,"accepted_dependency_rebuilds":0,
      "accepted_dependency_replays":0,"proof_processes":0})

def fresh_acceptance_scan():
    evidence=ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence"
    selected={r["module"]:r["source"] for r in MANIFEST["targets"]}
    inspected=[];matches=[]
    if evidence.is_dir():
        for path in sorted(evidence.rglob("acceptance*.json")):
            assert path.is_file() and not path.is_symlink()
            if "invalidated" in path.name:continue
            value=json.loads(path.read_bytes());records=[]
            if isinstance(value,dict):
                records.append(value)
                if isinstance(value.get("modules"),list):records.extend(value["modules"])
            inspected.append(path.relative_to(ROOT).as_posix())
            for record in records:
                if not isinstance(record,dict) or record.get("status")!="passed":continue
                module=record.get("module");source=record.get("source")
                if module not in selected or not isinstance(source,dict):continue
                p=selected[module]
                if source.get("bytes")==p["bytes"] and source.get("sha256")==p["sha256"]:
                    matches.append({"module":module,"source":source,"acceptance_file":path.relative_to(ROOT).as_posix()})
    save("fresh-acceptance-scan.json",{"status":"passed" if not matches else "REPLAN_RESTORE_ONLY_REQUIRED",
      "selected_order":TARGETS,"inspected_files":inspected,"matching_original_acceptances":matches,
      "scope":"Published exact checkout six/evidence subtree only; unpublished or inaccessible executions are not claimed visible.",
      "proof_processes":0})
    assert not matches,"An exact selected source already has a published original acceptance; restore it instead of reexecuting it"

def preflight():
    active_tree_unchanged();selftest();original_transport_selftest();check_dispatch();fresh_acceptance_scan()
    assert json.loads((HERE/"dependency-carriers.json").read_bytes())==PLAN
    registry=json.loads((HERE/"target-registry.json").read_bytes())
    assert registry["targets"]==MANIFEST["targets"] and registry["scope"]==MANIFEST["scope"]
    assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert os.environ["GITHUB_EVENT_NAME"]=="push"
    assert set(TARGETS).isdisjoint(PLAN["original_order"])
    assert all("COneNongrowing" not in m for m in TARGETS+PLAN["original_order"])
    for row in MANIFEST["targets"]:
        sr=exact(row["source"]);ar=exact(row["audit"])
        for raw in (sr,ar):
            clean=parser.strip(raw.decode())
            assert not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean))
        assert parser.imports(sr.decode())==row["imports"] and parser.imports(ar.decode())==[row["module"]]
        queries=re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",ar.decode(),re.M)
        expected=row["endpoints"]
        assert len(queries)==len(expected) and len({e.rsplit(".",1)[-1] for e in expected})==len(expected)
        assert all(q in {e,e.rsplit(".",1)[-1]} for q,e in zip(queries,expected))
        assert len(re.findall(r"^#check\b",ar.decode(),re.M))==row["audit_check_directives"]
        assert len(re.findall(r"^example\b",ar.decode(),re.M))==row["audit_examples"]
        assert row["audit_queries"]==row["audit_examples"]+row["audit_check_directives"]
        assert row["theorem_examples"]==len(expected)
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==178
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==1190
    assert sum(r["audit_queries"] for r in MANIFEST["targets"])==313
    assert sum(r["audit_examples"] for r in MANIFEST["targets"])==225
    assert sum(r["audit_check_directives"] for r in MANIFEST["targets"])==88
    save("preflight.json",{"status":"passed","source_commit":SOURCE_COMMIT,
      "target_order":TARGETS,"accepted_originals":228,"new_targets":61,
      "declared_full_theorem_checks":178,"declared_predicate_checks":88,
      "example_declarations":225,"expanded_theorem_examples":0,"check_directives":88,"actual_imported_audits":"NOT_RUN_IN_PREFLIGHT",
      "unknown_original_restarts":0,"old_controller_entrypoints_invoked":False,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED"})

def restore():
    preflight();restore_original228()
    context=json.loads(exact(MANIFEST["source_context"]))
    nodes={n["module"]:n for n in context["nodes"]}
    imports={}
    for row in originals:
        imports[row["module"]]=parser.imports(module_path(SOURCES,row["module"],".lean").read_text())
        assert imports[row["module"]]==row["imports"]==nodes[row["module"]]["imports"]
    for row in MANIFEST["targets"]:
        data=exact(row["source"]);dest=module_path(SOURCES,row["module"],".lean")
        assert not dest.exists() and not dest.is_symlink()
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
        imports[row["module"]]=parser.imports(data.decode())
        assert imports[row["module"]]==row["imports"]==nodes[row["module"]]["imports"]
    reached=set();active=set();external=set()
    def visit(module):
        if module in reached:return
        assert module in imports and module not in active,module
        active.add(module)
        for dep in imports[module]:
            if dep in imports:visit(dep)
            else:assert dep.split(".")[0] in {"Init","Lean","Std"};external.add(dep)
        active.remove(module);reached.add(module)
    for module in TARGETS:visit(module)
    minimal=PLAN["minimal_target_closure"]
    assert reached==set(minimal["topological_order"]) and len(reached)==minimal["nodes"]==289
    assert len(reached-set(TARGETS))==minimal["originals"]==228
    project_edges=[[m,d] for m in minimal["topological_order"] for d in imports[m] if d in imports]
    standard_edges=[[m,d] for m in minimal["topological_order"] for d in imports[m] if d not in imports]
    assert sorted(project_edges)==sorted(minimal["edges"])
    assert len(project_edges)==len({tuple(e) for e in project_edges})==minimal["project_edges"]==495
    assert sorted(standard_edges)==sorted(minimal["standard_edges"])==sorted(context["standard_import_edges"])
    assert len(standard_edges)==minimal["standard_import_edges"]==95
    for module in PLAN["original_order"]:visit(module)
    assert reached==set(imports)==set(nodes) and len(reached)==289,"Exact selected original228 plus target61 graph"
    assert sorted([[m,d] for m in imports for d in imports[m] if d in imports])==sorted(context["project_edges"])
    assert len(context["project_edges"])==495 and len(PLAN["original_order"])==228
    assert sorted(external)==minimal["external_modules"]==["Lean","Std"]
    for row in originals:
        assert not any(d in TARGETS for d in imports[row["module"]]),"Original depends on pending source"
    save("selected-dependency-intake.json",{"status":"passed","selected_modules":[r["module"] for r in originals],
      "module_members":originals,"imports":imports,"toolchain_imports":sorted(external),
      "source_object_members":456,"retained_trace_members":0,
      "historical_trace_null":174,"historical_trace_absent":54,
      "source_node_trace_null":65,"source_node_trace_absent":163,
      "source_context":MANIFEST["source_context"],"source_plan":MANIFEST["source_plan"],
      "restoration_routes":MANIFEST["restoration_routes"],"transport_metadata_bindings":MANIFEST["transport_metadata_bindings"],
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    check_dependencies()

def collect():
    if WORK.exists() and (OUT/"selected-dependency-intake.json").exists():
        try:
            active_tree_unchanged();check_dependencies()
            if os.environ.get("LEAN_SYSROOT"):runtime()
            save("import-postcheck.json",{"status":"passed","selected_original_count":228,
              "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
        except BaseException as exc:
            save("import-postcheck.json",{"status":"failed","error":repr(exc)})
            for p in OUT.glob("acceptance*.json"):p.rename(p.with_name(p.stem+"-invalidated.json"))
            raise
    control=OUT/"actual-controls";control.mkdir(exist_ok=True)
    for src,name in ((Path(__file__),"run_gate.py"),(HERE/"gate_manifest.json","gate_manifest.json")):
        shutil.copyfile(src,control/name)
    for name in ("run","audit_axioms","official_checker","verify"):
        data=function(g7 if name=="verify" else core,name).encode()
        (control/(name+".py.txt")).write_bytes(data)
    (control/"input-plan.json").write_bytes(exact(MANIFEST["input_plan"]))
    for key in ("source_plan","source_context","source_catalog","source_restoration_map","restoration_routes","materializer","transport_metadata_bindings","sparse_checkout_inventory"):
        (control/(key+".txt")).write_bytes(exact(MANIFEST[key]))
    for row in MANIFEST["targets"]:
        (control/(row["name"]+".lean")).write_bytes(exact(row["source"]))
        (control/(row["name"]+"Audit.lean")).write_bytes(exact(row["audit"]))
    index={}
    for p in sorted(OUT.rglob("*")):
        assert not p.is_symlink()
        if p.is_file() and p.name!="FILE_INDEX.json":
            index[p.relative_to(OUT).as_posix()]=pin(p.read_bytes())
    save("FILE_INDEX.json",{"status":"ACTUAL_OUTPUT_IDENTITIES","files":index,
      "source_commit":SOURCE_COMMIT,"run_id":os.environ["GITHUB_RUN_ID"],
      "attempt":os.environ["GITHUB_RUN_ATTEMPT"],"p196":"UNRESOLVED"})
if __name__=="__main__":
    assert __debug__
    assert len(sys.argv)==2 and sys.argv[1] in {"preflight","restore","official_checker","verify","collect"}
    try:
        if sys.argv[1]=="official_checker":
            official_checker();runtime()
        else:globals()[sys.argv[1]]()
    except BaseException as exc:
        save("failure-"+sys.argv[1]+".json",{"status":"failed","stage":sys.argv[1],
          "type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc()})
        raise
