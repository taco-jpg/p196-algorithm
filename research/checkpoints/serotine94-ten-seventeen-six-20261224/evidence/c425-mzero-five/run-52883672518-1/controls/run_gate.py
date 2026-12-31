#!/usr/bin/env python3
"""Finite five-target M0 and residual cohort; restore111 exact originals and reuse four literal capped verification leaves."""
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
assert MANIFEST["schema"]=="P196_C425_MZERO_FIVE_ORIGINAL111_ACTUAL_V1"
assert MANIFEST["scope"]=={"target_modules":5,"theorem_endpoints":10,"full_explicit_inputs":70,"import_only_originals":111}
for p in MANIFEST["files"]:exact(p)
assert len({p["path"] for p in MANIFEST["files"]})==len(MANIFEST["files"])
PLAN=json.loads(exact(MANIFEST["input_plan"]))
assert PLAN["counts"]["original_accepted_members"]==111 and len(PLAN["accepted_members"])==111
assert PLAN["target_order"]==[r["module"] for r in MANIFEST["targets"]]
assert len(PLAN["targets"])==len(MANIFEST["targets"])==5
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
  "acquire_original_carrier","original_transport_selftest","restore_original111"}
exec(compile(materializer,"<selected-original111-transport-adapter>","exec"),globals())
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
    routes=json.loads(exact(MANIFEST["restoration_routes"]))
    projection=json.loads(exact(dispatch["actual_original167_projection"]))
    parent=json.loads(exact(dispatch["parent_original165_projection"]))
    assert dispatch["schema"]=="P196_C425_MZERO_FIVE_DISPATCH_V1"
    assert dispatch["selected_order"]==source_plan["target_order"]==TARGETS
    assert dispatch["scope"]==MANIFEST["scope"] and PLAN["dispatch_ledger"]==MANIFEST["dispatch_ledger"]
    assert PLAN["source_plan"]==MANIFEST["source_plan"]==dispatch["source_plan"]
    assert PLAN["source_context"]==MANIFEST["source_context"]==dispatch["source_context"]
    assert PLAN["restoration_routes"]==MANIFEST["restoration_routes"]==dispatch["restoration_routes"]
    assert dispatch["actual_original167_projection"]==routes["authority_projection"]
    assert originals==routes["rows"] and len(originals)==111
    assert PLAN["original_order"]==routes["original_order"]==source_plan["original_order"]==[r["module"] for r in originals]
    assert PLAN["original_archives"]==routes["archives"] and len(PLAN["original_archives"])==1
    assert context["counts"]==source_plan["scope"]=={
      "nodes":116,"originals":111,"pending":5,"project_edges":188,
      "standard_import_edges":12,"theorem_endpoints":10,"full_explicit_inputs":70,"predicate_checks":1}
    nodes={n["module"]:n for n in context["nodes"]}
    assert len(nodes)==116 and len(source_plan["selected_targets"])==5
    consumed={r["source"]["blob"] for r in dispatch["consumed_failures"]}
    for row,source in zip(MANIFEST["targets"],source_plan["selected_targets"]):
        node=nodes[row["module"]]
        assert all(row[k]==source[k]==node[k] for k in ("module","source","audit","imports"))
        assert node.get("object") is None
        assert row["endpoints"]==[e["qualified_name"] for e in source["endpoints"]]
        assert row["full_explicit_inputs"]==source["full_explicit_inputs"]==sum(e["full_inputs"] for e in source["endpoints"])
        assert exact(row["source"]).decode()==node["complete_source_raw"]
        assert exact(row["audit"]).decode()==source["complete_audit_raw"]==node["complete_audit_raw"]
        assert [d for d in row["imports"] if d in TARGETS]==source["pending_dependencies"]
        assert row["source"]["blob"] not in consumed
        assert all(not e.endswith(".actual_common_older_history") for e in row["endpoints"])
        assert not re.search(r"\bactual_common_older_history\b",parser.strip(node["complete_source_raw"]))
    pending={r["module"]:[d for d in r["imports"] if d in TARGETS] for r in MANIFEST["targets"]}
    assert pending==PLAN["pending_dependencies"]
    selected={r["module"]:r for r in MANIFEST["targets"]}
    prior=dispatch["prior_original_run"]
    scheduler=json.loads(exact(prior["scheduler"]));index=json.loads(exact(prior["file_index"]))
    postcheck=json.loads(exact(prior["import_postcheck"]))
    previous=json.loads(exact(prior["manifest"]))
    previous_source_plan=json.loads(exact(prior["source_plan"]))
    assert prior["source_commit"]=="4950874ef3c06134ddf38e359b0326cc696146f3"
    assert prior["run_id"]=="52878264422" and prior["attempt"]=="1"
    assert prior["evidence_commit"]=="0fc6dfb06d3513a293ffd79edf82754313c5219b"
    for value in (scheduler,index):
        assert value["source_commit"]==prior["source_commit"] and value["run_id"]==prior["run_id"] and value["attempt"]==prior["attempt"]
    assert scheduler["status"]=="FAILED_WITH_PARTIAL_ACCEPTANCE" and scheduler["global_integrity_confirmed"] is True
    assert postcheck["status"]=="passed" and postcheck["selected_original_count"]==165
    assert scheduler["accepted_modules"]==[r["module"] for r in dispatch["completed_acceptances"]]
    assert len(scheduler["accepted_modules"])==2
    assert scheduler["accepted_endpoint_count"]==6 and scheduler["accepted_full_explicit_inputs"]==30
    assert len(scheduler["failed_modules"])==1 and len(scheduler["skipped_modules"])==2
    assert scheduler["unrun_modules"]==[]
    assert scheduler["attempt_order"]==[m for m in scheduler["requested_targets"] if m in scheduler["accepted_modules"]+scheduler["failed_modules"]]
    assert scheduler["requested_targets"]==[r["module"] for r in previous["targets"]]==previous_source_plan["target_order"]
    states={s["module"]:s for s in scheduler["target_states"]}
    old_targets={r["module"]:r for r in previous["targets"]}
    old_sources={r["module"]:r for r in previous_source_plan["selected_targets"]}
    restored={r["module"]:r for r in originals}
    assert set(PLAN["original_order"]).issubset(parent["selected_original_order"])
    assert projection["selected_original_order"]==parent["selected_original_order"]+[r["module"] for r in projection["accepted_members"]]
    assert [r["module"] for r in projection["accepted_members"]]==scheduler["accepted_modules"]
    historical=json.loads(exact(routes["original_source_context"]))
    assert projection["historical_original165_nodes"]==historical["nodes"][:165]
    assert context["nodes"][:111]==[projection["historical_original165_nodes"][r["original_owner_index"]] for r in originals]
    assert projection["previous_original165_projection"]==dispatch["parent_original165_projection"]
    assert projection["original165_source_context"]==routes["original_source_context"]
    assert projection["qualification"]==context["current_original167_qualification"]
    assert projection["parent_historical_qualification"]==context["current_original167_parent_historical_qualification"]
    assert context["current_original165_qualification"]==parent["qualification"]
    assert context["current_EightSeven_cross_run_qualification"]==parent["historical_qualification"]
    admitted={r["module"]:r for r in projection["accepted_members"]}
    for item in dispatch["completed_acceptances"]:
        module=item["module"];state=states[module];old=old_targets[module];row=admitted[module]
        assert module not in restored and item["selected_for_current_restoration"] is False
        assert module not in TARGETS and state["status"]=="ACCEPTED" and state["all_three_strict_stages_passed"] is True
        assert transport_identity(item["source"])==transport_identity(old["source"])==transport_identity(row["source"])
        assert item["audit"]==old["audit"] and row["imports"]==old["imports"]
        assert item["endpoints"]==old["endpoints"]
        assert item["full_explicit_inputs"]==old["full_explicit_inputs"]==sum(e["full_inputs"] for e in old_sources[module]["endpoints"])
        receipt_raw=exact(item["acceptance"]);receipt=json.loads(receipt_raw)
        match(receipt_raw,state["acceptance_identity"],"original complete acceptance")
        assert receipt==projection["original_acceptances"][module]["complete_record"]
        assert receipt["status"]=="passed" and receipt["module"]==module
        assert receipt["source_commit"]==prior["source_commit"] and receipt["run_id"]==prior["run_id"] and receipt["attempt"]==prior["attempt"]
        assert receipt["same_object_preserved"] is True and receipt["endpoints"]==item["endpoints"]
        assert transport_identity(receipt["source"])==transport_identity(item["source"])
        assert receipt["object"]=={k:item["object"][k] for k in ("bytes","sha256")}
        assert transport_identity(item["object"])==transport_identity(row["object"])
        object_member="target-work/objects/"+module.replace(".","/")+".olean"
        assert transport_identity(index["files"][object_member])==transport_identity(item["object"])
    assert [r["module"] for r in dispatch["consumed_failures"]]==scheduler["failed_modules"]
    for item in dispatch["consumed_failures"]:
        module=item["module"];state=states[module];old=old_targets[module];row=selected[module]
        assert state["status"]=="FAILED" and state["complete_acceptance_available_for_import"] is False
        assert item["source"]==old["source"] and row["source"]==item["selected_source"]
        assert row["source"]["blob"]!=old["source"]["blob"]
        assert item["audit"]==row["audit"]==old["audit"] and row["imports"]==old["imports"]
        receipt_raw=exact(item["original_compile_receipt"]);receipt=json.loads(receipt_raw)
        log=exact(item["original_compile_log"]);failure=json.loads(exact(item["original_failure"]))
        assert failure==state
        assert receipt["status"]=="failed" and receipt["returncode"]!=0
        assert receipt["wall_seconds_limit"]==1200 and receipt["address_space_bytes"]==8589934592
        assert receipt["stack_bytes"]==67108864 and receipt["log_bytes"]==len(log) and receipt["log_sha256"]==sha(log)
        name=row["name"];stage_name="compile-"+name
        match(receipt_raw,state["stage_artifacts"][stage_name+".json"],"consumed compile receipt")
        match(log,state["stage_artifacts"][stage_name+".log"],"consumed compile log")
        assert "target-work/objects/"+module.replace(".","/")+".olean" not in index["files"]
        source_member="target-work/sources/"+module.replace(".","/")+".lean"
        assert transport_identity(index["files"][source_member])==transport_identity(item["source"])
        current_source=next(r for r in source_plan["selected_targets"] if r["module"]==module)
        assert [{k:e[k] for k in ("qualified_name","name","full_inputs","header")} for e in current_source["endpoints"]]==[{k:e[k] for k in ("qualified_name","name","full_inputs","header")} for e in old_sources[module]["endpoints"]]
        assert item["change"]=="MEASURED_COMPILE_REPAIR_DISTINCT_SOURCE_IDENTITY; ORIGINAL_FAILURE_CONSUMED"
    assert [r["module"] for r in dispatch["retained_unentered"]]==scheduler["skipped_modules"]
    for item in dispatch["retained_unentered"]:
        module=item["module"];state=states[module];row=selected[module];old=old_targets[module]
        assert state["status"]=="SKIPPED_PENDING_DEPENDENCY" and state["proof_stage_invocations"]==0
        assert state["object_presence_used_for_eligibility"] is False
        assert json.loads(exact(item["original_skip"]))==state
        assert item["audit"]==row["audit"]==old["audit"] and row["imports"]==old["imports"]==item["imports"]
        assert "target-work/objects/"+module.replace(".","/")+".olean" not in index["files"]
        assert item["source"]==old["source"]
        if item["source"]==row["source"]:
            assert item["change"]=="EXACT_ZERO_INVOCATION_DEPENDENCY_SKIP_CARRIED"
        else:
            assert module=="P196.Direct196Nongrowth.COneNineFiveFourteenElevenTwoEighteenHistory"
            assert item["source"]["blob"]=="d84024d2cd4d836d2f125837490223a35202dbaf"
            assert row["source"]["blob"]=="236106a9cb91d53534279cdbf77b510d48c7ffac"
            assert row["source"]==item["selected_source"]
            assert item["change"]=="PREVENTIVE_PRIVATE_ALPHA_SUCCESSOR; ORIGINAL_ZERO_INVOCATION_SKIP_RETAINED"
            assert item["preventive_repair_authority"] in source_plan["preventive_unentered_repair_authorities"]
            assert item["current_peer"] in MANIFEST["source_peers"]
            exact(item["preventive_repair_authority"]);exact(item["current_peer"])
            current_source=next(r for r in source_plan["selected_targets"] if r["module"]==module)
            assert [{k:e[k] for k in ("qualified_name","name","full_inputs","header")} for e in current_source["endpoints"]]==[{k:e[k] for k in ("qualified_name","name","full_inputs","header")} for e in old_sources[module]["endpoints"]]
    remaining={r["module"] for r in dispatch["consumed_failures"]+dispatch["retained_unentered"]}
    fresh=dispatch["new_native_sources"]
    assert len(fresh)==2
    assert TARGETS==[r["module"] for r in fresh]+[m for m in scheduler["requested_targets"] if m in remaining]
    assert set(r["module"] for r in fresh).isdisjoint(previous_source_plan["target_order"])
    assert set(r["module"] for r in fresh).isdisjoint(projection["selected_original_order"])
    for item in fresh:
        row=selected[item["module"]]
        assert all(item[k]==row[k] for k in ("module","source","audit","imports","endpoints","full_explicit_inputs"))
        assert item["native_status"]=="UNENTERED_NEW_SOURCE_CURRENT_PEER_CLOSED" and item["proof_stage_invocations"]==0
        assert item["complete_source_api"] in source_plan["source_union"]
        assert item["current_peer"] in MANIFEST["source_peers"]
        exact(item["complete_source_api"]);exact(item["current_peer"])
    assert routes["route_counts"]=={"existing_archive_member":111}
    assert all(r["route"]["archive_id"]=="c424-residual-five-original-run52878264422-1" for r in originals)
    assert PLAN["source_peer_authorities"]==MANIFEST["source_peers"]==dispatch["current_source_peers"]
    for p in MANIFEST["source_peers"]:exact(p)
    save("successor-dispatch-check.json",{"status":"passed","selected_order":TARGETS,
      "source_plan":MANIFEST["source_plan"],"pending_imports":pending,
      "consumed_sources_reentered":False,"retired_unconditional_producer_selected":False,
      "selected_historical111_records_preserved":True,"complete_original167_authority_preserved":True,
      "source_peers_are_native_acceptances":False,"prior_original_run":prior["run_id"],
      "measured_repairs":1,"unentered_carried":2,"original_zero_invocation_statuses_preserved":2,
      "new_source_modules":2,"preventive_unentered_alpha_successors":1,"original_complete_acceptances_restored":0,
      "original_complete_acceptances_observed":2,"inherited_cross_run_audit_only_qualification_preserved":True,
      "special_original_carriers_selected":False,"original_unknown_restarts":0,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"proof_processes":0})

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
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==10
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==70
    assert sum(r["audit_queries"] for r in MANIFEST["targets"])==13
    assert sum(r["audit_examples"] for r in MANIFEST["targets"])==12
    assert sum(r["audit_check_directives"] for r in MANIFEST["targets"])==1
    save("preflight.json",{"status":"passed","source_commit":SOURCE_COMMIT,
      "target_order":TARGETS,"accepted_originals":111,"new_targets":5,
      "declared_full_theorem_checks":10,"declared_predicate_checks":1,
      "example_declarations":12,"expanded_theorem_examples":2,"check_directives":1,"actual_imported_audits":"NOT_RUN_IN_PREFLIGHT",
      "unknown_original_restarts":0,"old_controller_entrypoints_invoked":False,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED"})

def restore():
    preflight();restore_original111()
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
            if dep.startswith("P196."):visit(dep)
            else:assert dep.split(".")[0] in {"Init","Lean","Std"};external.add(dep)
        active.remove(module);reached.add(module)
    for module in TARGETS:visit(module)
    minimal=PLAN["minimal_target_closure"]
    assert reached==set(minimal["topological_order"]) and len(reached)==minimal["nodes"]==116
    assert len(reached-set(TARGETS))==minimal["originals"]==111
    assert [[m,d] for m in minimal["topological_order"] for d in imports[m] if d.startswith("P196.")]==minimal["edges"]
    assert len(minimal["edges"])==minimal["project_edges"]==188
    for module in PLAN["original_order"]:visit(module)
    assert reached==set(imports)==set(nodes) and len(reached)==116,"Exact minimal original111 plus target5 graph"
    assert sum(sum(d.startswith("P196.") for d in deps) for deps in imports.values())==188
    assert sum(sum(not d.startswith("P196.") for d in deps) for deps in imports.values())==12
    assert len(external)==2
    for row in originals:
        assert not any(d in TARGETS for d in imports[row["module"]]),"Original depends on pending source"
    save("selected-dependency-intake.json",{"status":"passed","selected_modules":[r["module"] for r in originals],
      "module_members":originals,"imports":imports,"toolchain_imports":sorted(external),
      "source_object_members":222,"retained_trace_members":0,
      "historical_trace_null":107,"historical_trace_absent":4,
      "source_node_trace_null":4,"source_node_trace_absent":107,
      "source_context":MANIFEST["source_context"],"source_plan":MANIFEST["source_plan"],
      "restoration_routes":MANIFEST["restoration_routes"],"transport_metadata_bindings":MANIFEST["transport_metadata_bindings"],
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    check_dependencies()

def collect():
    if WORK.exists() and (OUT/"selected-dependency-intake.json").exists():
        try:
            active_tree_unchanged();check_dependencies()
            if os.environ.get("LEAN_SYSROOT"):runtime()
            save("import-postcheck.json",{"status":"passed","selected_original_count":111,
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
    for key in ("source_plan","source_context","restoration_routes","materializer","transport_metadata_bindings"):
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
