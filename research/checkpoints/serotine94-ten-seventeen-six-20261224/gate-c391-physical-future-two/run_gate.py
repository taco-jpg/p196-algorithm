#!/usr/bin/env python3
"""Finite two-target physical successor; restore94 originals and reuse four literal capped verification leaves."""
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
assert MANIFEST["schema"]=="P196_C391_PHYSICAL2_ORIGINAL94_ACTUAL_V1"
assert MANIFEST["scope"]=={"target_modules":2,"theorem_endpoints":3,"full_explicit_inputs":57,"import_only_originals":94}
for p in MANIFEST["files"]:exact(p)
assert len({p["path"] for p in MANIFEST["files"]})==len(MANIFEST["files"])
PLAN=json.loads(exact(MANIFEST["input_plan"]))
assert PLAN["counts"]["original_accepted_members"]==94 and len(PLAN["accepted_members"])==94
assert PLAN["target_order"]==[r["module"] for r in MANIFEST["targets"]]
assert len(PLAN["targets"])==len(MANIFEST["targets"])==2
for a,b in zip(PLAN["targets"],MANIFEST["targets"]):
    assert all(a[k]==b[k] for k in ("module","source","audit","imports","endpoints"))
    assert a["full_inputs"]==b["full_explicit_inputs"]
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
    assert PLAN["dispatch_ledger"]==MANIFEST["dispatch_ledger"]
    assert dispatch["schema"]=="P196_C391_ONE_PHYSICAL_REPAIR_ONE_UNENTERED_DISPATCH_V1"
    assert dispatch["selected_order"]==TARGETS and dispatch["scope"]==MANIFEST["scope"]
    assert dispatch["original_run"]==52716591425 and dispatch["original_attempt"]==1
    assert dispatch["original_source_commit"]=="23daa54297726e3c1361754f55851ee2df36bf37"
    assert dispatch["original_evidence_commit"]=="bbee6e71a398b814e2465ba3c61ae9980f40d047"
    old_plan=json.loads(exact(PLAN["previous_plan"]))
    for key in ("compiler_checker","limits"):
        assert PLAN[key]==old_plan[key],key+" literal preservation"
    provider=json.loads(exact(MANIFEST["original94_provider"]))
    assert PLAN["original94_provider"]==MANIFEST["original94_provider"]==dispatch["original94_provider"]
    assert provider["original93"]["complete_prior_member_records"]==old_plan["accepted_members"]
    projection=json.loads(exact(MANIFEST["accepted_two_restore_only_projection"]))
    assert PLAN["accepted_scalar_projection"]==MANIFEST["accepted_two_restore_only_projection"]
    scalar=projection["module_members"][0]
    assert scalar["module"]=="P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureFifthScalar"
    assert scalar["source"]["blob"]=="7a873a2fb8400e7c596766c0cabbfbeba8627e6e"
    assert scalar["object"]["blob"]=="692eb8157a84455cc199cdfb49d3501e50643fa3"
    assert scalar["trace"] is None
    assert provider["new_accepted_scalar"]["complete_original_member_record"]==scalar
    archive=projection["archives"][0]
    assert archive["id"]=="c389-repair4-original-run52716591425-1"
    assert PLAN["original_archives"]==provider["archives"]==[archive]
    routed=json.loads(json.dumps(old_plan["accepted_members"]))
    assert len(routed)==93
    for row in routed:
        for kind in ("source","object","trace"):
            if row[kind] is not None:row[kind]["archive_id"]=archive["id"]
    assert originals==provider["module_members"]==routed+[scalar]
    assert PLAN["accepted_order"]==provider["selected_original_order"]==[r["module"] for r in originals]
    old_rows={r["module"]:r for r in old_plan["targets"]}
    rows={r["module"]:r for r in MANIFEST["targets"]}
    receipts=dispatch["original_receipts"]
    scheduler=json.loads(exact(receipts["dependency-scheduler.json"]))
    index=json.loads(exact(receipts["FILE_INDEX.json"]))
    for record in (scheduler,index):
        assert record["source_commit"]==dispatch["original_source_commit"]
        assert record["run_id"]==str(dispatch["original_run"]) and record["attempt"]=="1"
    intake=json.loads(exact(receipts["selected-dependency-intake.json"]))
    assert intake["module_members"]==old_plan["accepted_members"]
    assert intake["selected_modules"]==old_plan["accepted_order"]
    count=0
    for row in originals:
        for kind in ("source","object","trace"):
            p=row[kind]
            if p is None:continue
            actual=index["files"][p["member"]]
            assert {"bytes","sha256"}<=set(p)
            for key in ("bytes","sha256","blob"):
                if key in p:assert p[key]==actual[key],(row["module"],kind,key)
            count+=1
    assert count==189
    assert scheduler["global_integrity_confirmed"] is True
    assert scheduler["accepted_endpoint_count"]==2 and scheduler["accepted_full_explicit_inputs"]==54
    assert len(dispatch["repairs"])==len(dispatch["previously_unentered"])==1
    repaired=[r["module"] for r in dispatch["repairs"]]
    skipped=[r["module"] for r in dispatch["previously_unentered"]]
    assert scheduler["failed_modules"]==repaired==TARGETS[:1]
    assert scheduler["skipped_modules"]==skipped==TARGETS[1:]
    assert all(r["source"]["blob"] not in dispatch["consumed_source_blobs"] for r in MANIFEST["targets"])
    repair=dispatch["repairs"][0];row=rows[repair["module"]];old_row=old_rows[row["module"]]
    assert repair["old_source"]==old_row["source"] and repair["new_source"]==row["source"]
    assert row["audit"]==old_row["audit"]==repair["audit"]
    before=exact(repair["old_source"]);after=exact(row["source"])
    member="target-work/sources/"+row["module"].replace(".","/")+".lean"
    match(before,index["files"][member],row["module"]+" actual failed source")
    author=json.loads(exact(repair["inverse"]))
    assert author["old_raw"].encode()==before and author["new_raw"].encode()==after
    projected=[{"before":e["before"],"after":e["after"]} for e in author["edits"]]
    assert repair["edits"]==projected and len(projected)==21
    restored=after.decode()
    for item in reversed(projected):
        assert item["after"] and restored.count(item["after"])==1
        restored=restored.replace(item["after"],item["before"],1)
    assert restored.encode()==before,"Whole measured physical proof repair inverse"
    stage=json.loads(exact(receipts["compile-"+row["name"]+".json"]))
    log=exact(receipts["compile-"+row["name"]+".log"])
    assert stage["status"]=="failed" and stage["returncode"]==124 and stage["timeout"] is True
    assert "launch_error" not in stage and stage["wall_seconds_limit"]==1200
    assert stage["log_bytes"]==len(log)==0 and stage["log_sha256"]==sha(log)
    assert stage["command"][-1].endswith("/"+row["module"].replace(".","/")+".lean")
    assert "target-work/objects/"+row["module"].replace(".","/")+".olean" not in index["files"]
    prior=dispatch["previously_unentered"][0];row=rows[prior["module"]];old_row=old_rows[row["module"]]
    assert all(row[k]==old_row[k] for k in ("source","audit","imports"))
    assert prior["source"]==row["source"]
    receipt=json.loads(exact(receipts["skip-"+row["name"]+".json"]))
    assert receipt["module"]==row["module"] and receipt["status"]=="SKIPPED_PENDING_DEPENDENCY"
    assert receipt["proof_stage_invocations"]==0 and receipt["object_presence_used_for_eligibility"] is False
    assert "target-work/objects/"+row["module"].replace(".","/")+".olean" not in index["files"]
    accepted=[r["module"] for r in projection["module_members"]]
    assert scheduler["accepted_modules"]==accepted and len(accepted)==2
    assert set(accepted).isdisjoint(TARGETS)
    assert dispatch["reused_accepted"][0]["module"]==scalar["module"]
    assert dispatch["excluded_accepted"][0]["module"]==accepted[1]
    assert accepted[1] not in PLAN["accepted_order"]
    for prior in projection["module_members"]:
        receipt=json.loads(exact(prior["acceptance"]))
        assert receipt["status"]=="passed" and receipt["module"]==prior["module"]
        assert receipt["source"]==old_rows[prior["module"]]["source"]
        assert receipt["source_commit"]==dispatch["original_source_commit"] and receipt["same_object_preserved"] is True
        assert receipt["run_id"]==str(dispatch["original_run"]) and receipt["attempt"]=="1"
        assert receipt["object"]=={k:prior["object"][k] for k in ("bytes","sha256")}
        assert receipt["observed_axioms"]==prior["observed_axioms"]
        if prior["module"]==scalar["module"]:
            assert receipt["actual_stage_receipts"]==prior["actual_stage_receipts"]
            for name,expected in receipt["actual_stage_receipts"].items():
                data=exact(receipts[name]);match(data,expected,name+" original scalar evidence")
                if name.endswith(".json"):
                    stage=json.loads(data)
                    assert stage["status"]=="passed" and stage["returncode"]==0
                    assert stage["wall_seconds_limit"]==1200 and stage["address_space_bytes"]==8589934592
                    assert stage["stack_bytes"]==67108864
    postcheck=json.loads(exact(receipts["import-postcheck.json"]))
    assert postcheck["status"]=="passed" and postcheck["selected_original_count"]==93
    assert postcheck["accepted_dependency_rebuilds"]==postcheck["accepted_dependency_replays"]==0
    pending={r["module"]:[d for d in r["imports"] if d in TARGETS] for r in MANIFEST["targets"]}
    assert pending=={TARGETS[0]:[],TARGETS[1]:[TARGETS[0]]}
    assert scalar["module"] in MANIFEST["targets"][0]["imports"]
    assert not any(accepted[1] in r["imports"] for r in MANIFEST["targets"])
    save("successor-dispatch-check.json",{"status":"passed","original_run":dispatch["original_run"],
      "original_evidence_commit":dispatch["original_evidence_commit"],"consumed_sources_reentered":False,
      "selected_order":TARGETS,"pending_imports":pending,"restored_accepted_scalar":scalar["module"],
      "excluded_accepted_module":accepted[1],"original94_identity_checks":189,
      "accepted_original_rebuilds":0,"accepted_original_replays":0,"proof_processes":0})

def preflight():
    active_tree_unchanged();selftest();check_dispatch()
    assert json.loads((HERE/"dependency-carriers.json").read_bytes())==PLAN
    registry=json.loads((HERE/"target-registry.json").read_bytes())
    assert registry["targets"]==MANIFEST["targets"] and registry["scope"]==MANIFEST["scope"]
    assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert os.environ["GITHUB_EVENT_NAME"]=="push"
    original93=json.loads(exact(MANIFEST["original93_provider"]))
    original95=json.loads(exact(MANIFEST["original95_provider"]))
    assert len(original93["module_members"])==93 and len(original95["module_members"])==95
    old93={r["module"]:r for r in original93["module_members"]}
    old95={r["module"]:r for r in original95["module_members"]}
    assert PLAN["accepted_order"][:93]==original93["selected_original_order"]
    assert [r["module"] for r in originals]==PLAN["accepted_order"]
    for r in originals[:93]:
        historical=old95[r["module"]]
        assert set(r)==set(historical) and r["module"]==historical["module"]
        for kind in ("source","object","trace"):
            a,b,c=r[kind],historical[kind],old93[r["module"]][kind]
            if a is None or b is None or c is None:assert a is b is c;continue
            assert set(a)==set(b)==set(c) and {"bytes","sha256"}<=set(a)
            projected=lambda p:{k:v for k,v in p.items() if k!="archive_id"}
            assert projected(a)==projected(b)==projected(c)
    assert set(TARGETS).isdisjoint(PLAN["accepted_order"])
    assert set(TARGETS).isdisjoint(old93)
    assert all("COneNongrowing" not in m for m in TARGETS)
    for row in MANIFEST["targets"]:
        sr=exact(row["source"]);ar=exact(row["audit"])
        for raw in (sr,ar):
            clean=parser.strip(raw.decode())
            assert not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean))
        assert parser.imports(sr.decode())==row["imports"]
        queries=re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",ar.decode(),re.M)
        expected=row["endpoints"]
        assert len(queries)==len(expected) and len({e.rsplit(".",1)[-1] for e in expected})==len(expected)
        assert all(q in {e,e.rsplit(".",1)[-1]} for q,e in zip(queries,expected))
        assert len(re.findall(r"^#check\b",ar.decode(),re.M))==row["audit_queries"]
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==3
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==57
    assert sum(r["audit_queries"] for r in MANIFEST["targets"])==4
    save("preflight.json",{"status":"passed","source_commit":SOURCE_COMMIT,
      "target_order":TARGETS,"accepted_originals":94,"new_targets":2,
      "declared_full_theorem_checks":3,"declared_predicate_checks":1,
      "actual_imported_audits":"NOT_RUN_IN_PREFLIGHT",
      "unknown_original_restarts":0,"old_controller_entrypoints_invoked":False,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED"})
def restore():
    preflight();assert not WORK.exists(),"Fresh materialization only"
    expected={}
    for row in originals:
        for kind in ("source","object","trace"):
            p=row[kind]
            if p is not None:
                assert p["member"] not in expected
                expected[p["member"]]=(row["module"],kind,p)
    assert len(PLAN["original_archives"])==1
    archive=PLAN["original_archives"][0];parts=[];transport=[]
    assert archive["id"]=="c389-repair4-original-run52716591425-1"
    for i,p in enumerate(archive["parts"]):
        assert p["index"]==i and p["offset"]==sum(len(x) for x in parts)
        data,route=acquire_part(p);parts.append(data)
        transport.append({"pin":p,"route":route,"observed":pin(data)})
    raw=b"".join(parts);match(raw,archive,"whole original archive")
    save("archive-transport.json",{"status":"passed","archive":archive,
      "parts":transport,"observed":{"bytes":len(raw),"sha256":sha(raw)},
      "proof_processes":0,"restored_modules_requested":94})
    WORK.mkdir(parents=True);found=set();all_names=set()
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r|gz") as tf:
        for member in tf:
            relative(member.name)
            assert member.name not in all_names;all_names.add(member.name)
            if member.name not in expected:continue
            module,kind,p=expected[member.name]
            assert member.isfile() and member.size==p["bytes"]
            stream=tf.extractfile(member);assert stream is not None
            data=stream.read(p["bytes"]+1);match(data,p,module+" restored "+kind)
            if kind=="source":dest=module_path(SOURCES,module,".lean")
            elif kind=="object":dest=module_path(OBJECTS,module,".olean")
            else:dest=module_path(OUT/"original-trace-evidence",module,".trace")
            assert not dest.exists()
            dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
            found.add(member.name)
    assert found==set(expected),"Missing exact original members"
    imports={}
    for r in originals:imports[r["module"]]=parser.imports(module_path(SOURCES,r["module"],".lean").read_text())
    for row in MANIFEST["targets"]:
        data=exact(row["source"]);dest=module_path(SOURCES,row["module"],".lean")
        assert not dest.exists();dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data);dest.chmod(0o444);imports[row["module"]]=row["imports"]
    reached=set();active=set();external=set()
    def visit(m):
        if m in reached:return
        assert m in imports and m not in active,m
        active.add(m)
        for dep in imports[m]:
            if dep.startswith("P196."):visit(dep)
            else:assert dep.split(".")[0] in {"Init","Lean","Std"};external.add(dep)
        active.remove(m);reached.add(m)
    for m in TARGETS:visit(m)
    assert reached==set(imports) and len(reached)==96,"Exact minimal source closure"
    for r in originals:
        assert not any(d in TARGETS for d in imports[r["module"]]),"Original depends on pending source"
    save("selected-dependency-intake.json",{"status":"passed","selected_modules":[r["module"] for r in originals],
      "module_members":originals,"imports":imports,"toolchain_imports":sorted(external),
      "source_object_members":188,"retained_trace_members":len(expected)-188,
      "original93_provider":MANIFEST["original93_provider"],"original93_review":MANIFEST["original93_review"],
      "historical_original95_route":MANIFEST["original95_provider"],"original94_provider":MANIFEST["original94_provider"],
      "accepted_scalar_projection":MANIFEST["accepted_two_restore_only_projection"],"archive":archive,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    check_dependencies()
def collect():
    if WORK.exists() and (OUT/"selected-dependency-intake.json").exists():
        try:
            active_tree_unchanged();check_dependencies()
            if os.environ.get("LEAN_SYSROOT"):runtime()
            save("import-postcheck.json",{"status":"passed","selected_original_count":94,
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
