#!/usr/bin/env python3
"""Finite changed-source Sixth successor; restore95 originals and reuse four literal capped verification leaves."""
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
assert MANIFEST["schema"]=="P196_C397_SIXTH_R2_ORIGINAL95_ACTUAL_V1"
assert MANIFEST["scope"]=={"target_modules":1,"theorem_endpoints":2,"full_explicit_inputs":40,"import_only_originals":95}
for p in MANIFEST["files"]:exact(p)
assert len({p["path"] for p in MANIFEST["files"]})==len(MANIFEST["files"])
PLAN=json.loads(exact(MANIFEST["input_plan"]))
assert PLAN["counts"]["original_accepted_members"]==95 and len(PLAN["accepted_members"])==95
assert PLAN["target_order"]==[r["module"] for r in MANIFEST["targets"]]
assert len(PLAN["targets"])==len(MANIFEST["targets"])==1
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
    assert dispatch["schema"]=="P196_C397_CONSUMED_SIXTH_R1_TO_R2_DISPATCH_V1"
    assert dispatch["selected_order"]==TARGETS and dispatch["scope"]==MANIFEST["scope"]
    assert dispatch["original_run"]==52739498255 and dispatch["original_attempt"]==1
    assert dispatch["original_source_commit"]=="0c2e6a09140231a92e05000b03806c19befe9463"
    assert dispatch["original_evidence_commit"]=="a13c82ae8f9c83d4ca153b83c0867f1ee720dd89"
    old_plan=json.loads(exact(PLAN["previous_plan"]))
    assert PLAN["compiler_checker"]==old_plan["compiler_checker"]
    assert PLAN["limits"]==old_plan["limits"]
    provider=json.loads(exact(MANIFEST["current_original95_provider"]))
    old_provider=json.loads(exact(MANIFEST["original94_provider"]))
    assert PLAN["current_original95_provider"]==MANIFEST["current_original95_provider"]==dispatch["original95_provider"]
    assert PLAN["original94_provider"]==MANIFEST["original94_provider"]==dispatch["original94_provider"]
    assert originals==provider["module_members"] and len(originals)==95
    assert PLAN["accepted_order"]==provider["selected_original_order"]==[r["module"] for r in originals]
    historical=provider["historical_original94_members"]
    assert historical==old_provider["module_members"]==old_plan["accepted_members"] and len(historical)==94
    assert PLAN["original_archives"]==[provider["archive"]]
    assert provider["archive"]["id"]=="c396-physical-r3-original-run52739498255-1"
    for old,new in zip(historical,originals[:94]):
        assert set(old)==set(new) and old["module"]==new["module"]
        for key in old:
            if key not in {"source","object","trace"}:assert old[key]==new[key]
        for kind in ("source","object","trace"):
            a,b=old[kind],new[kind]
            if a is None or b is None:assert a is b;continue
            assert set(a)==set(b) and {"bytes","sha256"}<=set(a)
            identity=lambda p:{k:v for k,v in p.items() if k not in {"archive_id","member"}}
            assert identity(a)==identity(b),(old["module"],kind,"historical fields")
            assert b["archive_id"]==provider["archive"]["id"]
    fifth=provider["accepted_members"][0]
    assert len(provider["accepted_members"])==1 and fifth==originals[-1]
    assert fifth["module"]=="P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFutureFifth"
    assert fifth["source"]["blob"]=="665fa679f9b59d3c7adea0c630e2e07e84e88717"
    assert fifth["object"]["blob"]=="a9708c8661702381092d53ec36b77a2734548aca"
    assert fifth["trace"] is None and fifth["module"] not in TARGETS
    receipt_raw=exact(fifth["acceptance"])
    assert provider["original_acceptance"]["pin"]==fifth["acceptance"]
    assert provider["original_acceptance"]["raw"].encode()==receipt_raw
    acceptance=json.loads(receipt_raw)
    assert acceptance["status"]=="passed" and acceptance["same_object_preserved"] is True
    assert acceptance["module"]==fifth["module"] and acceptance["source_commit"]==dispatch["original_source_commit"]
    assert acceptance["run_id"]==str(dispatch["original_run"]) and acceptance["attempt"]=="1"
    assert acceptance["object"]=={k:fifth["object"][k] for k in ("bytes","sha256")}
    assert acceptance["observed_axioms"]==fifth["observed_axioms"]
    assert acceptance["accepted_dependency_rebuilds"]==acceptance["accepted_dependency_replays"]==0
    receipts=dispatch["original_receipts"]
    scheduler=json.loads(exact(receipts["dependency-scheduler.json"]))
    index=json.loads(exact(receipts["FILE_INDEX.json"]))
    intake=json.loads(exact(receipts["selected-dependency-intake.json"]))
    for record in (scheduler,index):
        assert record["source_commit"]==dispatch["original_source_commit"]
        assert record["run_id"]==str(dispatch["original_run"]) and record["attempt"]=="1"
    assert intake["module_members"]==historical and intake["selected_modules"]==old_plan["accepted_order"]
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
    assert count==191 and scheduler["global_integrity_confirmed"] is True
    assert scheduler["accepted_modules"]==[fifth["module"]] and scheduler["accepted_endpoint_count"]==1
    assert scheduler["accepted_full_explicit_inputs"]==17
    assert scheduler["failed_modules"]==TARGETS and scheduler["skipped_modules"]==[]
    assert len(dispatch["repairs"])==1
    assert all(r["source"]["blob"] not in dispatch["consumed_source_blobs"] for r in MANIFEST["targets"])
    old_rows={r["module"]:r for r in old_plan["targets"]}
    row=MANIFEST["targets"][0];old_row=old_rows[row["module"]];repair=dispatch["repairs"][0]
    assert repair["module"]==row["module"]
    assert repair["old_source"]==old_row["source"] and repair["new_source"]==row["source"]
    assert row["source"]["blob"]=="18cde29b5769351cd24da6a257fef1d1a9e4d8dc"
    assert row["audit"]==old_row["audit"]==repair["audit"]
    assert all(row[k]==old_row[k] for k in ("imports","endpoints"))
    before=exact(repair["old_source"]);after=exact(row["source"])
    member="target-work/sources/"+row["module"].replace(".","/")+".lean"
    match(before,index["files"][member],row["module"]+" actual failed R1")
    inverse=json.loads(exact(repair["inverse"]))
    assert inverse["old_raw"].encode()==before and inverse["new_raw"].encode()==after
    assert inverse["audit_raw"].encode()==exact(row["audit"])
    assert repair["edits"]==inverse["edits"] and len(repair["edits"])==2
    changed=before.decode()
    for item in repair["edits"]:
        at=item["offset"]
        assert changed[at:at+len(item["before"])]==item["before"]
        changed=changed[:at]+item["after"]+changed[at+len(item["before"]):]
    assert changed.encode()==after
    restored=after.decode()
    for item in reversed(repair["edits"]):
        at=item["offset"]
        assert restored[at:at+len(item["after"])]==item["after"]
        restored=restored[:at]+item["before"]+restored[at+len(item["after"]):]
    assert restored.encode()==before,"Whole two-error source repair inverse"
    peer=json.loads(exact(repair["independent_peer"]))
    assert peer["status"]=="GENUINE_SOURCE_API_DELTA_PASS_NATIVE_PENDING"
    assert peer["selected_source"]==row["source"] and peer["unchanged_audit"]==row["audit"]
    assert peer["complete_source_api_inverse"]==repair["inverse"]
    assert peer["check_count"]==37 and peer["mathematical_assessment_count"]==6
    assert peer["blocking_findings"]==peer["subject_corrections"]==[]
    stage=json.loads(exact(receipts["compile-"+row["name"]+".json"]))
    log=exact(receipts["compile-"+row["name"]+".log"])
    assert stage["status"]=="failed" and stage["returncode"]==1 and not stage.get("timeout",False)
    assert "launch_error" not in stage and stage["wall_seconds_limit"]==1200
    assert stage["address_space_bytes"]==8589934592 and stage["stack_bytes"]==67108864
    assert stage["log_bytes"]==len(log)==542 and stage["log_sha256"]==sha(log)
    assert log.decode().count(": error:")==2
    assert stage["command"][-1].endswith("/"+row["module"].replace(".","/")+".lean")
    assert "target-work/objects/"+row["module"].replace(".","/")+".olean" not in index["files"]
    post=json.loads(exact(receipts["import-postcheck.json"]))
    assert post["status"]=="passed" and post["selected_original_count"]==94
    assert post["accepted_dependency_rebuilds"]==post["accepted_dependency_replays"]==0
    pending={r["module"]:[d for d in r["imports"] if d in TARGETS] for r in MANIFEST["targets"]}
    assert pending=={TARGETS[0]:[]} and row["imports"]==[fifth["module"]]
    assert set(PLAN["excluded_common_return_modules"]).isdisjoint(set(TARGETS)|set(PLAN["accepted_order"]))
    save("successor-dispatch-check.json",{"status":"passed","original_run":dispatch["original_run"],
      "original_evidence_commit":dispatch["original_evidence_commit"],"consumed_sources_reentered":False,
      "selected_order":TARGETS,"pending_imports":pending,"restored_accepted_fifth":fifth["module"],
      "original95_identity_checks":191,"prior_R1_error_count":2,"proof_source_edits":2,
      "accepted_original_rebuilds":0,"accepted_original_replays":0,"proof_processes":0})

def preflight():
    active_tree_unchanged();selftest();check_dispatch()
    assert json.loads((HERE/"dependency-carriers.json").read_bytes())==PLAN
    registry=json.loads((HERE/"target-registry.json").read_bytes())
    assert registry["targets"]==MANIFEST["targets"] and registry["scope"]==MANIFEST["scope"]
    assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert os.environ["GITHUB_EVENT_NAME"]=="push"
    provider=json.loads(exact(MANIFEST["current_original95_provider"]))
    historical=json.loads(exact(MANIFEST["original94_provider"]))
    assert provider["historical_original94_members"]==historical["module_members"]
    assert originals==provider["module_members"] and len(originals)==95
    assert [r["module"] for r in originals]==PLAN["accepted_order"]
    assert set(TARGETS).isdisjoint(PLAN["accepted_order"])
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
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==2
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==40
    assert sum(r["audit_queries"] for r in MANIFEST["targets"])==2
    save("preflight.json",{"status":"passed","source_commit":SOURCE_COMMIT,
      "target_order":TARGETS,"accepted_originals":95,"new_targets":1,
      "declared_full_theorem_checks":2,"declared_predicate_checks":0,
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
    assert archive["id"]=="c396-physical-r3-original-run52739498255-1"
    for i,p in enumerate(archive["parts"]):
        assert p["index"]==i and p["offset"]==sum(len(x) for x in parts)
        data,route=acquire_part(p);parts.append(data)
        transport.append({"pin":p,"route":route,"observed":pin(data)})
    raw=b"".join(parts);match(raw,archive,"whole original archive")
    save("archive-transport.json",{"status":"passed","archive":archive,
      "parts":transport,"observed":{"bytes":len(raw),"sha256":sha(raw)},
      "proof_processes":0,"restored_modules_requested":95})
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
    provider=json.loads(exact(MANIFEST["current_original95_provider"]))
    assert {m:imports[m] for m in PLAN["accepted_order"]}==provider["imports"]
    assert sum(sum(d.startswith("P196.") for d in deps) for deps in imports.values())==161
    for r in originals:
        assert not any(d in TARGETS for d in imports[r["module"]]),"Original depends on pending source"
    save("selected-dependency-intake.json",{"status":"passed","selected_modules":[r["module"] for r in originals],
      "module_members":originals,"imports":imports,"toolchain_imports":sorted(external),
      "source_object_members":190,"retained_trace_members":len(expected)-190,
      "historical_original94_provider":MANIFEST["original94_provider"],
      "current_original95_provider":MANIFEST["current_original95_provider"],
      "accepted_fifth_acceptance":MANIFEST["accepted_fifth_acceptance"],"archive":archive,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    check_dependencies()
def collect():
    if WORK.exists() and (OUT/"selected-dependency-intake.json").exists():
        try:
            active_tree_unchanged();check_dependencies()
            if os.environ.get("LEAN_SYSROOT"):runtime()
            save("import-postcheck.json",{"status":"passed","selected_original_count":95,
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
