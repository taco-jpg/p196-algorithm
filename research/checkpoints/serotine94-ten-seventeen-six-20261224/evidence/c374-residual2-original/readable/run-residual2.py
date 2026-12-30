#!/usr/bin/env python3
"""Execute only the two Forward/ActualOlder unresolved targets, using the literal accepted scheduler
and capped process/audit leaves. The original seven-target controller is not run."""
from pathlib import Path
import ast,hashlib,importlib.util,json,os,re,resource,shutil,signal,subprocess,sys,time,traceback,uuid
ROOT=Path("/workspace/scratch/p196-root94-c372-gseven-local")
HERE=Path(__file__).resolve().parent
OUT=HERE/"attempt1"
OLD=Path("/workspace/scratch/p196-root94-c372-local-envelope/attempt3/r94-evidence")
PREFIX="research/checkpoints/serotine94-ten-seventeen-six-20261224"
SELECTION=ROOT/PREFIX/"construction/c374-residual2-original99-selection.json"
SYSROOT=Path("/workspace/shared/p196-d13-recovery644/runtime/lean4")
ALLOWED={"propext","Classical.choice","Quot.sound"}
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
TOOLCHAIN="leanprover/lean4:v4.19.0"
COMMIT=os.environ["P196_SOURCE_COMMIT"]
BASE="65c04074009dfc15152cc169b9ed002d34653964"
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def pin(b):return {"bytes":len(b),"sha256":sha(b),"blob":git(b)}
def match(b,p,label):
    for k,v in pin(b).items():
        if k in p:assert p[k]==v,(label,k,p[k],v)
    return b
def relative(s):
    p=Path(s);assert not p.is_absolute() and ".." not in p.parts,s
    return p
def module_path(root,module,suffix):return root/Path(*module.split(".")).with_suffix(suffix)
def exact(path,p):
    assert path.is_file() and not path.is_symlink(),str(path)
    return match(path.read_bytes(),p,str(path))
def save(name,value):
    path=OUT/relative(name);path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_name(path.name+".tmp");tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n");tmp.replace(path)
def function(raw,name):
    node=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name==name)
    return "\n".join(raw.splitlines()[node.lineno-1:node.end_lineno])+"\n"
assert __debug__
assert not OUT.exists(),"An existing attempt is immutable; never repeat accepted targets"
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==COMMIT
selection_raw=exact(SELECTION,{"blob":"700587637cd5c65f320d3b22cb1ab2688cb8c471","bytes":33579,"sha256":"3805153dd4aa763085367010c423bd423fabedcecfd29021ca70ed3ff856b266"})
selection=json.loads(selection_raw)
assert selection["scope"]=={"modules":2,"endpoints":3,"full_inputs":15,"import_only_originals":99}
OUT.mkdir(parents=True)
SOURCES=OUT/"target-work/sources";OBJECTS=OUT/"target-work/objects";AUDITS=OUT/"target-work/audits"
for p in (SOURCES,OBJECTS,AUDITS,OUT/"actual-controls"):p.mkdir(parents=True,exist_ok=True)
(OUT/"actual-controls/selection.json").write_bytes(selection_raw)
shutil.copyfile(__file__,OUT/"actual-controls/run-residual2.py")
corepath=ROOT/"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/run_gate.py"
core=corepath.read_text()
g7path=ROOT/PREFIX/"gate-c367-gseven7/run_gate.py"
g7raw=exact(g7path,{"blob":"3e1dd16f7d4638c62d2c7207d1568aa7e9b0305d","bytes":106854,"sha256":"413cd960c4806c5220f5d548e6f4cd6b403f03257cc5ba16fae37ca0f3c8b36e"}).decode()
run_raw=function(core,"run")
assert run_raw==(Path("/workspace/scratch/p196-root94-c372-local-envelope/frozen-capped-run-function.py.txt").read_text()),"Literal capped runner changed"
audit_raw=function(core,"audit_axioms")
verify_raw=function(g7raw,"verify")
for name,raw in (("capped-run.py.txt",run_raw),("audit-axioms.py.txt",audit_raw),("literal-g7-verify.py.txt",verify_raw)):
    (OUT/"actual-controls"/name).write_text(raw)
save("controller-reuse.json",{"status":"LITERAL_FUNCTION_REUSE","g7_controller":pin(g7raw.encode()),"core_controller":pin(core.encode()),"functions":{n:pin(r.encode()) for n,r in (("run",run_raw),("audit_axioms",audit_raw),("verify",verify_raw))},"original_g7_entrypoint_invoked":False,"selected_targets":2})
MANIFEST={"targets":selection["targets"],"base_commit":BASE}
TARGETS=[r["module"] for r in MANIFEST["targets"]]
EXPECTED_SCOPE={"target_modules":2,"theorem_endpoints":3,"full_explicit_inputs":15}
run_id="local-r94-residual2-"+uuid.uuid4().hex
os.environ.update(GITHUB_SHA=COMMIT,GITHUB_RUN_ID=run_id,GITHUB_RUN_ATTEMPT="1")
save("local-execution.json",{"backend":"LOCAL","run_id":run_id,"github_run_id":None,"github_job_id":None,"source_commit":COMMIT,"native_controller_scope":"LITERAL_G7_VERIFY_FUNCTION_WITH_EXPLICIT_RESIDUAL2_SELECTION","source_selection":pin(selection_raw),"p196":"UNRESOLVED"})
identity=json.loads((OLD/"official-checker-identity.json").read_text())
save("official-checker-identity.json",identity)
providerpin=selection["original95_provider"]["pin"]
providerraw=exact(ROOT/relative(providerpin["path"]),providerpin)
provider=json.loads(providerraw)
(OUT/"actual-controls/original95-provider.json").write_bytes(providerraw)
originals=[]
for r in provider["module_members"]:
    row={"module":r["module"],"source":r["source"],"object":r["object"]}
    for k,suf,root in (("source",".lean",SOURCES),("object",".olean",OBJECTS)):
        src=OLD/relative(r[k]["member"]);data=exact(src,r[k])
        dst=module_path(root,r["module"],suf);dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data);dst.chmod(0o444)
    originals.append(row)
assert len(originals)==95
for r in selection["newly_accepted_originals"]:
    evidenceRoot=Path(selection["original_evidence_roots"][r["module"]])
    assert r["status"]=="passed" and r["same_object_preserved"] is True
    assert r["source_commit"] in selection["original_source_commits"]
    name=r["module"].split(".")[-1]
    oldreceipt=evidenceRoot/("acceptance-"+name+".json")
    assert json.loads(oldreceipt.read_text())==r
    shutil.copyfile(oldreceipt,OUT/"actual-controls"/oldreceipt.name)
    for filename,p in r["actual_stage_receipts"].items():
        data=exact(evidenceRoot/filename,p);(OUT/"actual-controls"/filename).write_bytes(data)
        if filename.endswith(".json"):
            stage=json.loads(data);assert stage["status"]=="passed" and stage["returncode"]==0 and not stage.get("timeout")
    assert r["official_checker"]==identity
    assert all(set(v)<=ALLOWED for v in r["observed_axioms"].values())
    rawobj=next(p for p in selection["newly_accepted_raw_objects"] if p["path"].endswith("/"+name+".olean"))
    row={"module":r["module"],"source":r["source"],"object":rawobj}
    for k,suf,root in (("source",".lean",SOURCES),("object",".olean",OBJECTS)):
        src=module_path(evidenceRoot/"target-work"/("sources" if k=="source" else "objects"),r["module"],suf)
        data=exact(src,row[k]);dst=module_path(root,r["module"],suf)
        dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data);dst.chmod(0o444)
    exact(evidenceRoot/"target-work/audits"/("Audit_"+name+".lean"),r["imported_audit_source"])
    exact(evidenceRoot/"target-work/audits"/("Audit_"+name+".olean"),r["audit_object"])
    originals.append(row)
assert len(originals)==99 and len({r["module"] for r in originals})==99
assert set(TARGETS).isdisjoint(r["module"] for r in originals)
parserpath=ROOT/"tools/lean_source.py"
exact(parserpath,{"blob":"e5be91155c1263d12742047dee17bfc1a831b411","bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"})
spec=importlib.util.spec_from_file_location("literal_lean_source",parserpath);parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
targetpins={}
for row in MANIFEST["targets"]:
    sr=exact(ROOT/relative(row["source"]["path"]),row["source"])
    ar=exact(ROOT/relative(row["audit"]["path"]),row["audit"])
    for label,b in (("source",sr),("audit",ar)):
        clean=parser.strip(b.decode())
        assert not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),(row["module"],label)
    assert list(parser.imports(parser.strip(sr.decode())))==row["imports"],row["module"]
    queries=re.findall(r"^#print axioms ([A-Za-z0-9_.]+)\s*$",ar.decode(),re.M)
    assert queries==row["endpoints"],(row["module"],queries)
    assert len(re.findall(r"^example\b",ar.decode(),re.M))==len(row["endpoints"])
    dst=module_path(SOURCES,row["module"],".lean");dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(sr);dst.chmod(0o444)
    (OUT/"actual-controls"/("Audit_"+row["name"]+".lean")).write_bytes(ar)
    targetpins[row["module"]]=row["source"]
save("selected-dependency-intake.json",{"status":"passed","selected_modules":[r["module"] for r in originals],"bindings":originals,"original95_provider":providerpin,"new4_original_receipts_preserved":True,"source_object_members":198,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
initial_lean_tree=subprocess.check_output(["git","rev-parse","HEAD:lean"],cwd=ROOT,text=True).strip()
assert subprocess.check_output(["git","rev-parse",BASE+":lean"],cwd=ROOT,text=True).strip()==initial_lean_tree
checker=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
checkerlib=ROOT/"lean/.lake/lean4checker/.lake/build/lib/lean"
assert not list(checkerlib.rglob("P196/**/*.olean")),"Checker library must not shadow P196 originals"
runtimepins={
    SYSROOT/"bin/lean":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    SYSROOT/"lib/lean/libleanshared.so":"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d",
    checker:"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}
def runtime():
    for path,h in runtimepins.items():assert path.is_file() and sha(path.read_bytes())==h,str(path)
    return SYSROOT
def active_tree_unchanged():
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==COMMIT
    assert subprocess.check_output(["git","diff","--name-only",BASE,"--","lean"],cwd=ROOT,text=True).strip()==""
    for row in MANIFEST["targets"]:
        exact(ROOT/relative(row["source"]["path"]),row["source"]);exact(ROOT/relative(row["audit"]["path"]),row["audit"])
def proof_environment():
    env=dict(os.environ);env["PATH"]=str(SYSROOT/"bin")+os.pathsep+env.get("PATH","")
    env["LEAN_PATH"]=str(OBJECTS)+os.pathsep+str(checkerlib);env["LEAN_NUM_THREADS"]="1"
    env.pop("LEAN_SRC_PATH",None);return env
def check_dependencies():
    for row in originals:
        exact(module_path(SOURCES,row["module"],".lean"),row["source"])
        exact(module_path(OBJECTS,row["module"],".olean"),row["object"])
    for row in MANIFEST["targets"]:exact(module_path(SOURCES,row["module"],".lean"),row["source"])
    allowed={module_path(OBJECTS,r["module"],".olean") for r in originals}|{module_path(OBJECTS,m,".olean") for m in TARGETS}
    actual=set(OBJECTS.rglob("*.olean"))
    assert actual<=allowed,"Unexpected object could shadow an authenticated module"
    assert not any(p.is_symlink() for p in OBJECTS.rglob("*")),"No symlink import shadow"
    return {"selected_modules":[r["module"] for r in originals]}
for raw in (run_raw,audit_raw,verify_raw):exec(compile(raw,"<literal-frozen-function>","exec"),globals())
error=None
try:verify()
except BaseException as exc:
    error={"type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc()}
    save("original-exception.json",error);print(json.dumps(error),flush=True)
finally:
    try:
        active_tree_unchanged();check_dependencies();runtime()
        save("import-postcheck.json",{"status":"passed","selected_original_count":99,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    except BaseException as exc:
        save("import-postcheck.json",{"status":"failed","error":repr(exc)})
        for p in OUT.glob("acceptance*.json"):p.rename(p.with_name(p.stem+"-invalidated.json"))
        raise
    save("local-outcomes.json",{"status":"PARTIAL_OR_FAILED" if error else "ALL_ACCEPTED","run_id":run_id,"native_processes_recorded":len(list(OUT.glob("compile-*.json"))),"accepted_provider_rebuilds":0,"accepted_provider_replays":0,"error":error})
sys.exit(1 if error else 0)

