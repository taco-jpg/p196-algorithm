#!/usr/bin/env python3
"""Finite six-target Common/Return cohort; restore exact111 originals from two archives and reuse four frozen verification leaves."""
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
assert MANIFEST["schema"]=="P196_C394_COMMON_RETURN6_ORIGINAL111_ACTUAL_V1"
assert MANIFEST["scope"]=={"target_modules":6,"theorem_endpoints":6,"full_explicit_inputs":84,"import_only_originals":111}
for p in MANIFEST["files"]:exact(p)
assert len({p["path"] for p in MANIFEST["files"]})==len(MANIFEST["files"])
PLAN=json.loads(exact(MANIFEST["input_plan"]))
assert PLAN["counts"]["original_accepted_members"]==111 and len(PLAN["accepted_members"])==111
assert PLAN["target_order"]==[r["module"] for r in MANIFEST["targets"]]
assert len(PLAN["targets"])==len(MANIFEST["targets"])==6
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
    base=json.loads(exact(MANIFEST["original111_base"]))
    ledger=json.loads(exact(MANIFEST["dispatch_ledger"]))
    assert PLAN["original111_base"]==MANIFEST["original111_base"]
    assert PLAN["dispatch_ledger"]==MANIFEST["dispatch_ledger"]
    assert PLAN["accepted_order"]==base["accepted_order"]
    assert originals==base["accepted_members"] and len(originals)==111
    assert PLAN["original_archives"]==base["archives"]
    assert PLAN["original_imports"]==base["imports"]
    assert PLAN["historical_qualifications"]==base["historical_qualifications"]
    assert PLAN["original110_join"]==base["original110_join"]==MANIFEST["original110_join"]
    assert PLAN["accepted_BitCut_projection"]==base["accepted_BitCut_projection"]==MANIFEST["accepted_BitCut_projection"]
    assert originals[-1]==base["accepted_BitCut_full_original_record"]
    assert originals[-1]["module"]=="P196.Direct196Nongrowth.COneNineEightOlderBitCut"
    assert originals[-1]["source"]["blob"]=="054a8aff3c7fe8f4240b59df60776ddb46ced42b"
    assert originals[-1]["object"]["blob"]=="96381b3e13974842681865d1e5f1cf1fcd4f3f72"
    assert all(r["trace"] is None for r in originals)
    archives=PLAN["original_archives"]
    assert [a["id"] for a in archives]==["c359-local148189-original122","c391-common4-original-run52723102333-1"]
    assert [len(a["parts"]) for a in archives]==[8,5]
    ids={a["id"] for a in archives}
    for row in originals:
        assert {"module","source","object","trace"}<=set(row)
        for kind in ("source","object"):
            p=row[kind]
            assert {"bytes","sha256","blob","archive_id","member"}==set(p)
            assert p["archive_id"] in ids
            relative(p["member"])
    expected_names=["COneNineCommonOlderHistory","COneNineEightOlderSixthScalar","COneNineEightOlderActual","COneNineOddReturn","COneNineCommonReturn","COneNineEightCommonReturn"]
    assert TARGETS==["P196.Direct196Nongrowth."+n for n in expected_names]
    assert [r["source"]["blob"] for r in MANIFEST["targets"]]==["27e0f4b1f8521e85c1f3ccda55234bc954b5c655","ae2e4080028ac4597377d7602be2ba1b0223ca97","6b22437a624f09854bee465feca55fdeaa5c0db9","526cf2945aa9724af71881c7d9f92521bf455443","1e083aa17c3f68e11315df0020fbe8b8b53da90d","728531dd57513a933f56f52f3db122f31022b934"]
    assert ledger["target_order"]==TARGETS
    assert [r["module"] for r in ledger["targets"]]==TARGETS
    assert [r["selected_source"] for r in ledger["targets"]]==[r["source"] for r in MANIFEST["targets"]]
    assert [r["selected_audit"] for r in ledger["targets"]]==[r["audit"] for r in MANIFEST["targets"]]
    assert [r["previous_native_state"] for r in ledger["targets"]]==["FAILED_CONSUMED","FAILED_CONSUMED","SKIPPED_PENDING_DEPENDENCY","NOT_ENTERED","NOT_ENTERED","NOT_ENTERED"]
    assert all(r["selected_native_state"]=="NOT_ENTERED" for r in ledger["targets"])
    assert all(ledger[k]==0 for k in ("unchanged_failed_source_reentries","accepted_target_reentries","unknown_original_restarts"))
    assert PLAN["source_reviews"]==MANIFEST["source_reviews"]==[r["source_review"] for r in ledger["targets"]]
    for target,review in zip(MANIFEST["targets"],MANIFEST["source_reviews"]):
        assert all(target[k]==review[k] for k in ("module","source","audit"))
        exact(review["independent"])
    pending={r["module"]:[d for d in r["imports"] if d in TARGETS] for r in MANIFEST["targets"]}
    assert pending=={TARGETS[0]:[],TARGETS[1]:[],TARGETS[2]:[TARGETS[0]],TARGETS[3]:[],TARGETS[4]:[TARGETS[3],TARGETS[0]],TARGETS[5]:[TARGETS[2],TARGETS[4]]}
    assert pending==ledger["pending_imports"]
    assert ledger["independent_targets"]==[TARGETS[0],TARGETS[1],TARGETS[3]]
    assert PLAN["G1_dependency"] is False and ledger["G1_dependency"] is False
    assert set(TARGETS).isdisjoint(PLAN["accepted_order"])
    assert all("COneNongrowing" not in name for name in [*TARGETS,*PLAN["accepted_order"]])
    excluded=set(MANIFEST["other_cohort_modules"])
    assert excluded.isdisjoint(TARGETS) and excluded.isdisjoint(PLAN["accepted_order"])
    assert "P196.Direct196Nongrowth.COneNineElevenReturn" not in set(TARGETS)|set(PLAN["accepted_order"])
    save("selected-original111-plan-check.json",{"status":"passed","selected_order":TARGETS,
      "accepted_original_count":111,"original_archive_count":2,"original_archive_parts":13,
      "complete_member_records_literal":True,"historical_null_fields_retained":True,
      "historical_1210s_and_authority_qualifications_retained":True,"accepted_BitCut_restored_only":True,
      "pending_target_imports":pending,"independent_targets":ledger["independent_targets"],
      "other_cohort_modules_excluded":sorted(excluded),"accepted_original_rebuilds":0,
      "accepted_original_replays":0,"proof_processes":0})

def preflight():
    active_tree_unchanged();selftest();check_dispatch()
    assert json.loads((HERE/"dependency-carriers.json").read_bytes())==PLAN
    registry=json.loads((HERE/"target-registry.json").read_bytes())
    assert registry["targets"]==MANIFEST["targets"] and registry["scope"]==MANIFEST["scope"]
    assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert os.environ["GITHUB_EVENT_NAME"]=="push"
    base=json.loads(exact(MANIFEST["original111_base"]))
    current={r["module"]:r for r in base["accepted_members"]}
    assert [r["module"] for r in originals]==PLAN["accepted_order"]
    assert len(originals)==111 and all(r==current[r["module"]] for r in originals)
    assert set(TARGETS).isdisjoint(current)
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
        assert len(re.findall(r"^example\b",ar.decode(),re.M))==row["audit_examples"]
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==6
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==84
    assert sum(r["audit_queries"] for r in MANIFEST["targets"])==7
    assert sum(r["audit_examples"] for r in MANIFEST["targets"])==7
    save("preflight.json",{"status":"passed","source_commit":SOURCE_COMMIT,
      "target_order":TARGETS,"accepted_originals":111,"new_targets":6,
      "declared_full_theorem_checks":6,"declared_predicate_checks":8,
      "actual_imported_audits":"NOT_RUN_IN_PREFLIGHT",
      "unknown_original_restarts":0,"old_controller_entrypoints_invoked":False,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED"})
def restore_originals_from_two_archives():
    """Materialize only the111 pinned original modules; execute no proof processes."""
    assert not WORK.exists(),"Fresh materialization only"
    archives=PLAN["original_archives"]
    expected_ids=["c359-local148189-original122","c391-common4-original-run52723102333-1"]
    assert [a["id"] for a in archives]==expected_ids and len(originals)==111
    expected={a["id"]:{} for a in archives}
    destinations=set()
    for row in originals:
        for kind,suffix,root in (("source",".lean",SOURCES),("object",".olean",OBJECTS),("trace",".trace",OUT/"original-trace-evidence")):
            p=row[kind]
            if p is None:
                assert kind=="trace"
                continue
            assert p["archive_id"] in expected and {"member","bytes","sha256"}<=set(p)
            relative(p["member"])
            dest=module_path(root,row["module"],suffix)
            assert dest not in destinations,"Duplicate selected destination"
            destinations.add(dest)
            group=expected[p["archive_id"]]
            assert p["member"] not in group,"Duplicate selected archive member"
            group[p["member"]]=(row["module"],kind,p,dest)
    assert [len(expected[a]) for a in expected_ids]==[220,2]
    assert len(destinations)==222 and all(r["trace"] is None for r in originals)
    WORK.mkdir(parents=True)
    transports=[];found_total=0
    for archive in archives:
        parts=[];part_records=[]
        for i,p in enumerate(archive["parts"]):
            assert p["index"]==i and p["offset"]==sum(len(x) for x in parts)
            data,route=acquire_part(p);parts.append(data)
            part_records.append({"pin":p,"route":route,"observed":pin(data)})
        raw=b"".join(parts);match(raw,archive,"whole original archive "+archive["id"])
        group=expected[archive["id"]];found=set();all_names=set()
        transport={"archive":archive,"parts":part_records,
          "observed":{"bytes":len(raw),"sha256":sha(raw)},
          "selected_member_count":len(group),"proof_processes":0}
        save("archive-transport-"+str(len(transports))+".json",{"status":"IDENTITY_PASSED",**transport})
        with tarfile.open(fileobj=io.BytesIO(raw),mode="r|gz") as tf:
            for member in tf:
                relative(member.name)
                assert member.name not in all_names;all_names.add(member.name)
                if member.name not in group:continue
                module,kind,p,dest=group[member.name]
                assert member.isfile() and member.size==p["bytes"]
                stream=tf.extractfile(member);assert stream is not None
                data=stream.read(p["bytes"]+1);match(data,p,module+" original "+kind)
                assert not dest.exists() and not dest.is_symlink()
                dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
                found.add(member.name)
        assert found==set(group),"Missing exact members from "+archive["id"]
        found_total+=len(found);transport["restored_member_count"]=len(found)
        transports.append(transport)
        save("archive-transport.json",{"status":"RESTORING" if len(transports)<2 else "passed",
          "archives":transports,"proof_processes":0,"restored_modules_requested":111,
          "restored_member_count":found_total,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    assert found_total==222
    return {"archives":archives,"transport_records":transports,"source_object_members":222,"retained_trace_members":0}

def restore():
    preflight();restored=restore_originals_from_two_archives()
    imports={}
    for r in originals:imports[r["module"]]=parser.imports(module_path(SOURCES,r["module"],".lean").read_text())
    for row in MANIFEST["targets"]:
        data=exact(row["source"]);dest=module_path(SOURCES,row["module"],".lean")
        assert not dest.exists();dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data);dest.chmod(0o444);imports[row["module"]]=row["imports"]
    assert imports==PLAN["dependency_closure"]["imports"],"Every restored and selected source import is exact"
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
    assert reached==set(imports) and len(reached)==117,"Exact minimal source closure"
    assert sum(1 for deps in imports.values() for d in deps if d.startswith("P196."))==184
    for r in originals:
        assert not any(d in TARGETS for d in imports[r["module"]]),"Original depends on pending source"
    save("selected-dependency-intake.json",{"status":"passed","selected_modules":[r["module"] for r in originals],
      "module_members":originals,"imports":imports,"toolchain_imports":sorted(external),
      "source_object_members":restored["source_object_members"],"retained_trace_members":restored["retained_trace_members"],
      "original111_base":MANIFEST["original111_base"],"original110_join":MANIFEST["original110_join"],
      "accepted_BitCut_projection":MANIFEST["accepted_BitCut_projection"],"archives":restored["archives"],
      "historical_qualifications":PLAN["historical_qualifications"],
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
