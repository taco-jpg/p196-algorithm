#!/usr/bin/env python3
"""Finish one corrected imported audit using an exact original stage-qualified object."""
from pathlib import Path
import ast,base64,hashlib,importlib.util,io,json,os,re,resource,shutil,signal
import subprocess,sys,tarfile,time,traceback,urllib.request
ROOT=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
ALLOWED={"propext","Classical.choice","Quot.sound"}
TOOLCHAIN="leanprover/lean4:v4.19.0"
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
assert MANIFEST["schema"]=="P196_C415_R3_GENERIC_AUDIT_ONLY_V1"
for p in MANIFEST["files"]:exact(p)
assert len({p["path"] for p in MANIFEST["files"]})==len(MANIFEST["files"])
PLAN=json.loads(exact(MANIFEST["input_plan"]))
assert PLAN["schema"]=="P196_C415_R3_GENERIC_CROSS_RUN_PLAN_V1"
assert PLAN["module"]=="P196.Direct196Nongrowth.COneNineThirteenSeventeenZeroExclusion"
assert PLAN["source"]["blob"]=="d944345faf3217206bb9e1d10cb2bd0809e43c41"
assert PLAN["audit"]["blob"]=="9e3b2df9aa31a214c4d51fbd736135de5178e8f6"
assert PLAN["object"]["blob"]=="2e0530cc411fb6b41533bd7e12175b6cd3b3daa0"
assert PLAN["source_compilations"]==PLAN["official_replay_invocations"]==0
assert PLAN["new_audit_invocations"]==1 and len(PLAN["project_provider_modules"])==103
assert PLAN["imports"]==["Lean","P196.Actual196FourteenSourceEighteenOneGrowingModes",
  "P196.Direct196Nongrowth.COneNineSixteenFirstBit","P196.Prefix10171.Branch1279.PhysicalTransport"]
MODULE=PLAN["module"];NAME=MODULE.split(".")[-1]
ENDPOINTS=PLAN["endpoints"]
assert ENDPOINTS==["Direct196Nongrowth.COneNineThirteenSeventeenZero.actual_sixteen_thirteen_seventeen_fifth_eight_impossible"]
WORK=OUT/"stage-qualified-work";SOURCES=WORK/"sources";OBJECTS=WORK/"objects";AUDITS=WORK/"audits"
SOURCE_FILE=module_path(SOURCES,MODULE,".lean");OBJECT_FILE=module_path(OBJECTS,MODULE,".olean")
AUDIT_FILE=AUDITS/("Audit_"+NAME+".lean");AUDIT_OBJECT=AUDITS/("Audit_"+NAME+".olean")
basis=MANIFEST["function_reuse"]["basis"]
core=exact(basis["research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/run_gate.py"]).decode()
for name in ("run","audit_axioms"):
    raw=function(core,name)
    match(raw.encode(),MANIFEST["function_reuse"]["functions"][name],name+" literal function")
    exec(compile(raw,"<literal-frozen-"+name+">","exec"),globals())
parserpin=basis["tools/lean_source.py"];exact(parserpin)
ps=importlib.util.spec_from_file_location("p196_exact_lean_source",ROOT/parserpin["path"])
parser=importlib.util.module_from_spec(ps);ps.loader.exec_module(parser)
def active_tree_unchanged():
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==SOURCE_COMMIT
    assert subprocess.check_output(["git","diff","--name-only",MANIFEST["base_commit"],"--","lean","tools"],cwd=ROOT,text=True).strip()==""
    for p in MANIFEST["files"]:exact(p)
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

def runtime():
    root=Path(os.environ["LEAN_SYSROOT"])
    for rel,key in (("bin/lean","compiler_sha256"),("lib/lean/libleanshared.so","libleanshared_sha256")):
        p=root/rel
        assert p.is_file() and sha(p.read_bytes())==MANIFEST["runtime"][key]
    return root

def original_evidence():
    projection=json.loads(exact(PLAN["stage_qualified_projection"]))
    assert projection["module"]==MODULE and projection["source_raw"]==exact(PLAN["source"]).decode()
    assert projection["failed_imported_audit"]==PLAN["original_failed_audit"]
    assert projection["object"]==PLAN["object"]
    assert projection["source_commit"]==PLAN["original_source_commit"]=="2e61529331d8097822bffd57c4d13a0cb4ea16c1"
    assert projection["evidence_commit"]==PLAN["original_evidence_commit"]=="fde69474171a9f5b6aa7a96549ddbc61cd1910ba"
    assert projection["run_id"]==PLAN["original_run_id"]=="52835170238"
    assert projection["attempt"]==PLAN["original_attempt"]=="1"
    assert projection["acceptance"] is None and projection["imports"]==PLAN["imports"]
    assert projection["corrected_audit"]==PLAN["audit"]
    assert projection["post_replay_same_object_check_reached"] is True
    assert projection["final_original_post_audit_check_reached"] is False
    assert projection["full_explicit_inputs"]==8 and projection["endpoints"]==ENDPOINTS
    index=json.loads(exact(PLAN["original_file_index"]))
    ledger=json.loads(exact(PLAN["original_scheduler"]))
    for record in (index,ledger):
        assert record["source_commit"]==PLAN["original_source_commit"]
        assert record["run_id"]==PLAN["original_run_id"] and record["attempt"]==PLAN["original_attempt"]
    assert ledger["global_integrity_confirmed"] is True
    states=[s for s in ledger["target_states"] if s["module"]==MODULE]
    assert len(states)==1 and states[0]==projection["original_state"]
    state=states[0]
    assert state["status"]=="FAILED" and state["complete_acceptance_available_for_import"] is False
    assert state["quarantine_status"]=="COMPLETE"
    assert len(state["quarantined_outputs"])==1
    q=state["quarantined_outputs"][0]
    assert q["quarantined_path"]==PLAN["object"]["member"]
    assert q["eligible_for_import"] is False and q["is_symlink"] is False
    assert q["bytes"]==PLAN["object"]["bytes"] and q["sha256"]==PLAN["object"]["sha256"]
    for kind,member in (("source",PLAN["source_member"]),("object",PLAN["object"]["member"])):
        actual=index["files"][member]
        assert all(actual[k]==PLAN[kind][k] for k in ("blob","bytes","sha256"))
    assert not any(n.endswith(MODULE.replace(".","/")+".trace") for n in index["files"])
    stages={}
    for prefix in ("compile-","official-replay-","imported-type-audit-"):
        expected=PLAN["original_stage_receipts"][prefix]
        r=json.loads(exact(expected["receipt"]));log=exact(expected["log"])
        assert r==projection["original_stage_receipts"][prefix]["record"]
        assert r["log_bytes"]==len(log) and r["log_sha256"]==sha(log)
        assert r["wall_seconds_limit"]==1200 and r["address_space_bytes"]==8589934592 and r["stack_bytes"]==67108864
        assert r["cpu_affinity"]==[0]
        assert r["status"]==("failed" if prefix=="imported-type-audit-" else "passed")
        assert r["returncode"]==(1 if prefix=="imported-type-audit-" else 0) and not r.get("timeout",False)
        if prefix!="official-replay-":
            assert all(x in r["command"] for x in ("-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"))
        else:assert r["command"][-1]==MODULE
        stages[prefix]={"receipt":expected["receipt"],"log":expected["log"],"record":r}
    post=json.loads(exact(PLAN["original_import_postcheck"]))
    assert post["status"]=="passed" and post["selected_original_count"]==130
    assert post["accepted_dependency_rebuilds"]==post["accepted_dependency_replays"]==0
    checker=json.loads(exact(PLAN["original_checker_identity"]))
    assert checker["source_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert checker["executable_sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert checker["toolchain"]==TOOLCHAIN
    inv=json.loads(exact(PLAN["audit_inverse"]))
    old=exact(PLAN["original_failed_audit"]).decode();new=exact(PLAN["audit"]).decode()
    assert inv["full_source_raw"]==exact(PLAN["source"]).decode()
    assert inv["original_audit_raw"]==old and inv["selected_audit_raw"]==new
    assert inv["source"]==PLAN["source"] and len(inv["edits"])==1
    assert old.count("wordPrefix")==1
    assert inv["edits"]==[{"offset":old.index("wordPrefix"),"before":"wordPrefix","after":"SevenColumnProjection.wordPrefix"}]
    value=old
    for e in inv["edits"]:
        offset=e["offset"];before=e["before"];after=e["after"]
        assert value[offset:offset+len(before)]==before
        value=value[:offset]+after+value[offset+len(before):]
    assert value==new
    for e in reversed(inv["edits"]):
        offset=e["offset"];before=e["before"];after=e["after"]
        assert value[offset:offset+len(after)]==after
        value=value[:offset]+before+value[offset+len(after):]
    assert value==old
    assert parser.imports(exact(PLAN["source"]).decode())==PLAN["imports"]
    assert parser.imports(new)==[MODULE]
    exact(PLAN["audit_author"])
    peer=json.loads(exact(PLAN["audit_peer"]))
    assert peer["status"]=="PASS_SOURCE_AND_AUDIT_DELTA_ONLY_NATIVE_NOT_RUN"
    reviewed=[r for r in peer["selected"] if r["id"]=="base_audit"]
    assert len(reviewed)==1 and reviewed[0]["source"]==PLAN["source"]
    assert reviewed[0]["original_audit"]["pin"]==PLAN["original_failed_audit"]
    assert reviewed[0]["selected_audit"]["pin"]==PLAN["audit"]
    assert reviewed[0]["endpoints"]==ENDPOINTS and reviewed[0]["full_counts"]==[8]
    return {"original_stages":stages,"original_checker":checker,"original_state":state,
      "source_commit":PLAN["original_source_commit"],"evidence_commit":PLAN["original_evidence_commit"],
      "run_id":PLAN["original_run_id"],"attempt":PLAN["original_attempt"],
      "same_object_post_replay_check_reached":True,"final_original_post_audit_check_reached":False,
      "complete_original_acceptance":False}

def validate_restoration_context():
    context=json.loads(exact(PLAN["source_context"]))
    owner=json.loads(exact(PLAN["provider_projection"]))
    index=json.loads(exact(PLAN["original_file_index"]))
    assert context["schema"]=="P196_C415_R3_GENERIC_AUDIT_ONLY_EXACT104_CONTEXT_V1"
    assert context["module"]==MODULE and context["original_projection"]==PLAN["provider_projection"]
    assert context["stage_qualified_projection"]==PLAN["stage_qualified_projection"]
    assert context["archive"]==owner["archive"]==PLAN["archive"]
    assert context["counts"]=={"project_nodes":104,"original_providers":103,
      "stage_qualified_targets":1,"project_edges":170,"selected_source_object_members":208}
    order=context["original_order"];rows=context["original_rows"];nodes=context["original_nodes"]
    selectors=context["original_selectors"]
    assert order==PLAN["project_provider_modules"] and len(order)==len(set(order))==103
    assert len(rows)==len(nodes)==len(selectors)==103 and MODULE not in order
    assert len(owner["module_members"])==132 and len(owner["historical_original130_nodes"])==130
    assert owner["archive"]["source_commit"]==PLAN["original_source_commit"]
    assert owner["archive"]["evidence_commit"]==PLAN["original_evidence_commit"]
    assert owner["archive"]["run_id"]==PLAN["original_run_id"] and owner["archive"]["attempt"]==PLAN["original_attempt"]
    seen=set();members=set();edges=[];standard=[]
    for module,row,node,selector in zip(order,rows,nodes,selectors):
        assert row["module"]==node["module"]==selector["module"]==module
        assert row==owner["module_members"][selector["projection_member_index"]]
        assert node==owner["historical_original130_nodes"][selector["historical_node_index"]]
        assert node["imports"]==owner["imports"][module]
        if "trace" in row:assert row["trace"] is None
        if "trace" in node:assert node["trace"] is None
        for kind,folder,suffix in (("source","sources",".lean"),("object","objects",".olean")):
            identity=row[kind]
            assert identity["archive_id"]==PLAN["archive"]["id"]
            expected="target-work/"+folder+"/"+module.replace(".","/")+suffix
            assert identity["member"]==expected and expected not in members
            relative(expected);members.add(expected)
            assert all(identity[k]==node[kind][k] for k in ("blob","bytes","sha256"))
            assert all(identity[k]==index["files"][expected][k] for k in ("blob","bytes","sha256"))
        for imported in node["imports"]:
            if imported.startswith("P196."):
                assert imported in seen,(module,imported,"not an earlier original")
                edges.append([module,imported])
            else:
                assert imported in ("Lean","Std"),imported
                standard.append([module,imported])
        seen.add(module)
    target=context["target_source_node_literal"]
    assert target["module"]==MODULE and target["source"]==PLAN["source"]
    assert target["audit"]==PLAN["original_failed_audit"] and target["object"] is None
    assert target["complete_source_raw"]==exact(PLAN["source"]).decode()
    assert target["complete_audit_raw"]==exact(PLAN["original_failed_audit"]).decode()
    assert target["imports"]==PLAN["imports"]==parser.imports(target["complete_source_raw"])
    for imported in target["imports"]:
        if imported.startswith("P196."):
            assert imported in seen
            edges.append([MODULE,imported])
        else:
            assert imported=="Lean"
            standard.append([MODULE,imported])
    assert edges==context["project_edges"] and len(edges)==170
    assert standard==context["standard_import_edges"]
    assert context["topological_order"]==order+[MODULE]
    by_module={node["module"]:node for node in nodes+[target]}
    reached=set()
    def visit(module):
        if module in reached:return
        reached.add(module)
        for imported in by_module[module]["imports"]:
            if imported.startswith("P196."):visit(imported)
    visit(MODULE)
    assert reached==set(order+[MODULE]),"Exact minimal dependency closure"
    assert not any(n["module"]==MODULE for n in owner["module_members"])
    return context

def preflight():
    active_tree_unchanged();selftest()
    evidence=original_evidence();validate_restoration_context()
    assert MANIFEST["scope"]=={"target_modules":1,"theorem_endpoints":1,"full_explicit_inputs":8,
      "project_providers":103,"new_audit_invocations":1,"source_compilations":0,"official_replay_invocations":0}
    assert PLAN["archive"]["id"]==PLAN["object"]["archive_id"]
    assert PLAN["archive"]["source_commit"]==PLAN["original_source_commit"]
    assert len(PLAN["archive"]["parts"])==9
    offset=0
    for i,p in enumerate(PLAN["archive"]["parts"]):
        relative(p["path"])
        assert p["index"]==i and p["offset"]==offset and 0<p["bytes"]<=4194304
        offset+=p["bytes"]
    assert offset==PLAN["archive"]["bytes"]==36609958
    save("preflight.json",{"status":"passed","scope":MANIFEST["scope"],"original_evidence":evidence,
      "source_compilations":0,"official_replay_invocations":0,"proof_processes":0,
      "qualification":"Original compile/replay are reused with their actual original run identity; this is not a same-attempt three-stage claim."})

def restored_integrity():
    context=validate_restoration_context()
    expected_sources=set();expected_objects=set();observed={}
    records=context["original_rows"]+[{"module":MODULE,"source":PLAN["source"],"object":PLAN["object"]}]
    imports={n["module"]:n["imports"] for n in context["original_nodes"]}
    imports[MODULE]=PLAN["imports"]
    for row in records:
        module=row["module"];seen={}
        for kind,root,suffix,expected in (("source",SOURCES,".lean",expected_sources),("object",OBJECTS,".olean",expected_objects)):
            path=module_path(root,module,suffix)
            assert path.is_file() and not path.is_symlink(),str(path)
            raw=match(path.read_bytes(),row[kind],module+" "+kind)
            expected.add(path);seen[kind]=pin(raw)
            if kind=="source":assert parser.imports(raw.decode())==imports[module],module
        observed[module]=seen
    assert set(SOURCES.rglob("*.lean"))==expected_sources and len(expected_sources)==104
    assert set(OBJECTS.rglob("*.olean"))==expected_objects and len(expected_objects)==104
    assert not any(p.is_symlink() for p in WORK.rglob("*"))
    assert not list(WORK.rglob("*.trace"))
    return {"source":pin(SOURCE_FILE.read_bytes()),"object":pin(OBJECT_FILE.read_bytes()),
      "project_provider_modules":PLAN["project_provider_modules"],"original_provider_count":103,
      "all_restored_modules":observed,"source_compilations":0,"official_replay_invocations":0}

def restore():
    preflight()
    context=validate_restoration_context()
    assert not WORK.exists() and not WORK.is_symlink(),"Fresh audit-only workspace required"
    WORK.mkdir()
    archive=PLAN["archive"];chunks=[];transport=[]
    for p in archive["parts"]:
        data,route=acquire_part(p);chunks.append(data)
        transport.append({"pin":p,"route":route,"observed":pin(data)})
    data=b"".join(chunks);match(data,archive,"whole original C414 archive")
    save("archive-transport.json",{"status":"IDENTITY_PASSED","archive":archive,
      "parts":transport,"observed":{"bytes":len(data),"sha256":sha(data)},"proof_processes":0})
    expected={PLAN["source_member"]:(SOURCE_FILE,PLAN["source"]),PLAN["object"]["member"]:(OBJECT_FILE,PLAN["object"])}
    for row in context["original_rows"]:
        for kind,root,suffix in (("source",SOURCES,".lean"),("object",OBJECTS,".olean")):
            member=row[kind]["member"]
            assert member not in expected
            expected[member]=(module_path(root,row["module"],suffix),row[kind])
    assert len(expected)==208 and len({str(destination) for destination,p in expected.values()})==208
    found=set();seen=set()
    with tarfile.open(fileobj=io.BytesIO(data),mode="r|gz") as tf:
        for member in tf:
            relative(member.name)
            assert member.name not in seen;seen.add(member.name)
            if member.name not in expected:continue
            destination,p=expected[member.name]
            assert member.isfile() and member.size==p["bytes"]
            stream=tf.extractfile(member);assert stream is not None
            payload=stream.read(p["bytes"]+1);match(payload,p,member.name)
            assert not destination.exists() and not destination.is_symlink()
            destination.parent.mkdir(parents=True,exist_ok=True)
            destination.write_bytes(payload);destination.chmod(0o444);found.add(member.name)
    assert found==set(expected)
    AUDITS.mkdir()
    AUDIT_FILE.write_bytes(exact(PLAN["audit"]));AUDIT_FILE.chmod(0o444)
    observed=restored_integrity()
    save("stage-qualified-restoration.json",{"status":"passed","archive":archive,
      "selected_members":sorted(found),"observed":observed,"original_object_eligible_for_import":False,
      "restored_original_provider_count":103,"new_complete_acceptance":False,
      "source_compilations":0,"official_replay_invocations":0,
      "qualification":"The original dependency objects are restored unchanged; the quarantined target object is restored solely for its separately reviewed corrected audit."})

def audit():
    active_tree_unchanged();evidence=original_evidence();before=restored_integrity();root=runtime()
    assert not (OUT/"acceptance.json").exists()
    assert not list(OUT.glob("imported-type-audit-*.json")),"Only one new audit invocation"
    match(AUDIT_FILE.read_bytes(),PLAN["audit"],"corrected audit")
    env=dict(os.environ);env["PATH"]=str(root/"bin")+os.pathsep+env.get("PATH","")
    env["LEAN_PATH"]=str(OBJECTS);env["LEAN_NUM_THREADS"]="1";env.pop("LEAN_SRC_PATH",None)
    save("audit-preconditions.json",{"status":"passed","before":before,"original_evidence":evidence,
      "source":PLAN["source"],"audit":PLAN["audit"],"original_object":PLAN["object"],
      "source_compilations":0,"official_replay_invocations":0,"new_audit_invocations":1})
    try:
        log=run("imported-type-audit-"+NAME,[str(root/"bin/lean"),"-j1","-s65536",
          "-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false",
          "--root="+str(AUDITS),"-o",str(AUDIT_OBJECT),str(AUDIT_FILE)],cwd=SOURCES,environment=env)
        axioms=audit_axioms(log,ENDPOINTS)
    finally:
        after=restored_integrity();runtime()
        match(AUDIT_FILE.read_bytes(),PLAN["audit"],"audit after invocation")
        assert before==after
        save("audit-object-integrity.json",{"status":"passed","before":before,"after":after,
          "same_original_object_preserved":True,"source_compilations":0,"official_replay_invocations":0})
    assert AUDIT_OBJECT.is_file() and not AUDIT_OBJECT.is_symlink()
    receipts={}
    for suffix in (".json",".log"):
        path=OUT/("imported-type-audit-"+NAME+suffix);receipts[path.name]=pin(path.read_bytes())
    result={"schema":"P196_AUDIT_ONLY_EXPLICIT_CROSS_RUN_COMPLETION_V1","status":"passed",
      "verification_scope":"AUDIT_ONLY_CROSS_RUN_COMPLETION","source_commit":SOURCE_COMMIT,
      "run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
      "module":MODULE,"source":PLAN["source"],"object":pin(OBJECT_FILE.read_bytes()),
      "imported_audit_source":PLAN["audit"],"audit_object":pin(AUDIT_OBJECT.read_bytes()),
      "endpoints":ENDPOINTS,"endpoint_count":1,"full_explicit_inputs":8,"observed_axioms":axioms,
      "original_provider_projection":PLAN["provider_projection"],"source_context":PLAN["source_context"],
      "restored_original_provider_count":103,
      "original_proof_stage_evidence":evidence,"original_object":PLAN["object"],
      "original_stage_qualification":"Original post-replay object match was reached; original failed audit did not reach its final equality check or complete acceptance. The exact published quarantined object is preserved before and after this corrected audit.",
      "actual_new_stage_receipts":receipts,"same_original_object_preserved":True,
      "source_compilations":0,"official_replay_invocations":0,"new_audit_invocations":1,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
      "target_lake_trace":None,"canonical_verifier_invoked":False,"canonical_accepted_module_key":None,
      "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED","p196":"UNRESOLVED"}
    save("acceptance-"+NAME+".json",result);save("acceptance.json",result)

def collect():
    try:
        active_tree_unchanged()
        if (OUT/"stage-qualified-restoration.json").exists():
            observed=restored_integrity()
            if os.environ.get("LEAN_SYSROOT"):runtime()
            save("import-postcheck.json",{"status":"passed","restored_stage_qualified_modules":1,"restored_original_provider_count":103,
              "observed":observed,"source_compilations":0,"official_replay_invocations":0,
              "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    except BaseException as exc:
        save("import-postcheck.json",{"status":"failed","error":repr(exc)})
        for p in OUT.glob("acceptance*.json"):p.rename(p.with_name(p.stem+"-invalidated.json"))
        raise
    controls=OUT/"actual-controls";controls.mkdir(exist_ok=True)
    for name in ("run_gate.py","persist.py","gate_manifest.json","dependency-carriers.json","target-registry.json","source-context.json"):
        shutil.copyfile(HERE/name,controls/name)
    for name in ("run","audit_axioms"):(controls/(name+".py.txt")).write_bytes(function(core,name).encode())
    for key,label in (("source",NAME+".lean"),("audit",NAME+"Audit.lean"),("original_failed_audit",NAME+"OriginalFailedAudit.lean")):
        (controls/label).write_bytes(exact(PLAN[key]))
    for prefix,record in PLAN["original_stage_receipts"].items():
        for kind in ("receipt","log"):
            p=record[kind];(controls/("original-"+Path(p["path"]).name)).write_bytes(exact(p))
    index={}
    for p in sorted(OUT.rglob("*")):
        assert not p.is_symlink()
        if p.is_file() and p.name!="FILE_INDEX.json":index[p.relative_to(OUT).as_posix()]=pin(p.read_bytes())
    save("FILE_INDEX.json",{"status":"ACTUAL_OUTPUT_IDENTITIES","files":index,
      "source_commit":SOURCE_COMMIT,"run_id":os.environ["GITHUB_RUN_ID"],
      "attempt":os.environ["GITHUB_RUN_ATTEMPT"],"p196":"UNRESOLVED"})

if __name__=="__main__":
    assert __debug__
    assert len(sys.argv)==2 and sys.argv[1] in {"preflight","restore","audit","collect"}
    try:globals()[sys.argv[1]]()
    except BaseException as exc:
        save("failure-"+sys.argv[1]+".json",{"status":"failed","stage":sys.argv[1],
          "type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc()})
        raise
