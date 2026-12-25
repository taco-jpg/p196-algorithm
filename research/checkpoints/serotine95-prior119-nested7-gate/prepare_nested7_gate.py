#!/usr/bin/env python3
"""Excluded preparation: three consumer modules, seven endpoints, standalone acceptance."""
from pathlib import Path, PurePosixPath
import base64, hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-nested7-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-nested7-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"INTAKE.json"
CLOSURE=HERE/"StrongEntry_minimal_closure.json"
SOURCE_PACKET="research/checkpoints/serotine95-prior119-nested7-gate"
BRANCH="research/serotine95-mixed-prefix-20261224"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
EXPECTED_MODULES=[
 "P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorClockMatrix",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineHundredIsolation",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineNestedClockMatrix"
]
EXPECTED_ENDPOINTS=[
 "P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorClockMatrix.three_step_head117_clock_matrix",
 "P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorClockMatrix.canonical_head117_clock_matrix",
 "P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorClockMatrix.actual196_head117_prior_clock_matrix",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineHundredIsolation.actual196_prior119_hundred_isolated",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineHundredIsolation.complete119_first_hit_isolated_prior_classification",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineNestedClockMatrix.actual196_prior119_hundred_nested_matrix",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineNestedClockMatrix.complete119_first_hit_nested_prior_matrix"
]
EXTRA_IMPORTS=[
 "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix",
 "P196.Actual196NongrowthAdjacency.OuterElevenSupport",
 "P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport",
 "P196.Actual196NongrowthAdjacency.OuterElevenAutomaticHistory",
 "P196.Actual196NongrowthAdjacency.OuterElevenNinePriorClocks",
 "P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical",
 "P196.Direct196Nongrowth.OuterElevenNinePriorFirstHit",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineSecondCorrelations",
 "P196.Actual196NongrowthAdjacency.OuterElevenSixteenAncestry",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineActualSecondCorrelations",
 "P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth"
]
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="29dc455c8341313f3fa80a3c5bfc40e99d1fb993b656ca0883991663d933ca87"
PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
CONTROL_PATHS=("tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
 "lean/lakefile.toml","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda:stream.read(1024*1024),b""): h.update(block)
    return h.hexdigest()

def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args])

def is_hex(value,length):
    return isinstance(value,str) and re.fullmatch("[0-9a-f]{"+str(length)+"}",value) is not None

def relative(value):
    assert isinstance(value,str) and value
    path=PurePosixPath(value)
    assert not path.is_absolute() and ".." not in path.parts and "\\" not in value
    return Path(*path.parts)

def put(path,data):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==data, "refusing to replace prior evidence: "+str(path)
    else:
        path.write_bytes(data)

def record(name,value):
    put(EVIDENCE/relative(name),(json.dumps(value,indent=2,sort_keys=True)+"\n").encode())

def check(path,pin,size=None):
    path=Path(path)
    assert path.is_file() and not path.is_symlink()
    if size is not None: assert path.stat().st_size==size,str(path)
    assert digest(path)==pin,str(path)

def file_binding(path):
    return {"bytes":Path(path).stat().st_size,"sha256":digest(path)}

def module_path(module,suffix):
    assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*",module)
    return Path(*module.split(".")).with_suffix(suffix)

def contains_node(value,wanted):
    if value==wanted: return True
    if isinstance(value,dict): return any(contains_node(v,wanted) for v in value.values())
    if isinstance(value,list): return any(contains_node(v,wanted) for v in value)
    return False

def load_scope(armed=True):
    scope=json.loads(SCOPE.read_text())
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert [len(t["endpoints"]) for t in scope["targets"]]==[3,2,2]
    assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==7
    assert scope["old_module_count"]==197
    assert scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert scope["status"]=="FROZEN", "BLOCKED: original consumer8 acceptance and source/control review are pending"
        assert scope["source_api_review"]=="PASS_PENDING_NATIVE"
        assert is_hex(scope["activation_base"],40) and is_hex(scope["source_commit"],40)
        previous=scope["preceding_gate"]
        assert isinstance(previous["completed_run_id"],int) and previous["completed_run_id"]>0
        assert is_hex(previous["source_commit"],40) and is_hex(previous["evidence_commit"],40)
        assert is_hex(previous["evidence_sha256"],64)
        relative(previous["evidence_path"])
        for target in scope["targets"]:
            review=target["source_api_review_receipt"]
            assert isinstance(review,dict) and review["status"]=="PASS_PENDING_NATIVE"
            assert is_hex(review["commit"],40) and is_hex(review["sha256"],64)
            relative(review["path"])
        extension_module().require_ready(sys.modules[__name__],scope)
    return scope

def preflight():
    scope=load_scope()
    assert os.environ.get("GITHUB_ACTIONS")=="true"
    assert os.environ.get("GITHUB_REPOSITORY")=="taco-jpg/p196-algorithm"
    assert os.environ.get("GITHUB_EVENT_NAME")=="push"
    assert os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH
    assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
    assert os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()
    assert "LEAN4CHECKER" not in os.environ
    previous=scope["preceding_gate"]
    commits={scope["source_commit"],scope["activation_base"],previous["evidence_commit"]}
    for target in scope["targets"]:
        commits.update((target["source_origin_commit"],target["audit_origin_commit"],target["source_api_review_receipt"]["commit"]))
    for commit in commits:
        exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
            stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
        if not exists:
            subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)
    base=scope["activation_base"]
    assert git("merge-base","--is-ancestor",base,"HEAD")==b""
    assert git("merge-base","--is-ancestor",previous["evidence_commit"],base)==b""
    evidence=git("show",previous["evidence_commit"]+":"+previous["evidence_path"])
    assert sha(evidence)==previous["evidence_sha256"]
    put(EVIDENCE/"preceding-gate-evidence-original",evidence)
    assert git("diff","--exit-code",base,"--","lean","tools")==b""
    assert git("ls-files","--others","--exclude-standard","--","lean","tools")==b""
    for path in CONTROL_PATHS:
        assert git("show",base+":"+path)==(ROOT/path).read_bytes()
    check(ROOT/"tools/verify.py",VERIFIER_SHA)
    check(CLOSURE,CLOSURE_SHA,657655)
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    allowed_workflows={"research-serotine95-nested7.yml","research-serotine95-metadata.yml"}
    assert all(p.name in allowed_workflows for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    workflow=ROOT/".github/workflows/research-serotine95-nested7.yml"
    assert workflow.read_bytes()==(HERE/"research-serotine95-nested7.yml.txt").read_bytes()
    paths=git("diff","--name-only",base,"HEAD").decode().splitlines()
    prefix=str(HERE.relative_to(ROOT))+"/"
    assert all(p.startswith(prefix) or p.startswith(SOURCE_PACKET+"/") or
               p==".github/workflows/research-serotine95-nested7.yml" for p in paths)
    for target in scope["targets"]:
        for role in ("source","audit"):
            path=ROOT/relative(target[role+"_path"])
            check(path,target[role+"_sha256"],target[role+"_bytes"])
            origin=target[role+"_origin_commit"]+":"+target[role+"_origin_path"]
            assert git("rev-parse",origin).decode().strip()==target[role+"_git_blob"]
            assert git("show",origin)==path.read_bytes()
        review=target["source_api_review_receipt"]
        review_raw=git("show",review["commit"]+":"+review["path"])
        assert sha(review_raw)==review["sha256"]
        put(EVIDENCE/"original-source-reviews"/(target["module"]+".json"),review_raw)
        for extra in target.get("additional_source_api_reviews",[]):
            assert extra["commit"] == review["commit"]
            assert re.fullmatch(r"[A-Za-z0-9_-]+",extra["label"])
            relative(extra["path"])
            extra_raw=git("show",extra["commit"]+":"+extra["path"])
            assert sha(extra_raw)==extra["sha256"]
            put(EVIDENCE/"original-source-reviews"/(target["module"]+"-"+extra["label"]+".json"),extra_raw)
        body=(ROOT/target["source_path"]).read_text()
        imports=[s.strip()[7:] for s in body.splitlines() if s.strip().startswith("import ")]
        assert imports==target["imports"]
        audit=(ROOT/target["audit_path"]).read_text()
        assert len(re.findall(r"(?m)^example\b",audit))==len(target["endpoints"])
        assert len(re.findall(r"(?m)^#print axioms ",audit))==len(target["endpoints"])
    for name in ("scope.json","INTAKE.json","StrongEntry_minimal_closure.json",
                 "StrongEntry_intake_review.json","original_provider.py","prepare_nested7_gate.py",
                 "research-serotine95-nested7.yml.txt","original003-export-index.json",
                 "original92_SHA256SUMS.json","EXTENSIONS.json","restore_nested7_dependencies.py","NEXT_IMPORTS.json",
                 "ORIGINAL_193_SCOPE.json","original_consumer8_dependencies.py",
                 "original-support92-SHA256SUMS.json","original-automatic95-artifact-bindings.json"):
        put(EVIDENCE/"controls"/name,(HERE/name).read_bytes())
    record("preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "base":base,"scope_sha256":digest(SCOPE),"intake_sha256":digest(INTAKE),
        "closure_sha256":digest(CLOSURE),"canonical_verifier_sha256":digest(ROOT/"tools/verify.py"),
        "mode":"standalone","canonical_verifier_invoked":False,"changed_paths":paths,
        "new_modules":EXPECTED_MODULES,"new_endpoints":EXPECTED_ENDPOINTS})
    return scope

def extension_module():
    spec=importlib.util.spec_from_file_location("r95_nested7_intake",HERE/"restore_nested7_dependencies.py")
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def provider_module():
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    spec=importlib.util.spec_from_file_location("r11_original_provider",HERE/"original_provider.py")
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def original_strong_archive(closure,intake):
    spec=intake["strong_context"]
    archive=HERE/"original-strong003-accepted.zip"
    check(archive,spec["original_archive_sha256"],spec["original_archive_bytes"])
    assert git("rev-parse","HEAD:"+str(archive.relative_to(ROOT))).decode().strip()==spec["original_archive_git_blob"]
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        assert len(names)==len(set(names))==52
        assert z.testzip() is None
        bodies={}
        for info in z.infolist():
            relative(info.filename)
            assert not info.is_dir()
            bodies[info.filename]=z.read(info)
    assert bodies["export-index.json"]==(HERE/"original003-export-index.json").read_bytes()
    index=json.loads(bodies["export-index.json"])
    assert len(index)==47 and set(index)<=set(bodies)
    for name,pin in index.items():
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    review=json.loads((HERE/"StrongEntry_intake_review.json").read_text())
    original_name="original/short-bundle-003-manifest.json.txt"
    assert sha(bodies[original_name])==review["bindings"]["original_manifest_sha256"]
    original=json.loads(bodies[original_name])
    assert len(original["dependencies"])==184
    original_deps={item["module"]:item for item in original["dependencies"]}
    assert set(original_deps)-set(closure["project_order"])=={"P196.Direct196Nongrowth.IncomingFourControl"}
    for item in closure["inherited"]:
        old=original_deps[item["module"]]
        for field in ("module","source_sha256","source_bytes","object_sha256","object_bytes","imports","acceptance_record_sha256"):
            assert item[field]==old[field],item["module"]+" "+field
    result=json.loads(bodies["attempt/bundle-result.json"])
    assert result["status"]=="PASSED_ALL_TARGETS" and result["failure"] is None
    assert result["native_process_count"]==11
    audit=review["imported_audit"]
    for member,field in (("receipt_member","receipt_sha256"),("validation_member","validation_sha256"),
                         ("source_member","source_sha256"),("log_member","log_sha256")):
        assert sha(bodies[audit[member]])==audit[field]
    receipt=json.loads(bodies[audit["receipt_member"]])
    validation=json.loads(bodies[audit["validation_member"]])
    assert receipt["process_exit_code"]==0 and receipt["timed_out"] is False
    assert receipt["warning_seen"] is False and "-DwarningAsError=true" in receipt["command"]
    assert validation["status"]=="PASSED" and validation["errors"]==[]
    assert len(validation["requested_endpoints"])==28
    assert validation["observed_axioms"]==result["imported_endpoint_axioms"]
    assert all(set(v)<=ALLOWED for v in validation["observed_axioms"].values())
    for item in closure["accepted003_targets"]:
        module=item["module"]
        assert item["trace_sha256"] is None
        assert not any(name.endswith(module.replace(".","/")+".trace") for name in bodies)
        for role in ("source","object"):
            body=bodies[item[role+"_archive_member"]]
            assert len(body)==item[role+"_bytes"] and sha(body)==item[role+"_sha256"]
        compile_bytes=bodies[item["compile_receipt_member"]]
        replay_bytes=bodies[item["replay_receipt_member"]]
        assert sha(compile_bytes)==item["compile_receipt_sha256"]
        assert sha(replay_bytes)==item["replay_receipt_sha256"]
        compile_rec=json.loads(compile_bytes);replay_rec=json.loads(replay_bytes)
        for stage in (compile_rec,replay_rec):
            assert stage["status"]=="PASSED" and stage["process_exit_code"]==0
            assert stage["modules"]==[module]
            assert stage["timed_out"] is False and stage["unreaped_process"] is False
            assert stage["warning_seen"] is False and stage["integrity_error"] is None
            assert stage["source_hashes_before"][module]==stage["source_hashes_after"][module]==item["source_sha256"]
            assert stage["object_hashes_after"][module]==item["object_sha256"]
        assert "-DwarningAsError=true" in compile_rec["command"]
        assert replay_rec["object_hashes_before"][module]==item["object_sha256"]
        assert replay_rec["command"][-2:]==["-v",module]
        assert validation["object_hashes"][module]==result["produced_objects"][module]==item["object_sha256"]
        for endpoint in item["endpoints"]:
            assert validation["observed_axioms"][endpoint]==item["endpoint_axioms"][endpoint]
    put(EVIDENCE/"original-inputs"/archive.name,archive.read_bytes())
    for name,data in bodies.items():
        if not name.startswith("attempt/produced-objects/"):
            put(EVIDENCE/"original003"/relative(name),data)
    record("original003-verified-intake.json",{
        "status":"REUSED_ORIGINAL_STANDALONE_ACCEPTANCE","original_source_commit":spec["original_source_commit"],
        "original_run_id":spec["original_run_id"],"archive_sha256":digest(archive),
        "archive_members":52,"original_index_members_checked":47,"selected_old_modules":2,
        "new_compilations":0,"new_replays":0,"retained_lake_trace":False,
        "old_audit_kind":"Original imported named-endpoint axiom audit; not an expanded-type audit."})
    return bodies

def original_prefix(closure,intake):
    spec=intake["prefix"]
    archive=HERE/"original92-actual-evidence.tar.gz"
    check(archive,spec["archive_sha256"],spec["archive_bytes"])
    assert git("rev-parse","HEAD:"+str(archive.relative_to(ROOT))).decode().strip()==spec["archive_git_blob"]
    pins=json.loads((HERE/"original92_SHA256SUMS.json").read_text())
    bodies={}
    with tarfile.open(archive,"r:gz") as tar:
        names=tar.getnames()
        assert len(names)==len(set(names))
        for name,pin in pins.items():
            relative(name)
            member=tar.getmember(name)
            assert member.isfile()
            data=tar.extractfile(member).read()
            assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
            bodies[name]=data
    accepted=json.loads(bodies["acceptance.json"])
    dep=json.loads(bodies["dependency-acceptance.json"])
    report=json.loads(bodies["verification.json"])
    assert accepted["status"]=="passed" and report["status"]=="passed"
    assert accepted["source_commit"]==report["source_commit"]==spec["source_commit"]
    assert report["toolchain"]=="leanprover/lean4:v4.19.0"
    assert dep["status"]=="freshly-checked-regeneration"
    assert dep["new_mathematical_credit"]==0 and dep["ledger_manually_changed"] is False
    assert accepted["prefix_key"]==dep["prefix_key"]==spec["original_accepted_key"]
    assert accepted["foundation_key"]==intake["shared_foundation"]["original_accepted_key"]
    assert all(set(v)<=ALLOWED for v in dep["observed_axioms"].values())
    for suffix,role in ((".lean","source"),(".olean","object")):
        tail=module_path(FOUNDATION,suffix)
        name="actual-files/lean/"+str(tail) if suffix==".lean" else "actual-files/lean/.lake/build/lib/lean/"+str(tail)
        assert bodies[name]==(CONTEXT/tail).read_bytes(), "Foundation object variants cannot be mixed"
        assert sha(bodies[name])==intake["shared_foundation"][role+"_sha256"]
    foundation_trace=bodies["actual-files/lean/.lake/build/lib/lean/"+str(module_path(FOUNDATION,".trace"))]
    assert sha(foundation_trace)==intake["shared_foundation"]["trace_sha256"]
    assert sha(b"leanprover/lean4:v4.19.0"+(CONTEXT/module_path(FOUNDATION,".olean")).read_bytes()+foundation_trace)==intake["shared_foundation"]["original_accepted_key"]
    for suffix,role in ((".lean","source"),(".olean","object")):
        tail=module_path(PREFIX,suffix)
        name="actual-files/lean/"+str(tail) if suffix==".lean" else "actual-files/lean/.lake/build/lib/lean/"+str(tail)
        data=bodies[name]
        assert len(data)==spec[role+"_bytes"] and sha(data)==spec[role+"_sha256"]
        put(CONTEXT/tail,data);(CONTEXT/tail).chmod(0o444)
    trace=bodies["actual-files/lean/.lake/build/lib/lean/"+str(module_path(PREFIX,".trace"))]
    assert sha(trace)==spec["trace_sha256"]
    assert sha(b"leanprover/lean4:v4.19.0"+(CONTEXT/module_path(PREFIX,".olean")).read_bytes()+trace)==spec["original_accepted_key"]
    put(EVIDENCE/"original-inputs"/archive.name,archive.read_bytes())
    put(EVIDENCE/"original92"/"PrefixObstruction.original.trace",trace)
    for name in ("verification.json","acceptance.json","dependency-acceptance.json",
                 "prefix-object-recovery-official-replay.json","prefix-object-recovery-imported-audit.json",
                 "official-checker-identity.json"):
        put(EVIDENCE/"original92"/name,bodies[name])
    record("prefix-context-compatibility.json",{
        "status":"EXACT_ORIGINAL_SOURCE_OBJECT_FOUNDATION_MATCH",
        "foundation_source_sha256":intake["shared_foundation"]["source_sha256"],
        "foundation_object_sha256":intake["shared_foundation"]["object_sha256"],
        "prefix_source_sha256":spec["source_sha256"],"prefix_object_sha256":spec["object_sha256"],
        "prefix_original_replay_key":spec["original_accepted_key"],
        "new_compilations":0,"new_replays":0,"ledger_written":False})

def prepare():
    scope=preflight()
    closure=json.loads(CLOSURE.read_text())
    intake=json.loads(INTAKE.read_text())
    assert closure["project_module_count"]==185 and len(closure["inherited"])==183
    assert len(closure["accepted003_targets"])==2
    old={x["module"]:x for x in closure["inherited"]+closure["accepted003_targets"]}
    assert len(old)==185 and set(old)==set(closure["project_order"])
    assert PREFIX not in old
    known=set(old)|{PREFIX}|set(EXPECTED_MODULES)|set(EXTRA_IMPORTS)|{"Init","Std"}
    for item in list(old.values())+scope["targets"]:
        assert set(item["imports"])<=known
    seen=set()
    def visit(module):
        if module in {"Init","Std"} or module in seen: return
        assert module in old
        seen.add(module)
        for dep in old[module]["imports"]: visit(dep)
    visit(closure["root"])
    assert seen==set(old), "StrongEntry closure must remain exactly minimal"
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    original=original_strong_archive(closure,intake)
    provider=provider_module()
    config={"archives":closure["providers"],"runtime":closure["runtime"]}
    token=os.environ.get("GITHUB_TOKEN","")
    assert token, "read-only repository/artifact token is required"
    inputs=provider.Inputs(config,ROOT,WORK/"inputs",token)
    complete=False
    try:
        previous=scope["preceding_gate"]
        with inputs.api("actions/runs/"+str(previous["completed_run_id"])) as stream:
            run_meta=json.load(stream)
        assert run_meta["id"]==previous["completed_run_id"] and run_meta["status"]=="completed"
        assert run_meta["conclusion"]=="success"
        assert run_meta["head_sha"]==previous["source_commit"] and run_meta["head_branch"]==BRANCH
        record("preceding-gate-completed-run.json",run_meta)
        records={}
        for item in closure["acceptance_records"]:
            rel="accepted-records/"+item["sha256"]+".json.txt"
            path=HERE/rel
            check(path,item["sha256"],item["bytes"])
            assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==item["git_blob"]
            records[item["sha256"]]=json.loads(path.read_text())
            put(EVIDENCE/"original-accepted-records"/path.name,path.read_bytes())
        assert len(records)==10
        for item in closure["inherited"]:
            entry=item["receipt_module_entry"]
            assert contains_node(records[item["acceptance_record_sha256"]],entry)
            serialized=json.dumps(entry,sort_keys=True)
            assert item["module"] in serialized
            assert item["source_sha256"] in serialized and item["object_sha256"] in serialized
            for role,suffix in (("source",".lean"),("object",".olean")):
                path=CONTEXT/module_path(item["module"],suffix)
                inputs.materialize(item["restoration"][role],path,item[role+"_sha256"],item[role+"_bytes"])
                check(path,item[role+"_sha256"],item[role+"_bytes"])
                path.chmod(0o444)
        for item in closure["accepted003_targets"]:
            for role,suffix in (("source",".lean"),("object",".olean")):
                path=CONTEXT/module_path(item["module"],suffix)
                put(path,original[item[role+"_archive_member"]])
                check(path,item[role+"_sha256"],item[role+"_bytes"]);path.chmod(0o444)
        original_prefix(closure,intake)
        old[PREFIX]={"module":PREFIX,**intake["prefix"]}
        old.update(extension_module().restore(sys.modules[__name__],scope,old))
        assert len(old)==197
        runtime_root=provider.restore_runtime(inputs,WORK)
        toolchain={}
        for role,item in closure["toolchain"].items():
            path=runtime_root/relative(closure["runtime"][role+"_path"])
            check(path,item["sha256"])
            toolchain[role]={"path":str(path),"sha256":item["sha256"]}
        standard=[]
        for item in closure["standard_imports"]:
            path=runtime_root/"runtime/toolchain/lib/lean"/module_path(item["module"],".olean")
            check(path,item["sha256"])
            standard.append({"module":item["module"],"path":str(path),"sha256":item["sha256"]})
        put(EVIDENCE/"runtime_manifest.original.json",(WORK/"runtime_manifest.json").read_bytes())
        dependencies={}
        for module,item in old.items():
            source=CONTEXT/module_path(module,".lean")
            obj=CONTEXT/module_path(module,".olean")
            dependencies[module]={"source":file_binding(source),"object":file_binding(obj),
                "source_relative_path":str(source.relative_to(CONTEXT)),
                "object_relative_path":str(obj.relative_to(CONTEXT))}
            assert dependencies[module]["source"]["sha256"]==item["source_sha256"]
            assert dependencies[module]["object"]["sha256"]==item["object_sha256"]
        assert len(dependencies)==197
        for target in scope["targets"]:
            source=CONTEXT/module_path(target["module"],".lean")
            put(source,(ROOT/target["source_path"]).read_bytes());source.chmod(0o444)
            assert not source.with_suffix(".olean").exists()
            put(EVIDENCE/"target-sources"/(str(module_path(target["module"],".lean"))+".txt"),source.read_bytes())
        for index,target in enumerate(scope["targets"],1):
            put(CONTEXT/("ImportedAudit"+str(index)+".lean"),(ROOT/target["audit_path"]).read_bytes())
            put(EVIDENCE/("ImportedAudit"+str(index)+".lean.txt"),(ROOT/target["audit_path"]).read_bytes())
        assert not list(CONTEXT.rglob("*.trace"))
        assert not list(CONTEXT.rglob("kernel-replay-ok.json"))
        record("dependency-context.json",{
            "status":"RESTORED_ORIGINAL_ACCEPTED_CONTEXT","mode":"standalone",
            "head":git("rev-parse","HEAD").decode().strip(),"scope_sha256":digest(SCOPE),
            "closure_sha256":digest(CLOSURE),"intake_sha256":digest(INTAKE),
            "extensions_sha256":digest(HERE/"EXTENSIONS.json"),
            "next_imports_sha256":digest(HERE/"NEXT_IMPORTS.json"),
            "dependencies":dependencies,"toolchain":toolchain,"standard_imports":standard,
            "checker_source_commit":closure["runtime"]["checker_commit"],
            "old_module_count":197,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":394,"lake_trace_synthesized":False,"ledger_written":False})
        complete=True
    finally:
        record("provider-downloads.json",{"complete":complete,"records":inputs.records,
            "original_provider_sha256":PROVIDER_SHA,"new_native_processes":0})


def native_limits():
    assert len(os.sched_getaffinity(0))==1
    assert os.environ.get("LEAN_NUM_THREADS")=="1"
    assert os.environ.get("KERNEL_REPLAY_JOBS")=="1"
    assert os.environ.get("KERNEL_REPLAY_BATCH_SIZE")=="1"
    assert 0<resource.getrlimit(resource.RLIMIT_AS)[0]<=CAP
    assert 0<resource.getrlimit(resource.RLIMIT_CPU)[0]<=BUDGET

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(CAP,CAP))
    resource.setrlimit(resource.RLIMIT_CPU,(BUDGET,BUDGET))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))

def observed_axioms(raw):
    result={}
    for name,values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=sorted(v.strip() for v in values.split(",") if v.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=[]
    assert all(set(v)<=ALLOWED for v in result.values()), "unapproved axiom"
    return result

class NativeGate:
    def __init__(self,scope):
        self.scope=scope
        self.bound=json.loads((EVIDENCE/"dependency-context.json").read_text())
        assert self.bound["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"
        assert self.bound["head"]==git("rev-parse","HEAD").decode().strip()
        assert self.bound["scope_sha256"]==digest(SCOPE)
        assert self.bound["closure_sha256"]==digest(CLOSURE) and self.bound["intake_sha256"]==digest(INTAKE)
        assert self.bound["old_module_count"]==197 and len(self.bound["dependencies"])==197
        assert self.bound["extensions_sha256"]==digest(HERE/"EXTENSIONS.json")
        assert self.bound["next_imports_sha256"]==digest(HERE/"NEXT_IMPORTS.json")
        self.lean=self.bound["toolchain"]["lean"]["path"]
        self.checker=self.bound["toolchain"]["checker"]["path"]
        self.env={"LEAN_PATH":str(CONTEXT),"LEAN_SYSROOT":str(Path(self.lean).parent.parent),
            "PATH":str(Path(self.lean).parent)+os.pathsep+os.defpath,
            "LC_ALL":"C","LEAN_NUM_THREADS":"1","KERNEL_REPLAY_JOBS":"1","KERNEL_REPLAY_BATCH_SIZE":"1",
            "TMPDIR":str(TEMP)}
        if os.environ.get("RUNNER_TRACKING_ID"):
            self.env["RUNNER_TRACKING_ID"]=os.environ["RUNNER_TRACKING_ID"]
        self.produced={}
        self.accepted={}
        self.receipts=[]
        self.started=time.monotonic()
        self.require_integrity()
        assert all(not (CONTEXT/module_path(m,".olean")).exists() for m in EXPECTED_MODULES)

    def sources(self):
        return {t["module"]:digest(CONTEXT/module_path(t["module"],".lean")) for t in self.scope["targets"]}

    def objects(self):
        result={}
        for module in EXPECTED_MODULES:
            path=CONTEXT/module_path(module,".olean")
            result[module]=file_binding(path) if path.is_file() else None
        return result

    def require_integrity(self):
        for entry in self.bound["dependencies"].values():
            for role in ("source","object"):
                check(CONTEXT/relative(entry[role+"_relative_path"]),
                      entry[role]["sha256"],entry[role]["bytes"])
        for item in self.bound["toolchain"].values(): check(item["path"],item["sha256"])
        for item in self.bound["standard_imports"]: check(item["path"],item["sha256"])
        for target in self.scope["targets"]:
            check(CONTEXT/module_path(target["module"],".lean"),target["source_sha256"],target["source_bytes"])
        for index,target in enumerate(self.scope["targets"],1):
            check(CONTEXT/("ImportedAudit"+str(index)+".lean"),target["audit_sha256"],target["audit_bytes"])
        for module,pin in self.produced.items():
            check(CONTEXT/module_path(module,".olean"),pin["sha256"],pin["bytes"])
        assert not list(CONTEXT.rglob("*.trace"))
        assert not list(CONTEXT.rglob("kernel-replay-ok.json"))

    def direct_dependencies(self,target):
        result={}
        for module in target["imports"]:
            if module in self.bound["dependencies"]:
                result[module]=self.bound["dependencies"][module]["object"]
            else:
                assert module in self.accepted, "new import has not completed its own expanded audit"
                result[module]=self.produced[module]
            check(CONTEXT/module_path(module,".olean"),result[module]["sha256"],result[module]["bytes"])
        return result

    def stage(self,index,kind,target):
        native_limits()
        self.require_integrity()
        module=target["module"]
        if kind=="compile":
            assert module not in self.produced
            assert not (CONTEXT/module_path(module,".olean")).exists()
            command=[self.lean,*FLAGS,"-o",str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert module in self.produced
            command=[self.checker,"-v",module]
        else:
            assert kind=="audit" and module in self.produced
            command=[self.lean,*FLAGS,"ImportedAudit"+str(index)+".lean"]
        remaining=BUDGET-(time.monotonic()-self.started)
        assert remaining>0, "aggregate native wall budget exhausted"
        name=str(index).zfill(2)+"-"+kind
        before_source=self.sources()
        before_object=self.objects()
        direct=self.direct_dependencies(target)
        log=EVIDENCE/"logs"/(name+".log")
        log.parent.mkdir(parents=True,exist_ok=True)
        record("stages/"+name+".started.json",{"command":command,"cwd":str(CONTEXT),
            "environment":self.env,"module":module,"kind":kind,"started_at_epoch":time.time(),
            "timeout_seconds":remaining,"source_sha256":target["source_sha256"],
            "source_hashes_before":before_source,"object_hashes_before":before_object,
            "direct_dependency_bindings":direct})
        process=None;timed=False;interrupted=False;failure=None;rc=None
        t=time.monotonic()
        previous={}
        def kill_group():
            if process is not None and process.poll() is None:
                try: os.killpg(process.pid,signal.SIGKILL)
                except ProcessLookupError: pass
        def interrupt(signum,frame):
            nonlocal interrupted
            interrupted=True;kill_group()
            raise RuntimeError(name+" interrupted by signal "+str(signum))
        try:
            with log.open("xb") as output:
                process=subprocess.Popen(command,cwd=CONTEXT,env=self.env,stdout=output,
                    stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=child_limits)
                previous={sig:signal.getsignal(sig) for sig in (signal.SIGTERM,signal.SIGINT)}
                for sig in previous: signal.signal(sig,interrupt)
                try:
                    process.wait(timeout=remaining)
                except subprocess.TimeoutExpired:
                    timed=True;kill_group();process.wait()
                except BaseException:
                    kill_group();process.wait();raise
                finally:
                    rc=process.returncode
                    output.flush()
        except BaseException as error:
            failure=type(error).__name__+": "+str(error)
        finally:
            kill_group()
            if process is not None: process.wait();rc=process.returncode
            for sig,handler in previous.items(): signal.signal(sig,handler)
        raw=log.read_text(errors="replace") if log.exists() else ""
        warning=bool(re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",raw))
        after_source=None;after_object=None
        try:
            self.require_integrity()
            after_source=self.sources();after_object=self.objects()
            assert after_source==before_source
            for other in EXPECTED_MODULES:
                if kind!="compile" or other!=module:
                    assert after_object[other]==before_object[other], "object changed outside its single compile stage"
            if kind=="compile":
                assert after_object[module] is not None
            else:
                assert after_object==before_object, "same-object replay/audit changed an object"
        except BaseException as error:
            failure=(failure+"; " if failure else "")+"integrity: "+type(error).__name__+": "+str(error)
        passed=rc==0 and not timed and not interrupted and failure is None and not warning
        receipt={"status":"PASS" if passed else "FAILED","module":module,"kind":kind,
            "command":command,"cwd":str(CONTEXT),"environment":self.env,"returncode":rc,
            "timed_out":timed,"interrupted":interrupted,"failure":failure,"warning_seen":warning,
            "elapsed_seconds":time.monotonic()-t,"aggregate_wall_seconds":time.monotonic()-self.started,
            "source_hashes_before":before_source,"source_hashes_after":after_source,
            "object_hashes_before":before_object,"object_hashes_after":after_object,
            "dependency_context_sha256":digest(EVIDENCE/"dependency-context.json"),
            "direct_dependency_bindings":direct,"log_sha256":digest(log) if log.exists() else None,
            "cpu_affinity":sorted(os.sched_getaffinity(0)),"address_space_limit_bytes":CAP}
        record("stages/"+name+".json",receipt)
        self.receipts.append({"name":name,"sha256":digest(EVIDENCE/"stages"/(name+".json")),"status":receipt["status"]})
        print(raw,flush=True)
        print("R95_NESTED7_STAGE "+json.dumps({"name":name,**receipt}),flush=True)
        assert passed, name+" failed; actual evidence retained"
        if kind=="compile":
            self.produced[module]=after_object[module]
        return raw

    def execute(self):
        for index,target in enumerate(self.scope["targets"],1):
            compiled=self.stage(index,"compile",target)
            compile_axioms=observed_axioms(compiled)
            assert set(compile_axioms)==set(target["endpoints"])
            self.stage(index,"replay",target)
            audited=self.stage(index,"audit",target)
            audit_axioms=observed_axioms(audited)
            assert set(audit_axioms)==set(target["endpoints"])
            assert audit_axioms==compile_axioms
            module=target["module"]
            self.require_integrity()
            accepted={"status":"STANDALONE_ACCEPTED_MODULE","module":module,
                "source_commit":git("rev-parse","HEAD").decode().strip(),
                "original_source_packet_commit":target["source_origin_commit"],
                "source_sha256":target["source_sha256"],"source_bytes":target["source_bytes"],
                "object":self.produced[module],"trace":None,"canonical_replay_key":None,
                "endpoints":target["endpoints"],"explicit_imported_types":len(target["endpoints"]),
                "observed_axioms":audit_axioms,"stage_receipts":self.receipts[-3:],
                "dependency_context_sha256":digest(EVIDENCE/"dependency-context.json"),
                "checker":self.bound["toolchain"]["checker"],
                "old_module_builds":0,"old_module_replays":0,"old_mathematical_credit":0,
                "canonical_verifier_invoked":False,"ledger_written":False}
            record("accepted-modules/"+module+".json",accepted)
            self.accepted[module]=accepted
            print("R95_NESTED7_MODULE_ACCEPTED "+json.dumps(accepted),flush=True)
        self.require_integrity()
        assert len(self.receipts)==9 and len(self.accepted)==3
        assert set(self.accepted)==set(EXPECTED_MODULES)
        assert [e for t in self.scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
        preflight()
        record("accepted-targets.json",{"status":"STANDALONE_ACCEPTED_ALL_THREE",
            "mode":"standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit",
            "source_commit":git("rev-parse","HEAD").decode().strip(),
            "original_source_packet_commits":{t["module"]:t["source_origin_commit"] for t in self.scope["targets"]},
            "modules":self.accepted,"endpoint_count":7,"explicit_imported_types":7,
            "strict_compilations":3,"official_same_object_replays":3,"native_processes":9,
            "old_source_object_files_unchanged":394,"old_module_builds":0,"old_module_replays":0,
            "old_mathematical_credit":0,"new_tool_builds":0,"canonical_verifier_invoked":False,
            "canonical_replay_ledger_used":False,"new_trace_files":0,"new_ledger_entries":0,
            "scope_sha256":digest(SCOPE),"dependency_context_sha256":digest(EVIDENCE/"dependency-context.json"),
            "aggregate_wall_seconds":time.monotonic()-self.started})

def execute():
    scope=preflight()
    native_limits()
    record("native-attempt-started.json",{"head":git("rev-parse","HEAD").decode().strip(),
        "started_at_epoch":time.time(),"scope_sha256":digest(SCOPE),"mode":"standalone"})
    gate=NativeGate(scope)
    status="FAILED"
    try:
        gate.execute()
        status="STANDALONE_ACCEPTED_ALL_THREE"
    finally:
        record("native-attempt-result.json",{"status":status,"receipts":gate.receipts,
            "completed_modules":list(gate.accepted),"produced_objects":gate.produced,
            "native_stage_count":len(gate.receipts),"mode":"standalone",
            "aggregate_wall_seconds":time.monotonic()-gate.started})


def collect():
    scope=load_scope(armed=False)
    EVIDENCE.mkdir(parents=True,exist_ok=True)
    for target in scope["targets"]:
        for role in ("source","audit"):
            path=ROOT/target[role+"_path"]
            if path.is_file():
                put(EVIDENCE/"original-target-inputs"/target["module"]/(role+".lean.txt"),path.read_bytes())
        for suffix in (".lean",".olean",".ilean",".trace"):
            rel=module_path(target["module"],suffix)
            path=CONTEXT/rel
            if path.is_file(): put(EVIDENCE/"actual-target-files"/rel,path.read_bytes())
    for index in range(1,4):
        path=CONTEXT/("ImportedAudit"+str(index)+".lean")
        if path.is_file(): put(EVIDENCE/"actual-imported-audits"/(path.name+".txt"),path.read_bytes())
    for name in ("scope.json","INTAKE.json","StrongEntry_minimal_closure.json","StrongEntry_intake_review.json",
                 "original_provider.py","prepare_nested7_gate.py","research-serotine95-nested7.yml.txt",
                 "original003-export-index.json","original92_SHA256SUMS.json","EXTENSIONS.json","restore_nested7_dependencies.py","NEXT_IMPORTS.json",
                 "ORIGINAL_193_SCOPE.json","original_consumer8_dependencies.py",
                 "original-support92-SHA256SUMS.json","original-automatic95-artifact-bindings.json"):
        path=HERE/name
        if path.is_file(): put(EVIDENCE/"controls"/name,path.read_bytes())
    if CONTEXT.is_dir():
        record("actual-context-inventory.json",{
            "files":{str(p.relative_to(CONTEXT)):file_binding(p) for p in sorted(CONTEXT.rglob("*")) if p.is_file()},
            "context_artifact_name":"serotine95-nested7-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-nested7-preflight.log","r95-nested7-preparation.log","r95-nested7-native.log"):
        path=TEMP/name
        if path.is_file(): put(EVIDENCE/"workflow-logs"/name,path.read_bytes())
    current={"source_commit":git("rev-parse","HEAD").decode().strip(),
        "github_run_id":os.environ.get("GITHUB_RUN_ID"),"github_run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_job":os.environ.get("GITHUB_JOB"),"mode":"standalone",
        "full_cohort_acceptance_present":(EVIDENCE/"accepted-targets.json").is_file(),
        "canonical_verifier_invoked":False,"canonical_ledger_written":False}
    record("actual-run-identity.json",current)
    files={str(p.relative_to(EVIDENCE)):file_binding(p) for p in sorted(EVIDENCE.rglob("*"))
           if p.is_file() and p!=EVIDENCE/"artifact-bindings.json"}
    record("artifact-bindings.json",{"head":current["source_commit"],"base":scope.get("activation_base"),
        "mode":"standalone","files":files})
    bundle=TEMP/"r95-nested7-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_NESTED7_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw),"mode":"standalone"}),flush=True)
    encoded=base64.b64encode(raw).decode()
    for i in range(0,len(encoded),6000):
        print("R95_NESTED7_B64 "+encoded[i:i+6000],flush=True)

def main():
    assert len(sys.argv)==2
    command=sys.argv[1]
    commands={"preflight":preflight,"prepare":prepare,"execute":execute,"collect":collect}
    assert command in commands
    try:
        commands[command]()
    except BaseException as error:
        if command!="collect":
            record("phase-"+command+"-failure.json",{"status":"FAILED","phase":command,
                "type":type(error).__name__,"message":str(error),"epoch":time.time(),
                "source_commit":git("rev-parse","HEAD").decode().strip(),
                "canonical_verifier_invoked":False})
        raise

if __name__=="__main__":
    main()
