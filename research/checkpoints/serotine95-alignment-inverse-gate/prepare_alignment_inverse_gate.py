#!/usr/bin/env python3
"""Excluded preparation: two alignment/inverse modules, three endpoints, standalone acceptance."""
from pathlib import Path, PurePosixPath
import base64, hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-alignment-inverse-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-alignment-inverse-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"INTAKE.json"
CLOSURE=HERE/"minimal-dependency-closure.json"
SOURCE_PACKET="research/checkpoints/serotine95-alignment-inverse-gate"
BRANCH="research/serotine95-mixed-prefix-20261224"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
EXPECTED_MODULES=[
 "P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment",
 "P196.Actual196NongrowthAdjacency.OuterTenSevenSixteenInverse"
]
EXPECTED_ENDPOINTS=[
 "P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment.six_step_third_alignment",
 "P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment.canonical_six_step_third_alignment",
 "P196.Actual196NongrowthAdjacency.OuterTenSevenSixteenInverse.head_ten_seven_sixteen_inverse"
]
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"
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

CONTROL_FILES=(
 "scope.json",
 "SOURCE_REPAIR_DELTA.json",
 "SOURCE_REPAIR_AUTHOR_REVIEW.json",
 "SOURCE_REPAIR_REVIEW.json",
 "ORIGINAL_NATIVE_FAILURE_RESULT.json",
 "ORIGINAL_NATIVE_FAILURE_STAGE.json",
 "ORIGINAL_NATIVE_FAILURE_LOG.txt",
 "ORIGINAL_NATIVE_FAILURE_REVIEW.json",
 "RETRY_CONTROL_DELTA.json",
 "RETRY_TRANSPORT_DELTA.json",
 "RETRY_READINESS.json",
 "INTAKE.json",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "source-api-addendum.json",
 "original-alignment-source-api-review.json",
 "original-ten-source-api-review.json",
 "SOURCE_INSTRUMENTATION.json",
 "original_provider.py",
 "prepare_alignment_inverse_gate.py",
 "research-serotine95-alignment-inverse.yml.txt",
 "ORIGINAL117_PROVENANCE.json",
 "CONTROL_DELTA.json",
 "UNCHANGED_FUNCTIONS.json",
 "READINESS.json",
 "Registry.json.txt",
 "original117-evidence/INDEPENDENT_REVIEW.json",
 "original117-evidence/REUSE_BINDINGS.json",
 "original117-evidence/INDEPENDENT_MEMBER_PINS.json",
 "original117-evidence/members/accepted-targets.json",
 "original117-evidence/members/dependency-context.json",
 "original117-evidence/members/original-two-imports.json",
 "original117-evidence/members/actual-run-identity.json",
 "original117-evidence/members/stages/01-compile.json",
 "original117-evidence/members/stages/01-replay.json",
 "original117-evidence/members/stages/01-audit.json",
 "original117-evidence/members/logs/01-compile.log",
 "original117-evidence/members/logs/01-replay.log",
 "original117-evidence/members/logs/01-audit.log",
 "original117-evidence/members/artifact-bindings.json",
)

ORIGINAL_INSTRUMENTED_COMMIT="aacdab9da3e8e056221f3319e374218ec8b41be9"
REPAIRED_SOURCE_COMMIT="c4042e38f25b945cc4b9e263ea78a35154aa6ef1"
ORIGINAL_ALIGNMENT_SOURCE={
 "path":"research/checkpoints/serotine95-alignment-inverse-instrumentation/sources/OuterElevenNine010aThirdAlignment.lean.txt",
 "bytes":15197,"git_blob":"72e1bd6c4d4815bcfa53a8a648be55a1281bb829",
 "sha256":"638c058b3e97d0e7afefd9e25f63bb652e618cee26967ed65856bb57579f65d9"}
REPAIRED_ALIGNMENT_SOURCE={
 "path":"research/checkpoints/serotine126-alignment-original-error-repair-20261224/sources/OuterElevenNine010aThirdAlignment.lean.txt",
 "bytes":15750,"git_blob":"b7fcf481f2688ccf9e943c21740903b9dc7cc2bb",
 "sha256":"9835eb35d033088129c7b0aee2a9352149a744573b21f6427b4fca40462b980a"}
REPAIR_RECORD_PINS={
 "delta":"7f396cc19149c019211163004b0bfbe86de749a367dbfdbf974100690210e978",
 "author_review":"24763f9fc19055208bf19899267e8eb63122b29f3c75c9a7d2d81553cedd65b3",
 "failure_result":"7b7d43a42048a73ea0501aee8cfb6c39913a2db4bdcff0408b7d88d1371b87d4",
 "failure_stage":"53939f50a99d50653842769415d37b1519cf66a5ab11584b3d59a49869e664a7",
 "failure_log":"d481051ea17efab5f7436f0542f28591f3910ccfafc2c488948d47db1cd5abfd",
 "failure_review":"031818cbed35d1e8b14ea0baa0ac9d73c511eb8547eb0747e52f68a8e15a11d9"}

def repair_record(binding):
    assert isinstance(binding,dict)
    assert is_hex(binding["commit"],40) and is_hex(binding["git_blob"],40)
    assert is_hex(binding["sha256"],64) and type(binding["bytes"]) is int
    path=HERE/relative(binding["local_file"])
    check(path,binding["sha256"],binding["bytes"])
    origin=binding["commit"]+":"+str(relative(binding["path"]))
    data=git("show",origin)
    assert data==path.read_bytes()
    assert git("rev-parse",origin).decode().strip()==binding["git_blob"]
    return data

def apply_alignment_source_repair(original,target,scope):
    config=scope["alignment_source_repair"]
    assert scope["source_commit"]==REPAIRED_SOURCE_COMMIT
    assert config["module"]==EXPECTED_MODULES[0]
    assert config["original_instrumentation_commit"]==ORIGINAL_INSTRUMENTED_COMMIT
    assert config["repair_source_commit"]==REPAIRED_SOURCE_COMMIT
    assert len(original)==ORIGINAL_ALIGNMENT_SOURCE["bytes"]
    assert sha(original)==ORIGINAL_ALIGNMENT_SOURCE["sha256"]
    for field in ("bytes","sha256","git_blob"):
        assert target["source_"+field]==REPAIRED_ALIGNMENT_SOURCE[field]
    assert target["source_origin_path"]==REPAIRED_ALIGNMENT_SOURCE["path"]
    records={}
    for role,pin in REPAIR_RECORD_PINS.items():
        assert config[role]["sha256"]==pin
        records[role]=repair_record(config[role])
    delta=json.loads(records["delta"])
    assert delta["scope"]=="EIGHT_EXPLICIT_EXPECTED_LOCAL_TYPES_ONLY"
    assert delta["old_source_commit"]==ORIGINAL_INSTRUMENTED_COMMIT
    assert delta["original_active_source_commit"]=="c474c3db34688dae86d83b78a96b214fc32f196b"
    assert delta["all_other_source_characters_identical"] is True
    edits=delta["changes"]
    assert len(edits)==8
    assert [e["old_line"] for e in edits]==[60,63,76,88,98,110,126,128]
    before=original.decode("utf-8")
    cursor=0
    parts=[]
    for edit in edits:
        offset=edit["offset"]
        old,new=edit["old"],edit["new"]
        assert type(offset) is int and cursor<=offset
        assert before[offset:offset+len(old)]==old
        assert before[:offset].count("\n")+1==edit["old_line"]
        parts.extend((before[cursor:offset],new))
        cursor=offset+len(old)
    parts.append(before[cursor:])
    after="".join(parts)
    # All eight edits are inside private proof bodies. Preserve every declaration type,
    # the original generic API prefix, and the complete public/canonical proof suffix.
    headers=r"(?ms)^(private theorem\b.*?)(?=:= by)"
    assert re.findall(headers,before)==re.findall(headers,after)
    first="\nprivate theorem nongrowth74_third "
    tail="\nprivate theorem iter_width_ge "
    assert before[:before.index(first)]==after[:after.index(first)]
    assert before[before.index(tail):]==after[after.index(tail):]
    assert re.findall(r"(?m)^#print axioms (.+)$",before)==target["endpoints"]
    assert re.findall(r"(?m)^#print axioms (.+)$",after)==target["endpoints"]
    result=after.encode("utf-8")
    assert len(result)==REPAIRED_ALIGNMENT_SOURCE["bytes"]
    assert sha(result)==REPAIRED_ALIGNMENT_SOURCE["sha256"]
    assert git("show",REPAIRED_SOURCE_COMMIT+":"+REPAIRED_ALIGNMENT_SOURCE["path"])==result
    assert git("rev-parse",REPAIRED_SOURCE_COMMIT+":"+REPAIRED_ALIGNMENT_SOURCE["path"]).decode().strip()==REPAIRED_ALIGNMENT_SOURCE["git_blob"]
    author=json.loads(records["author_review"])
    assert author["status"]=="COMPLETE_ERROR_DIRECTED_SOURCE_REPAIR_NATIVE_PENDING"
    assert author["original_source"]["sha256"]==ORIGINAL_ALIGNMENT_SOURCE["sha256"]
    assert author["repaired_source"]["sha256"]==REPAIRED_ALIGNMENT_SOURCE["sha256"]
    assert author["change_scope"]["local_expected_type_annotations"]==8
    assert author["change_scope"]["public_headers_changed"]==0
    assert author["change_scope"]["public_proof_bodies_changed"]==0
    assert author["change_scope"]["private_helper_contracts_changed"]==0
    assert author["change_scope"]["audit_bytes_changed"]==0
    assert author["change_scope"]["axiom_queries_changed"]==0
    assert author["change_scope"]["imports_changed"]==0
    assert author["change_scope"]["inverse_source_changed"]==0
    review=json.loads(repair_record(config["independent_review"]))
    assert review["status"]=="SOURCE_API_PASS_NATIVE_PENDING"
    for identity in (REPAIRED_SOURCE_COMMIT,ORIGINAL_ALIGNMENT_SOURCE["sha256"],
                     REPAIRED_ALIGNMENT_SOURCE["sha256"],EXPECTED_MODULES[0]):
        assert contains_node(review,identity)
    for endpoint in target["endpoints"]: assert contains_node(review,endpoint)
    failure=json.loads(records["failure_result"])
    stage=json.loads(records["failure_stage"])
    intake=json.loads(records["failure_review"])
    assert failure["status"]=="FAILED" and failure["native_stage_count"]==1
    assert failure["completed_modules"]==[] and failure["produced_objects"]=={}
    assert stage["status"]=="FAILED" and stage["kind"]=="compile" and stage["returncode"]==1
    assert stage["module"]==EXPECTED_MODULES[0]
    assert all(v is None for v in stage["object_hashes_before"].values())
    assert all(v is None for v in stage["object_hashes_after"].values())
    assert stage["log_sha256"]==sha(records["failure_log"])
    assert intake["status"]=="ORIGINAL_NATIVE_FAILURE_COMPLETE_EVIDENCE_BOUND"
    assert intake["original"]["run_id"]==51693926457
    assert intake["original"]["head_sha"]=="c474c3db34688dae86d83b78a96b214fc32f196b"
    assert intake["actual_native"]["passed_stages"]==0
    assert intake["actual_native"]["compiled_objects"]==0
    return result

def load_scope(armed=True):
    scope=json.loads(SCOPE.read_text())
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert scope["new_module_count"]==2 and scope["new_endpoint_count"]==3
    assert scope["old_module_count"]==2 and scope["pending119_dependencies"]==[]
    assert scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert scope["status"]=="FROZEN", "BLOCKED: alignment/inverse scope is not frozen"
        assert scope["source_api_review"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert is_hex(scope["activation_base"],40) and is_hex(scope["source_commit"],40)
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
    review=scope["original_source_review"]
    repair=scope["alignment_source_repair"]
    assert isinstance(repair["independent_review"],dict), "BLOCKED: independent repair review is pending"
    old_reviews=scope["original_full_source_reviews"]
    assert len(old_reviews)==2
    commits={scope["source_commit"],scope["activation_base"],review["commit"],ORIGINAL_INSTRUMENTED_COMMIT}
    commits.update(repair[role]["commit"] for role in (*REPAIR_RECORD_PINS,"independent_review"))
    commits.update(item["commit"] for item in old_reviews)
    commits.update(t["original_mathematical_source"]["commit"] for t in scope["targets"])
    commits.update(t["original_audit"]["commit"] for t in scope["targets"])
    for commit in commits:
        assert is_hex(commit,40)
        exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
            stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
        if not exists:
            subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)
    base=scope["activation_base"]
    assert git("merge-base","--is-ancestor",base,"HEAD")==b""
    assert git("diff","--exit-code",base,"--","lean","tools")==b""
    assert git("ls-files","--others","--exclude-standard","--","lean","tools")==b""
    for path in CONTROL_PATHS:
        assert git("show",base+":"+path)==(ROOT/path).read_bytes()
    check(ROOT/"tools/verify.py",VERIFIER_SHA)
    check(CLOSURE,CLOSURE_SHA,4268)
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    allowed_workflows={"research-serotine95-alignment-inverse.yml","research-serotine95-metadata.yml"}
    assert all(p.name in allowed_workflows for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    workflow=ROOT/".github/workflows/research-serotine95-alignment-inverse.yml"
    assert workflow.read_bytes()==(HERE/"research-serotine95-alignment-inverse.yml.txt").read_bytes()
    paths=git("diff","--name-only",base,"HEAD").decode().splitlines()
    prefix=str(HERE.relative_to(ROOT))+"/"
    assert all(p.startswith(prefix) or p==".github/workflows/research-serotine95-alignment-inverse.yml" for p in paths)
    review_path=HERE/relative(review["local_file"])
    check(review_path,review["sha256"],review["bytes"])
    original_review=git("show",review["commit"]+":"+review["path"])
    assert original_review==review_path.read_bytes()
    assert git("rev-parse",review["commit"]+":"+review["path"]).decode().strip()==review["git_blob"]
    reviewed=json.loads(original_review)
    assert reviewed["status"]=="SOURCE_API_PASS_NATIVE_PENDING"
    assert reviewed["reviewed_commit"]==ORIGINAL_INSTRUMENTED_COMMIT
    assert reviewed["new_module_count"]==2 and reviewed["public_endpoint_count"]==3
    assert reviewed["source_api_blockers"]==[]
    assert reviewed["all_other_source_bytes_exact"] is True
    assert reviewed["all_original_full_source_reviews_retained"] is True
    assert reviewed["full_compile_axiom_reports_required"] is True
    assert reviewed["official_same_object_replay_required"] is True
    assert reviewed["full_expanded_type_and_axiom_audits_required"] is True
    assert reviewed["no_empty_compile_report_adapter"] is True
    assert [t["module"] for t in reviewed["targets"]]==EXPECTED_MODULES
    assert len(reviewed["targets"])==2
    for index,target in enumerate(scope["targets"]):
        rt=reviewed["targets"][index]
        assert rt["endpoints"]==target["endpoints"]
        for role in ("source","audit"):
            path=ROOT/relative(target[role+"_path"])
            check(path,target[role+"_sha256"],target[role+"_bytes"])
            origin_commit=target.get(role+"_origin_commit",scope["source_commit"])
            assert origin_commit in (scope["source_commit"],ORIGINAL_INSTRUMENTED_COMMIT)
            origin=origin_commit+":"+target[role+"_origin_path"]
            assert git("rev-parse",origin).decode().strip()==target[role+"_git_blob"]
            assert git("show",origin)==path.read_bytes()
            reviewed_input=(ORIGINAL_ALIGNMENT_SOURCE if index==0 and role=="source" else
                {"path":target[role+"_origin_path"],**{field:target[role+"_"+field]
                    for field in ("bytes","sha256","git_blob")}})
            assert rt[role]["path"]==reviewed_input["path"]
            for field in ("bytes","sha256","git_blob"):
                assert rt[role][field]==reviewed_input[field]
        assert rt["source"]["commit"]==ORIGINAL_INSTRUMENTED_COMMIT
        original=target["original_mathematical_source"]
        assert rt["original"]==original
        old_source=git("show",original["commit"]+":"+original["path"])
        assert len(old_source)==original["bytes"] and sha(old_source)==original["sha256"]
        assert git("rev-parse",original["commit"]+":"+original["path"]).decode().strip()==original["git_blob"]
        prior_audit=target["original_audit"]
        old_audit=git("show",prior_audit["commit"]+":"+prior_audit["path"])
        assert len(old_audit)==prior_audit["bytes"] and sha(old_audit)==prior_audit["sha256"]
        assert git("rev-parse",prior_audit["commit"]+":"+prior_audit["path"]).decode().strip()==prior_audit["git_blob"]
        body=(ROOT/target["source_path"]).read_text()
        imports=[s.strip()[7:] for s in body.splitlines() if s.strip().startswith("import ")]
        assert imports==target["imports"]==([PREFIX] if index==0 else [FOUNDATION])
        marker=("end "+target["module"]+"\n").encode()
        assert old_source.endswith(marker) and old_source.count(marker)==1
        insertion="".join("#print axioms "+e+"\n" for e in target["endpoints"]).encode()
        expected=old_source[:-len(marker)]+insertion+marker
        if index==0:
            expected=apply_alignment_source_repair(expected,target,scope)
        assert (ROOT/target["source_path"]).read_bytes()==expected
        assert rt["verification"]["only_exact_endpoint_axiom_queries_inserted"] is True
        assert rt["verification"]["inserted_bytes"]==len(insertion)
        assert rt["verification"]["inserted_commands"]==len(target["endpoints"])
        assert rt["verification"]["other_source_bytes_changed"]==0
        assert rt["verification"]["proof_types_imports_helpers_unchanged"] is True
        assert rt["verification"]["audits_unchanged"] is True
        assert rt["verification"]["full_native_semantics_preserved"] is True
        assert re.findall(r"(?m)^#print axioms (.+)$",body)==target["endpoints"]
        audit=(ROOT/target["audit_path"]).read_text()
        assert old_audit==(ROOT/target["audit_path"]).read_bytes()
        assert len(re.findall(r"(?m)^example\b",audit))==len(target["endpoints"])
        assert re.findall(r"(?m)^#print axioms (.+)$",audit)==target["endpoints"]
        old_review=old_reviews[index]
        assert {k:old_review[k] for k in rt["original_independent_review"]}==rt["original_independent_review"]
        old_review_path=HERE/relative(old_review["local_file"])
        check(old_review_path,old_review["sha256"],old_review["bytes"])
        old_review_body=git("show",old_review["commit"]+":"+old_review["path"])
        assert old_review_body==old_review_path.read_bytes()
        assert git("rev-parse",old_review["commit"]+":"+old_review["path"]).decode().strip()==old_review["git_blob"]
        previous=json.loads(old_review_body)
        assert previous["status"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert previous["source_commit"]==original["commit"] and previous["module"]==target["module"]
        assert previous["source_api_blockers"]==[]
        for field in ("bytes","sha256","git_blob"):
            assert previous["source"][field]==original[field]
            assert previous["audit"][field]==prior_audit[field]
        if index==0:
            assert previous["complete_source_read"] is True and previous["complete_audit_read"] is True
            assert [target["module"]+"."+e for e in previous["public_endpoints"]]==target["endpoints"]
        else:
            assert previous["whole_source_read"] is True and previous["whole_audit_read"] is True
            assert previous["endpoint_names"]==target["endpoints"]
    for name in CONTROL_FILES:
        put(EVIDENCE/"controls"/name,(HERE/name).read_bytes())
    record("preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "base":base,"scope_sha256":digest(SCOPE),"intake_sha256":digest(INTAKE),
        "closure_sha256":digest(CLOSURE),"canonical_verifier_sha256":digest(ROOT/"tools/verify.py"),
        "mode":"standalone","canonical_verifier_invoked":False,"changed_paths":paths,
        "source_review_commit":review["commit"],"source_review_sha256":review["sha256"],
        "original_full_source_reviews":old_reviews,"alignment_source_repair":repair,
        "new_modules":EXPECTED_MODULES,"new_endpoints":EXPECTED_ENDPOINTS})
    return scope

def provider_module():
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    spec=importlib.util.spec_from_file_location("r11_original_provider",HERE/"original_provider.py")
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def restore_original_imports(closure,intake):
    assert closure["project_module_count"]==2
    assert closure["project_order"]==[FOUNDATION,PREFIX]
    assert [m["module"] for m in closure["modules"]]==[FOUNDATION,PREFIX]
    old={m["module"]:m for m in closure["modules"]}
    assert old[FOUNDATION]["imports"]==["Std"] and old[PREFIX]["imports"]==[FOUNDATION]
    spec=intake["archive"]
    archive=HERE/relative(spec["file"])
    check(archive,spec["sha256"],spec["bytes"])
    assert git("rev-parse","HEAD:"+str(archive.relative_to(ROOT))).decode().strip()==spec["git_blob"]
    manifest_path=HERE/relative(spec["manifest_file"])
    check(manifest_path,spec["manifest_sha256"],spec["manifest_bytes"])
    assert git("rev-parse","HEAD:"+str(manifest_path.relative_to(ROOT))).decode().strip()==spec["manifest_git_blob"]
    pins=json.loads(manifest_path.read_text())
    assert len(pins)==spec["original_pinned_members"]==66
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
    assert accepted["status"]==report["status"]=="passed"
    assert accepted["source_commit"]==report["source_commit"]==spec["source_commit"]
    assert report["toolchain"]=="leanprover/lean4:v4.19.0"
    assert accepted["prefix_key"]==dep["prefix_key"]==old[PREFIX]["original_accepted_key"]
    assert accepted["foundation_key"]==old[FOUNDATION]["original_accepted_key"]
    assert dep["status"]=="freshly-checked-regeneration"
    assert dep["new_mathematical_credit"]==0 and dep["ledger_manually_changed"] is False
    assert all(set(v)<=ALLOWED for v in dep["observed_axioms"].values())
    for role in ("source","object","trace"):
        assert dep[role+"_sha256"]==old[PREFIX][role+"_sha256"]
    receipt_spec=intake["foundation_acceptance"]
    receipt_path=HERE/relative(receipt_spec["file"])
    check(receipt_path,receipt_spec["sha256"],receipt_spec["bytes"])
    assert git("rev-parse","HEAD:"+str(receipt_path.relative_to(ROOT))).decode().strip()==receipt_spec["git_blob"]
    foundation_record=json.loads(receipt_path.read_text())
    assert foundation_record["status"]=="EXACT_ACCEPTED_DEPENDENCY_RESTORATION_ONLY"
    assert foundation_record["toolchain"]=="leanprover/lean4:v4.19.0"
    assert foundation_record["new_compilation_performed"] is False
    assert foundation_record["new_kernel_replay_performed"] is False
    entry=receipt_spec["expected_entry"]
    assert contains_node(foundation_record,entry)
    assert entry["module"]==FOUNDATION
    assert entry["accepted_kernel_key"]==old[FOUNDATION]["original_accepted_key"]
    for item in old.values():
        module=item["module"]
        for role,suffix in (("source",".lean"),("object",".olean")):
            data=bodies[item[role+"_member"]]
            assert len(data)==item[role+"_bytes"] and sha(data)==item[role+"_sha256"]
            dest=CONTEXT/module_path(module,suffix)
            put(dest,data);dest.chmod(0o444)
        source=bodies[item["source_member"]].decode()
        assert [line.strip()[7:] for line in source.splitlines() if line.strip().startswith("import ")]==item["imports"]
        trace=bodies[item["trace_member"]]
        assert len(trace)==item["trace_bytes"] and sha(trace)==item["trace_sha256"]
        assert sha(b"leanprover/lean4:v4.19.0"+bodies[item["object_member"]]+trace)==item["original_accepted_key"]
        put(EVIDENCE/"original-import-traces"/(module+".trace"),trace)
    foundation_item=old[FOUNDATION]
    for role,suffix in (("source",".lean"),("object",".olean"),("trace",".trace")):
        expected={"bytes":foundation_item[role+"_bytes"],"sha256":foundation_item[role+"_sha256"]}
        entry_pin=next(v for v in entry["files"] if v["path"]=="lean/"+str(module_path(FOUNDATION,suffix)))
        assert {k:entry_pin[k] for k in expected}==expected
    put(EVIDENCE/"original-inputs"/archive.name,archive.read_bytes())
    put(EVIDENCE/"original-accepted-records"/receipt_path.name,receipt_path.read_bytes())
    for name in ("verification.json","acceptance.json","dependency-acceptance.json",
                 "prefix-object-recovery-official-replay.json","prefix-object-recovery-imported-audit.json",
                 "official-checker-identity.json","actual-kernel-replay-ok.json"):
        put(EVIDENCE/"original92"/name,bodies[name])
    record("original-two-imports.json",{"status":"REUSED_ORIGINAL_ACCEPTED_SOURCE_OBJECTS",
        "selected_modules":[FOUNDATION,PREFIX],"source_object_files":4,
        "original_archive_sha256":digest(archive),"original_manifest_sha256":digest(manifest_path),
        "original_manifest_members_checked":66,"original_foundation_receipt_sha256":digest(receipt_path),
        "original_accepted_keys":{m:old[m]["original_accepted_key"] for m in old},
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_original_f9_not_restored":True,"original_traces_kept_as_evidence_only":True,
        "ledger_written":False})
    return old

def prepare():
    scope=preflight()
    closure=json.loads(CLOSURE.read_text())
    intake=json.loads(INTAKE.read_text())
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    old=restore_original_imports(closure,intake)
    assert set(old)=={FOUNDATION,PREFIX}
    provider=provider_module()
    config={"archives":closure["providers"],"runtime":closure["runtime"]}
    assert set(config["archives"])=={"runtime"}
    token=os.environ.get("GITHUB_TOKEN","")
    assert token, "read-only repository/artifact token is required"
    inputs=provider.Inputs(config,ROOT,WORK/"inputs",token)
    complete=False
    try:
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
        assert len(dependencies)==2
        for index,target in enumerate(scope["targets"],1):
            source=CONTEXT/module_path(target["module"],".lean")
            put(source,(ROOT/target["source_path"]).read_bytes());source.chmod(0o444)
            assert not source.with_suffix(".olean").exists()
            put(EVIDENCE/"target-sources"/(str(module_path(target["module"],".lean"))+".txt"),source.read_bytes())
            audit_name="ImportedAudit"+str(index)+".lean"
            put(CONTEXT/audit_name,(ROOT/target["audit_path"]).read_bytes())
            put(EVIDENCE/(audit_name+".txt"),(ROOT/target["audit_path"]).read_bytes())
        assert not list(CONTEXT.rglob("*.trace"))
        assert not list(CONTEXT.rglob("kernel-replay-ok.json"))
        record("dependency-context.json",{
            "status":"RESTORED_ORIGINAL_ACCEPTED_CONTEXT","mode":"standalone",
            "head":git("rev-parse","HEAD").decode().strip(),"scope_sha256":digest(SCOPE),
            "closure_sha256":digest(CLOSURE),"intake_sha256":digest(INTAKE),
            "dependencies":dependencies,"toolchain":toolchain,"standard_imports":standard,
            "checker_source_commit":closure["runtime"]["checker_commit"],
            "old_module_count":2,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":4,"lake_trace_synthesized":False,"ledger_written":False})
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
        assert self.bound["old_module_count"]==2 and len(self.bound["dependencies"])==2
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
        print("R95_HEAD117_STAGE "+json.dumps({"name":name,**receipt}),flush=True)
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
                "original_source_packet_commit":self.scope["source_commit"],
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
            print("R95_HEAD117_MODULE_ACCEPTED "+json.dumps(accepted),flush=True)
        self.require_integrity()
        assert len(self.receipts)==6 and len(self.accepted)==2
        assert set(self.accepted)==set(EXPECTED_MODULES)
        assert [e for t in self.scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
        preflight()
        record("accepted-targets.json",{"status":"STANDALONE_ACCEPTED_ALL_TARGETS",
            "mode":"standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit",
            "source_commit":git("rev-parse","HEAD").decode().strip(),
            "original_source_packet_commit":self.scope["source_commit"],
            "modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3,
            "strict_compilations":2,"official_same_object_replays":2,"native_processes":6,
            "old_source_object_files_unchanged":4,"old_module_builds":0,"old_module_replays":0,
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
        status="STANDALONE_ACCEPTED_ALL_TARGETS"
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
    for index in range(1,3):
        path=CONTEXT/("ImportedAudit"+str(index)+".lean")
        if path.is_file(): put(EVIDENCE/"actual-imported-audits"/(path.name+".txt"),path.read_bytes())
    for name in CONTROL_FILES:
        path=HERE/name
        if path.is_file(): put(EVIDENCE/"controls"/name,path.read_bytes())
    if CONTEXT.is_dir():
        record("actual-context-inventory.json",{
            "files":{str(p.relative_to(CONTEXT)):file_binding(p) for p in sorted(CONTEXT.rglob("*")) if p.is_file()},
            "context_artifact_name":"serotine95-alignment-inverse-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-alignment-inverse-preflight.log","r95-alignment-inverse-preparation.log","r95-alignment-inverse-native.log"):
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
    bundle=TEMP/"r95-alignment-inverse-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_HEAD117_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw),"mode":"standalone"}),flush=True)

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
