#!/usr/bin/env python3
"""Inactive fixed gate: width19 OtherCenters and Complete; two modules, three endpoints, eight original imports."""
from pathlib import Path, PurePosixPath
import base64, hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, stat, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-head749-filter-arithmetic-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-head749-filter-arithmetic-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"INTAKE.json"
CLOSURE=HERE/"minimal-dependency-closure.json"
PROJECT=HERE/"PROJECT_CLOSURE.json"
LEGACY=HERE/"LEGACY_IMPORTS.json"
SOURCE_PACKET="research/checkpoints/serotine95-head749-filter-arithmetic3-gate"
BRANCH="research/serotine95-width19-all-centers-20261224"
WORKFLOW=".github/workflows/research-serotine95-head749-filter-arithmetic.yml"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
EXPECTED_MODULES=[
 "P196.Actual196NongrowthAdjacency.OuterElevenNineOtherCentersWidthNineteenExclusion",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineWidthNineteenExclusion"
]
EXPECTED_ENDPOINTS=[
 "P196.Actual196NongrowthAdjacency.OuterElevenNineOtherCentersWidthNineteenExclusion.other_centers_width_nineteen_terminal_high",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineOtherCentersWidthNineteenExclusion.other_centers_terminal_low_width_ne_nineteen",
 "P196.Actual196NongrowthAdjacency.OuterElevenNineWidthNineteenExclusion.ninth_prefix_terminal_low_width_ne_nineteen"
]
WIDTH19="P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion"
WIDTH19_EXPECTED=json.loads(r"""{"module":"P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion","run_id":51861214952,"run_attempt":1,"source_commit":"8ea031deef3098ca62434be9bf831b03abeea616","original_source_packet_commit":"503c953357b22c6bb627cc790e5b2867af1ef983","target_index":1,"source":{"bytes":8460,"sha256":"d81850239af49b85d96a6e9be4712c05f7aca52e76efb9ff0e98e495198a9bf1","git_blob":"96ec12a211e16ca02ff509417b782c9393e6f211"},"audit":{"bytes":1303,"sha256":"301248f9be0b32c2a367541e57436ca45afc0dcec77fe7f1dad170418cb42b73","git_blob":"963ea4e4f7ca1707a9e36aecb18be34939942e8c"},"imports":["P196.Foundations.LychrelDigitSums"],"source_imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion.sixteen_tail_width_nineteen_terminal_high","P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion.sixteen_tail_terminal_low_width_ne_nineteen"]}""")
WIDTH19_OBJECT=json.loads(r"""{"bytes":311424,"sha256":"84a030cc275826d69ad74537ea699570b345089fdde3a405d32a8d8270e585e6"}""")
WIDTH19_ORIGINAL=json.loads(r"""{"run_id":51861214952,"run_attempt":1,"job_id":160336400045,"head_sha":"8ea031deef3098ca62434be9bf831b03abeea616","conclusion":"success","artifact_id":17876609783,"artifact_bytes":7974468,"artifact_sha256":"13b0636dd7afab7494bcfe2a5ee90017cf44dae021c0d85ac71e3ddf39ab0c91","original_acceptance_commit":"547d8d0a2788e67ec523115ac27c17c2e88b1efc","original_acceptance_path":"research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51861214952-1/ORIGINAL_ACCEPTANCE.json","original_acceptance_bytes":66765,"original_acceptance_git_blob":"fc2f42278622a8119306241354b14ee09c0ca806","original_acceptance_sha256":"d2c8b125e581d7a6b3795be15befe7fdf63794395563fda4c08545d8620a2675","object":{"bytes":311424,"sha256":"84a030cc275826d69ad74537ea699570b345089fdde3a405d32a8d8270e585e6"},"authority":"Root original acceptance handoff; no original log or artifact requested by this preparation"}""")
ADDITIONAL_MODULES=[WIDTH19]
ORIGINAL_STANDALONE_CACHE={}
ORIGINAL_OLD_MODULES=[
 "P196.Foundations.LychrelDigitSums",
 "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
 "P196.Agent1PeriodicEighteenReturn.RunAncestry",
 "P196.Direct196Nongrowth.OuterOneSupportScalar",
 "P196.Direct196Nongrowth.OuterOneSupportWitness",
 "P196.Direct196Nongrowth.OuterOneSupport",
 "P196.Actual196NongrowthAdjacency.OuterThreeBound"
]
EXPECTED_OLD_MODULES=ORIGINAL_OLD_MODULES+[WIDTH19]
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"
PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
ADAPTER_SHA="728ba3a199d6aa506a8d4cb83e15c3902930156197f1cac152dfc05f0e00d1dd"
ADAPTER_BYTES=17907
TARGET_DESCRIPTOR_SHA="ff813c4fafe77f2ee6da0b9bd255ea5dedb26a36a2ab2eb25ccfa6af12377080"
INPUT_PINS={
 "PROJECT_CLOSURE.json": {
  "bytes": 11973,
  "sha256": "7a6ea2c2c36331c70ade4fb1ecfc2691d1de5abc577a6f3a6c987c3f2af885e8"
 },
 "LEGACY_IMPORTS.json": {
  "bytes": 68229,
  "sha256": "1786cc7359b8320e16486e4d11d2afd5456e2fcadbaa16645ad654c4dc8c91c8"
 },
 "FULL_TYPE_INVENTORY.json": {
  "bytes": 1455,
  "sha256": "8fbebbab557ec03e15dcf7fcc10925cf18d766245f52eefa9da4b0fff3bdef6f"
 },
 "ORIGINAL_GIT_BINDINGS.json": {
  "bytes": 26189,
  "sha256": "9b828d1c3fb168bd3c3367d32057c6f5a979f01a32de4945b7d01c8dbe2d3be9"
 },
 "INTAKE.json": {
  "bytes": 3226,
  "sha256": "4ce7b644c15c1712718c1cf087b91752cbc35c5cabfa1a7060e18aeb4765b434"
 },
 "WIDTH19_INTAKE.json": {
  "bytes": 11994,
  "sha256": "7f16e1443ed2b6ebab6b0f23d04c494045ca68c01302728da961e590c943cdb8"
 },
 "ORIGINAL_SEVEN_PROJECT_CLOSURE.json": {
  "bytes": 8421,
  "sha256": "bac0a334ef5f018b7c6f6ee7968871366174f293afa5a0799f40090dc1286ee6"
 }
}
CONTROL_PATHS=("tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
 "lean/lakefile.toml","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml")
CONTROL_FILES=[
 "original_intake_descriptors/WIDTH19_INTAKE_CONTRACT.json",
 "original_intake_descriptors/WIDTH19_EXPECTED_MODULE_BINDING.json",
 "ALL_CENTERS_READER_REUSE.json",
 "ALL_CENTERS_METADATA_READER_AUDIT.json",
 "WIDTH19_INTAKE.json",
 "ORIGINAL_SEVEN_PROJECT_CLOSURE.json",
 "reviews/OtherCenters.COMBINED_REVIEW.json",
 "reviews/Complete.COMBINED_REVIEW.json",
 "ALL_CENTERS_SOURCE_API_BINDINGS.json",
 "ALL_CENTERS_CONTROL_DELTA.json",
 "ALL_CENTERS_FUNCTION_BINDINGS.json",
 "ALL_CENTERS_STATIC_CHECKS.json",
 "ALL_CENTERS_PREPARATION_MANIFEST.json",
 "scope.json",
 "PROJECT_CLOSURE.json",
 "LEGACY_IMPORTS.json",
 "FULL_TYPE_INVENTORY.json",
 "ORIGINAL_GIT_BINDINGS.json",
 "INTAKE.json",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "original-import-cache-manifest.json",
 "original-outer-three-manifest.json",
 "original-r17-control.json",
 "original_provider.py",
 "prepare_head749_filter_arithmetic_gate.py",
 "restore_existing_head312_imports.py",
 "research-serotine95-head749-filter-arithmetic.yml.txt",
 "reviews/Width19.COMBINED_REVIEW.json",
 "WIDTH19_CONTROL_DELTA.json",
 "WIDTH19_FUNCTION_BINDINGS.json",
 "WIDTH19_STATIC_CHECKS.json",
 "READINESS.json",
 "CONTROL_REVIEW_CONTRACT.json",
 "CHECKPOINT.md"
]
EXECUTABLE_INPUT_FILES=(
 "PROJECT_CLOSURE.json",
 "LEGACY_IMPORTS.json",
 "FULL_TYPE_INVENTORY.json",
 "ORIGINAL_GIT_BINDINGS.json",
 "INTAKE.json",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "original-import-cache-manifest.json",
 "original-outer-three-manifest.json",
 "original-r17-control.json",
 "original_provider.py",
 "prepare_head749_filter_arithmetic_gate.py",
 "restore_existing_head312_imports.py",
 "research-serotine95-head749-filter-arithmetic.yml.txt",
 "reviews/Width19.COMBINED_REVIEW.json",
 "WIDTH19_INTAKE.json",
 "ORIGINAL_SEVEN_PROJECT_CLOSURE.json",
 "reviews/OtherCenters.COMBINED_REVIEW.json",
 "reviews/Complete.COMBINED_REVIEW.json")
FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}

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

def canonical_json(value):
    return json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode()


def load_scope(armed=True):
    scope=json.loads(SCOPE.read_text())
    assert scope["schema"]=="p196-r95-width19-all-centers-fixed-two-three-scope-v1"
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert sha(canonical_json(scope["targets"]))==TARGET_DESCRIPTOR_SHA
    assert scope["new_module_count"]==2 and scope["new_endpoint_count"]==3
    assert scope["old_module_count"]==8 and scope["new_native_stages"]==6
    assert scope["pending119_dependencies"]==[] and scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    assert scope["target_sources_unchanged"] is True and scope["legacy_original_receipt_binding"] is True
    assert scope["mode"]=="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit"
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert scope["status"]=="FROZEN", "BLOCKED: width19 all-centers scope is not frozen"
        assert scope["source_api_review"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert is_hex(scope["activation_base"],40) and is_hex(scope["source_commit"],40)
        assert isinstance(scope["root_control_review"],dict), "BLOCKED: root control review is pending"
        assert scope["authentic_original_receipt_binding"] is True
        assert scope["original_width19_custody_ready"] is True, "BLOCKED: original center16 custody and intake pending"
        assert scope["pending_original_custody_modules"]==[]
    return scope


def review_bytes(pin):
    assert is_hex(pin["commit"],40) and is_hex(pin["sha256"],64) and is_hex(pin["git_blob"],40)
    origin=pin["commit"]+":"+str(relative(pin["path"]))
    raw=git("show",origin)
    assert len(raw)==pin["bytes"] and sha(raw)==pin["sha256"]
    assert git("rev-parse",origin).decode().strip()==pin["git_blob"]
    if pin.get("local_file") is not None:
        path=HERE/relative(pin["local_file"])
        assert path.read_bytes()==raw
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==pin["git_blob"]
    return raw


def bind_control_review(pin,scope,label):
    raw=review_bytes(pin)
    review=json.loads(raw)
    assert review["schema"]=="p196-r95-head312-fourth-incoming-control-review-v1"
    assert review["status"]=="CONTROL_SOURCE_PASS_NATIVE_PENDING"
    assert review["reviewed_commit"]==scope["source_commit"]
    assert review["new_module_count"]==2 and review["new_endpoint_count"]==3
    assert review["old_module_count"]==8 and review["new_native_stages"]==6
    assert review["target_descriptor_sha256"]==TARGET_DESCRIPTOR_SHA
    assert review["source_api_reviews_preserved"] is True and review["source_audit_changed"] is False
    assert review["blockers"]==[]
    expected={
        "controller":"prepare_head749_filter_arithmetic_gate.py",
        "adapter":"restore_existing_head312_imports.py",
        "workflow":"research-serotine95-head749-filter-arithmetic.yml.txt",
        "project_closure":"PROJECT_CLOSURE.json",
        "original_import_bindings":"LEGACY_IMPORTS.json"}
    for role,name in expected.items():
        item=review[role]
        path=HERE/name
        tracked=str(path.relative_to(ROOT))
        assert item["path"]==tracked
        check(path,item["sha256"],item["bytes"])
        assert git("rev-parse",scope["source_commit"]+":"+tracked).decode().strip()==item["git_blob"]
        assert git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()
    put(EVIDENCE/"controls"/("actual-"+label+"-control-review.json"),raw)


def preflight():
    scope=load_scope()
    assert os.environ.get("GITHUB_ACTIONS")=="true"
    assert os.environ.get("GITHUB_REPOSITORY")=="taco-jpg/p196-algorithm"
    assert os.environ.get("GITHUB_EVENT_NAME")=="push"
    assert os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH
    assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
    assert os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()
    assert "LEAN4CHECKER" not in os.environ
    assert str(HERE.relative_to(ROOT))==SOURCE_PACKET
    reviews=[t["original_source_review"] for t in scope["targets"]]
    control_reviews=[("root",scope["root_control_review"])]
    if scope["independent_control_review"] is not None:
        control_reviews.append(("independent",scope["independent_control_review"]))
    commits={scope["source_commit"],scope["activation_base"]}
    commits.update(t[role+"_origin_commit"] for t in scope["targets"] for role in ("source","audit"))
    commits.update(pin["commit"] for pin in reviews)
    commits.update(pin["commit"] for _,pin in control_reviews)
    for commit in sorted(commits):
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
    check(HERE/"restore_existing_head312_imports.py",ADAPTER_SHA,ADAPTER_BYTES)
    for name,pin in INPUT_PINS.items():
        check(HERE/name,pin["sha256"],pin["bytes"])
    allowed_workflows={"research-serotine95-head749-filter-arithmetic.yml","research-serotine95-metadata.yml"}
    assert all(p.name in allowed_workflows for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    assert (ROOT/WORKFLOW).read_bytes()==(HERE/"research-serotine95-head749-filter-arithmetic.yml.txt").read_bytes()
    paths=git("diff","--name-only",base,"HEAD").decode().splitlines()
    assert all(p.startswith(SOURCE_PACKET+"/") or p==WORKFLOW for p in paths)
    original_scope=json.loads(git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/scope.json"))
    assert {k:v for k,v in original_scope.items() if k not in FREEZE_FIELDS}=={
        k:v for k,v in scope.items() if k not in FREEZE_FIELDS}
    for name in EXECUTABLE_INPUT_FILES:
        path=HERE/name
        assert git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/"+name)==path.read_bytes()
    for label,pin in control_reviews:
        bind_control_review(pin,scope,label)
    project=json.loads(PROJECT.read_text())
    legacy=json.loads(LEGACY.read_text())
    assert project["schema"]=="p196-r95-width19-all-centers-project-closure-v1"
    assert project["old_module_count"]==8 and project["new_module_count"]==2
    assert project["new_endpoint_count"]==3 and project["new_native_stages"]==6
    assert project["project_order"]==EXPECTED_OLD_MODULES+EXPECTED_MODULES
    assert [x["module"] for x in project["old_modules"]]==EXPECTED_OLD_MODULES
    assert project["new_modules"]==[
        {k:t[k] for k in ("module","imports","endpoints")} for t in scope["targets"]]
    assert project["unselected_dependencies"]==[] and project["native_reexecution_of_old"]==0
    seen=set()
    for node in project["old_modules"]+project["new_modules"]:
        deps=[n for n in node["imports"] if n.startswith("P196.")]
        assert project["project_edges"][node["module"]]==deps
        assert set(deps)<=seen
        seen.add(node["module"])
    assert seen==set(EXPECTED_OLD_MODULES+EXPECTED_MODULES)
    assert legacy["old_modules"]==ORIGINAL_OLD_MODULES[2:]
    original_project=json.loads((HERE/"ORIGINAL_SEVEN_PROJECT_CLOSURE.json").read_text())
    assert original_project["old_module_count"]==7
    assert original_project["old_modules"]==project["old_modules"][:7]
    assert original_project["project_order"][:7]==ORIGINAL_OLD_MODULES
    assert project["old_modules"][7]["module"]==WIDTH19
    assert project["old_modules"][7]["source_bytes"]==WIDTH19_EXPECTED["source"]["bytes"]
    assert project["old_modules"][7]["source_sha256"]==WIDTH19_EXPECTED["source"]["sha256"]
    assert project["old_modules"][7]["object_bytes"]==WIDTH19_OBJECT["bytes"]
    assert project["old_modules"][7]["object_sha256"]==WIDTH19_OBJECT["sha256"]
    width19_spec(scope)
    bindings=json.loads((HERE/"ORIGINAL_GIT_BINDINGS.json").read_text())
    assert bindings["schema"]=="p196-head312-original-git-bindings-v1"
    assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==59
    for item in bindings["grafts"]:
        path=HERE/relative(item["path"])
        assert path.is_file() and path.stat().st_size==item["bytes"]
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==item["git_blob"]
        if item["sha256"] is not None:
            check(path,item["sha256"],item["bytes"])
    for index,target in enumerate(scope["targets"]):
        for role in ("source","audit"):
            path=ROOT/relative(target[role+"_path"])
            check(path,target[role+"_sha256"],target[role+"_bytes"])
            origin=target[role+"_origin_commit"]+":"+str(relative(target[role+"_origin_path"]))
            assert git("rev-parse",origin).decode().strip()==target[role+"_git_blob"]
            assert git("show",origin)==path.read_bytes()
        body=(ROOT/target["source_path"]).read_text()
        audit=(ROOT/target["audit_path"]).read_text()
        assert [s.strip()[7:] for s in body.splitlines() if s.strip().startswith("import ")]==target["imports"]
        assert [s.strip()[7:] for s in audit.splitlines() if s.strip().startswith("import ")]==[target["module"]]
        assert re.findall(r"(?m)^#print axioms (.+)$",body)==target["source_axiom_commands"]
        assert re.findall(r"(?m)^#print axioms (.+)$",audit)==target["audit_axiom_commands"]
        assert target["source_axiom_commands"]==target["audit_axiom_commands"]==target["endpoints"]
        assert target["source_axiom_commands"]==target["audit_axiom_commands"]
        assert len(re.findall(r"(?m)^example\b",audit))==target["explicit_imported_types"]==len(target["endpoints"])
        reviewed=json.loads(review_bytes(target["original_source_review"]))
        assert index in (0,1)
        assert reviewed["schema"]=="p196-independent-source-api-review-v1"
        assert reviewed["status"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert reviewed["reviewed_commit"]==target["source_origin_commit"]
        assert reviewed["module"]==target["module"] and reviewed["endpoints"]==target["endpoints"]
        assert reviewed["blockers"]==[] and reviewed["checks_failed"]==0
        assert reviewed["native_acceptance"] is False
        assert reviewed["full_expanded_audit_matches_public_type_byte_for_byte"] is True
        for role in ("source","audit"):
            entry=reviewed[role]
            assert entry["commit"]==target[role+"_origin_commit"]
            assert entry["path"]==target[role+"_origin_path"]
            assert entry["bytes"]==target[role+"_bytes"] and entry["sha256"]==target[role+"_sha256"]
            assert entry["git_blob_sha1"]==target[role+"_git_blob"]
        public={}
        for match in re.finditer(r"(?m)^theorem ([A-Za-z0-9_]+)\b",body):
            name=target["module"]+"."+match.group(1)
            assert name not in public
            end=body.index(":=",match.end())
            public[name]=body[match.end():end].strip()
        expanded={}
        examples=list(re.finditer(r"(?m)^example\b",audit))
        assert len(examples)==len(target["endpoints"])
        for name,match in zip(target["endpoints"],examples):
            end=audit.index(":=",match.end())
            expanded[name]=audit[match.end():end].strip()
        assert set(public)==set(target["endpoints"])
        assert reviewed["full_public_types"]==public
        assert reviewed["full_expanded_types"]==expanded
        assert public==expanded
    for name in CONTROL_FILES:
        put(EVIDENCE/"controls"/name,(HERE/name).read_bytes())
    record("preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "base":base,"scope_sha256":digest(SCOPE),"intake_sha256":digest(INTAKE),
        "closure_sha256":digest(CLOSURE),"project_closure_sha256":digest(PROJECT),
        "legacy_imports_sha256":digest(LEGACY),"adapter_sha256":ADAPTER_SHA,
        "canonical_verifier_sha256":digest(ROOT/"tools/verify.py"),
        "mode":"standalone","canonical_verifier_invoked":False,"changed_paths":paths,
        "original_source_reviews":reviews,"control_reviews":[{"role":label,**pin} for label,pin in control_reviews],
        "new_modules":EXPECTED_MODULES,"new_endpoints":EXPECTED_ENDPOINTS,
        "old_modules":EXPECTED_OLD_MODULES,"source_audit_edits":0})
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

def fetch_commit(commit):
    assert is_hex(commit,40)
    exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
    if not exists:
        subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)

def bound_origin(binding):
    assert isinstance(binding,dict)
    assert is_hex(binding["commit"],40) and is_hex(binding["git_blob"],40)
    assert is_hex(binding["sha256"],64) and type(binding["bytes"]) is int
    path=HERE/relative(binding["local_file"])
    check(path,binding["sha256"],binding["bytes"])
    fetch_commit(binding["commit"])
    origin=binding["commit"]+":"+str(relative(binding["path"]))
    assert git("rev-parse",origin).decode().strip()==binding["git_blob"]
    data=git("show",origin)
    assert data==path.read_bytes()
    return data

def width19_spec(scope):
    assert scope["original_width19_custody_ready"] is True, "BLOCKED: original center16 custody and intake are pending"
    slot=json.loads((HERE/"WIDTH19_INTAKE.json").read_text())
    assert slot["schema"]=="p196-r140-width19-original-intake-slot-v1"
    assert slot["status"]=="BOUND_ORIGINAL_STANDALONE_MODULE_INTAKE"
    assert slot["module"]==WIDTH19 and slot["expected"]==WIDTH19_EXPECTED
    assert slot["expected_object"]==WIDTH19_OBJECT
    assert isinstance(slot["descriptor_binding"],dict)
    assert slot["descriptor_binding"]["local_file"]=="original_intake_descriptors/WIDTH19_INTAKE_BOUND.json"
    spec=json.loads(bound_origin(slot["descriptor_binding"]))
    assert spec["schema"]=="p196-r95-original-standalone-module-intake-v1"
    assert spec["status"]=="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED"
    assert spec["expected"]==WIDTH19_EXPECTED
    assert spec["original_cohort_status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
    assert spec["trace"] is None and spec["canonical_replay_key"] is None
    assert spec["old_builds"]==spec["old_replays"]==0
    assert {key:spec["object"][key] for key in ("bytes","sha256")}==WIDTH19_OBJECT
    assert slot["archive"]==spec["archive"] and slot["intake_review"]==spec["intake_review"]
    archive=spec["archive"]
    assert archive["local_file"]=="original-width19-artifact.zip"
    assert spec["intake_review"]["local_file"]=="original-width19-intake-review.json"
    assert archive["format"]=="zip" and archive.get("storage_schema") is None
    assert archive["bytes"]==WIDTH19_ORIGINAL["artifact_bytes"]==7974468
    assert archive["sha256"]==WIDTH19_ORIGINAL["artifact_sha256"]
    assert is_hex(archive["git_blob"],40) and is_hex(archive["commit"],40)
    assert isinstance(archive["path"],str) and isinstance(archive["local_file"],str)
    assert is_hex(slot["carrier_commit"],40) and slot["carrier_commit"]==archive["commit"]
    metadata=spec["original_artifact_metadata"]
    assert isinstance(metadata,dict)
    expected_metadata={
        "artifact_id":WIDTH19_ORIGINAL["artifact_id"],
        "bytes":WIDTH19_ORIGINAL["artifact_bytes"],
        "sha256":WIDTH19_ORIGINAL["artifact_sha256"],
        "run_id":WIDTH19_ORIGINAL["run_id"],
        "job_id":WIDTH19_ORIGINAL["job_id"],
        "source_commit":WIDTH19_ORIGINAL["head_sha"],
        "raw_payload_status":"VERIFIED_ORIGINAL_BYTES"}
    for key,value in expected_metadata.items():
        assert metadata[key]==value
    for name in ("manifest","accepted_module","source_member","audit_member","object",
                 "dependency_context","run_identity","native_result","intake_review","cohort_receipt"):
        assert isinstance(spec[name],dict)
    for kind in ("stage_receipts","stage_logs","stage_started"):
        assert isinstance(spec[kind],list) and len(spec[kind])==3
    review=json.loads(bound_origin(spec["intake_review"]))
    assert slot["intake_review_schema"]=="p196-width19-original-byte-intake-review-v1"
    assert slot["intake_review_status"]=="ORIGINAL_BYTES_AND_THREE_NATIVE_RECEIPTS_VERIFIED"
    assert review["schema"]==slot["intake_review_schema"]
    assert review["status"]==slot["intake_review_status"]
    assert review["checks_failed"]==0 and review["blockers"]==[]
    assert isinstance(review["checks_passed"],int) and review["checks_passed"]>0
    for value in (WIDTH19,WIDTH19_ORIGINAL["run_id"],WIDTH19_EXPECTED["source"]["sha256"],
                  WIDTH19_OBJECT["sha256"]):
        assert contains_node(review,value)
    bound_origin(archive)
    return spec

def checked_member(bodies,pin):
    assert isinstance(pin,dict)
    name=str(relative(pin["member"]))
    assert name==pin["member"] and name in bodies
    assert type(pin["bytes"]) is int and is_hex(pin["sha256"],64)
    data=bodies[name]
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
    return data

def original_standalone_zip(spec):
    binding=spec["archive"]
    cache_key=(binding["commit"],binding["path"],binding["sha256"])
    if cache_key in ORIGINAL_STANDALONE_CACHE:
        return ORIGINAL_STANDALONE_CACHE[cache_key]
    raw=bound_origin(binding)
    assert len(raw)==binding["bytes"] and sha(raw)==binding["sha256"]
    bodies={};total=0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos=archive.infolist()
        assert 0<len(infos)<=512
        names=set()
        for info in infos:
            name=info.filename
            assert name and len(name.encode("utf-8"))<=512
            assert "\\" not in name and "\x00" not in name
            plain=name[:-1] if info.is_dir() else name
            assert str(relative(plain))==plain and ".git" not in PurePosixPath(plain).parts
            assert name not in names;names.add(name)
            assert not info.flag_bits&1
            assert info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
            mode=stat.S_IFMT(info.external_attr>>16)
            assert mode in (0,stat.S_IFREG,stat.S_IFDIR)
            if info.is_dir():
                assert info.file_size==0
                continue
            assert mode!=stat.S_IFDIR and 0<=info.file_size<=64*1024**2
            total+=info.file_size
            assert total<=256*1024**2
            data=archive.read(info)
            assert len(data)==info.file_size
            bodies[name]=data
    assert spec["manifest"]["member"]=="artifact-bindings.json"
    manifest=json.loads(checked_member(bodies,spec["manifest"]))
    assert manifest["head"]==spec["expected"]["source_commit"] and manifest["mode"]=="standalone"
    pins=manifest["files"]
    assert set(bodies)==set(pins)|{"artifact-bindings.json"}
    for name,pin in pins.items():
        assert str(relative(name))==name
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    ORIGINAL_STANDALONE_CACHE[cache_key]=(raw,bodies)
    return raw,bodies

def restore_additional_module(spec,closure,old):
    expected=spec["expected"];module=expected["module"]
    assert module in ADDITIONAL_MODULES and module not in old
    assert all(m in old for m in expected["imports"]), "original dependency restoration order"
    raw,bodies=original_standalone_zip(spec)
    index=expected["target_index"];prefix=str(index).zfill(2)
    source_name="actual-target-files/"+str(module_path(module,".lean"))
    object_name="actual-target-files/"+str(module_path(module,".olean"))
    assert spec["source_member"]["member"]==source_name
    assert spec["object"]["member"]==object_name
    assert spec["audit_member"]["member"]=="actual-imported-audits/ImportedAudit"+str(index)+".lean.txt"
    assert spec["accepted_module"]["member"]=="accepted-modules/"+module+".json"
    assert spec["dependency_context"]["member"]=="dependency-context.json"
    assert spec["run_identity"]["member"]=="actual-run-identity.json"
    assert spec["native_result"]["member"]=="native-attempt-result.json"
    source=checked_member(bodies,spec["source_member"])
    audit=checked_member(bodies,spec["audit_member"])
    obj=checked_member(bodies,spec["object"])
    for role,data in (("source",source),("audit",audit)):
        assert len(data)==expected[role]["bytes"] and sha(data)==expected[role]["sha256"]
        actual_blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        assert actual_blob==expected[role]["git_blob"]
    assert [line.strip()[7:] for line in source.decode().splitlines()
            if line.strip().startswith("import ")]==expected["source_imports"]
    assert len(re.findall(r"(?m)^example\b",audit.decode()))==len(expected["endpoints"])
    assert re.findall(r"(?m)^#print axioms (.+)$",audit.decode())==expected["endpoints"]
    object_pin={"bytes":len(obj),"sha256":sha(obj)}
    accepted=json.loads(checked_member(bodies,spec["accepted_module"]))
    dep=json.loads(checked_member(bodies,spec["dependency_context"]))
    identity=json.loads(checked_member(bodies,spec["run_identity"]))
    outcome=json.loads(checked_member(bodies,spec["native_result"]))
    head=expected["source_commit"]
    assert identity["source_commit"]==head
    assert identity["github_run_id"]==str(expected["run_id"]) and identity["github_run_attempt"]=="1"
    assert identity["mode"]=="standalone"
    assert identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False
    assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE" and accepted["module"]==module
    assert accepted["source_commit"]==head
    assert accepted["original_source_packet_commit"]==expected["original_source_packet_commit"]
    assert accepted["source_sha256"]==expected["source"]["sha256"]
    assert accepted["source_bytes"]==expected["source"]["bytes"]
    assert accepted["object"]==object_pin and accepted["endpoints"]==expected["endpoints"]
    assert accepted["explicit_imported_types"]==len(expected["endpoints"])
    assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
    assert accepted["old_module_builds"]==accepted["old_module_replays"]==0
    assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
    assert dep["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dep["head"]==head
    assert dep["old_module_count"]==len(dep["dependencies"])
    assert dep["old_builds"]==dep["old_replays"]==dep["new_tool_builds"]==0
    assert dep["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for name,item in old.items():
        if name in dep["dependencies"]:
            for role in ("source","object"):
                assert dep["dependencies"][name][role]=={
                    "bytes":item[role+"_bytes"],"sha256":item[role+"_sha256"]}
    for role,item in closure["toolchain"].items():
        assert dep["toolchain"][role]["sha256"]==item["sha256"]
    assert accepted["checker"]==dep["toolchain"]["checker"]
    assert accepted["dependency_context_sha256"]==sha(checked_member(bodies,spec["dependency_context"]))
    assert {v["module"]:v["sha256"] for v in dep["standard_imports"]}=={
        v["module"]:v["sha256"] for v in closure["standard_imports"]}
    direct={m:{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]}
        for m in expected["imports"]}
    receipts=[];logs={}
    for i,kind in enumerate(("compile","replay","audit")):
        name=prefix+"-"+kind
        pin=spec["stage_receipts"][i];logpin=spec["stage_logs"][i];started_pin=spec["stage_started"][i]
        assert pin["member"]=="stages/"+name+".json"
        assert logpin["member"]=="logs/"+name+".log"
        assert started_pin["member"]=="stages/"+name+".started.json"
        raw_stage=checked_member(bodies,pin)
        stage=json.loads(raw_stage);started=json.loads(checked_member(bodies,started_pin))
        log=checked_member(bodies,logpin)
        assert stage["status"]=="PASS" and stage["returncode"]==0
        assert stage["module"]==module and stage["kind"]==kind
        assert stage["timed_out"] is False and stage["interrupted"] is False
        assert stage["failure"] is None and stage["warning_seen"] is False
        assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1
        assert 0<=stage["elapsed_seconds"]<=BUDGET and 0<=stage["aggregate_wall_seconds"]<=BUDGET
        assert stage["dependency_context_sha256"]==accepted["dependency_context_sha256"]
        assert stage["direct_dependency_bindings"]==direct
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["source_hashes_before"][module]==expected["source"]["sha256"]
        assert stage["object_hashes_after"][module]==object_pin
        for other,pin_before in stage["object_hashes_before"].items():
            if other!=module:
                assert stage["object_hashes_after"][other]==pin_before
        if kind=="compile":
            assert stage["object_hashes_before"][module] is None
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"-o",
                str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["checker"]["path"],"-v",module]
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"ImportedAudit"+str(index)+".lean"]
        assert stage["command"]==expected_command
        for key in ("command","cwd","environment","module","kind","source_hashes_before",
                    "object_hashes_before","direct_dependency_bindings"):
            assert started[key]==stage[key]
        assert started["source_sha256"]==expected["source"]["sha256"]
        assert 0<started["timeout_seconds"]<=BUDGET
        assert stage["environment"]["LEAN_PATH"]==stage["cwd"]
        for key in ("LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"):
            assert stage["environment"][key]=="1"
        assert stage["log_sha256"]==sha(log)
        assert not re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",log.decode("utf-8"))
        receipts.append({"name":name,"sha256":sha(raw_stage),"status":"PASS"})
        logs[kind]=log.decode("utf-8")
    assert accepted["stage_receipts"]==receipts
    compile_axioms=observed_axioms(logs["compile"])
    audit_axioms=observed_axioms(logs["audit"])
    assert set(compile_axioms)==set(expected["endpoints"])
    assert compile_axioms==audit_axioms==accepted["observed_axioms"]
    assert outcome["status"] in ("FAILED","STANDALONE_ACCEPTED_ALL_TARGETS")
    assert outcome["status"]==spec["original_cohort_status"]
    assert module in outcome["completed_modules"]
    assert outcome["produced_objects"][module]==object_pin
    assert outcome["native_stage_count"]==len(outcome["receipts"])>=3*index
    assert outcome["receipts"][3*(index-1):3*index]==receipts
    cohort_present="accepted-targets.json" in bodies
    if cohort_present:
        assert isinstance(spec["cohort_receipt"],dict)
        assert spec["cohort_receipt"]["member"]=="accepted-targets.json"
        cohort=json.loads(checked_member(bodies,spec["cohort_receipt"]))
        assert cohort["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
        assert cohort["source_commit"]==head
        if "original_source_packet_commits" in cohort:
            assert "original_source_packet_commit" not in cohort
            source_origins=cohort["original_source_packet_commits"]
            assert isinstance(source_origins,dict)
            assert set(source_origins)==set(cohort["modules"])
            assert all(is_hex(origin,40) for origin in source_origins.values())
            assert source_origins[module]==expected["original_source_packet_commit"]
            for original_module,original_receipt in cohort["modules"].items():
                assert original_receipt["original_source_packet_commit"]==source_origins[original_module]
        else:
            assert cohort["original_source_packet_commit"]==expected["original_source_packet_commit"]
            for original_receipt in cohort["modules"].values():
                assert original_receipt["original_source_packet_commit"]==cohort["original_source_packet_commit"]
        assert cohort["modules"][module]==accepted
        assert cohort["endpoint_count"]==cohort["explicit_imported_types"]
        assert cohort["endpoint_count"]==sum(len(v["endpoints"]) for v in cohort["modules"].values())
        assert cohort["old_module_builds"]==cohort["old_module_replays"]==0
        assert cohort["canonical_verifier_invoked"] is False and cohort["canonical_replay_ledger_used"] is False
    else:
        assert spec["cohort_receipt"] is None
    if outcome["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS":
        assert cohort_present
    review_raw=bound_origin(spec["intake_review"])
    assert isinstance(json.loads(review_raw),dict)
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(module,suffix)
        put(dest,data);dest.chmod(0o444)
    record_name="original-additional/"+module
    put(EVIDENCE/"original-inputs"/Path(spec["archive"]["local_file"]).name,raw)
    put(EVIDENCE/record_name/"intake-review.json",review_raw)
    selected=[spec[n] for n in ("manifest","accepted_module","source_member","audit_member",
        "dependency_context","run_identity","native_result")]
    selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]
    if spec["cohort_receipt"] is not None: selected.append(spec["cohort_receipt"])
    for pin in selected:
        put(EVIDENCE/record_name/relative(pin["member"]),checked_member(bodies,pin))
    record("original-additional-restoration/"+module+".json",{
        "status":"RESTORED_ORIGINAL_STANDALONE_ACCEPTED_MODULE",
        "module":module,"original_run_id":expected["run_id"],"original_head":head,
        "original_cohort_status":outcome["status"],"archive_sha256":sha(raw),
        "manifest_sha256":spec["manifest"]["sha256"],
        "accepted_module_sha256":spec["accepted_module"]["sha256"],
        "source":{"bytes":len(source),"sha256":sha(source)},"object":object_pin,
        "original_stage_receipts":receipts,"observed_axioms":audit_axioms,
        "selected_endpoints":expected["endpoints"],"canonical_replay_key":None,"trace":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_historical_modules_not_restored":True,"ledger_written":False})
    return {"module":module,"source_bytes":len(source),"source_sha256":sha(source),
        "object_bytes":len(obj),"object_sha256":sha(obj)}

def prepare():
    scope=preflight()
    closure=json.loads(CLOSURE.read_text())
    intake=json.loads(INTAKE.read_text())
    project=json.loads(PROJECT.read_text())
    legacy=json.loads(LEGACY.read_text())
    original_project=json.loads((HERE/"ORIGINAL_SEVEN_PROJECT_CLOSURE.json").read_text())
    assert original_project["old_modules"]==project["old_modules"][:7]
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    old=restore_original_imports(closure,intake)
    assert set(old)=={FOUNDATION,PREFIX}
    check(HERE/"restore_existing_head312_imports.py",ADAPTER_SHA,ADAPTER_BYTES)
    spec=importlib.util.spec_from_file_location("r95_existing_head312_imports",
        HERE/"restore_existing_head312_imports.py")
    adapter=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    extra=adapter.restore(HERE,CONTEXT,EVIDENCE,original_project,legacy,{
        "sha":sha,"check":check,"put":put,"git":git,"module_path":module_path,
        "observed_axioms":observed_axioms,"allowed":ALLOWED,"root":ROOT})
    assert not (set(old)&set(extra)) and set(extra)==set(ORIGINAL_OLD_MODULES[2:])
    old.update(extra)
    assert set(old)==set(ORIGINAL_OLD_MODULES)
    record("original-five-additional-imports.json",{
        "status":"REUSED_FIVE_ORIGINAL_INPUT_OBJECTS","generated_restoration_receipt":True,
        "selected_modules":ORIGINAL_OLD_MODULES[2:],"project_closure_sha256":digest(PROJECT),
        "legacy_imports_sha256":digest(LEGACY),"adapter_sha256":ADAPTER_SHA,
        "provenance":{m:extra[m]["restoration_provenance"] for m in ORIGINAL_OLD_MODULES[2:]},
        "original_receipts_preserved_byte_for_byte":True,"new_compilations":0,"new_replays":0,
        "new_mathematical_credit":0,"original_trace_provenance_retained":True,
        "context_trace_written":False,"ledger_written":False})
    assert WIDTH19 not in old
    assert not (CONTEXT/module_path(WIDTH19,".lean")).exists()
    assert not (CONTEXT/module_path(WIDTH19,".olean")).exists()
    old[WIDTH19]=restore_additional_module(width19_spec(scope),closure,old)
    assert set(old)==set(EXPECTED_OLD_MODULES)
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
        assert len(dependencies)==8 and set(dependencies)==set(EXPECTED_OLD_MODULES)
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
            "project_closure_sha256":digest(PROJECT),"legacy_imports_sha256":digest(LEGACY),
            "adapter_sha256":ADAPTER_SHA,"original_input_provenance":project["old_modules"],
            "dependencies":dependencies,"toolchain":toolchain,"standard_imports":standard,
            "checker_source_commit":closure["runtime"]["checker_commit"],
            "old_module_count":8,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":16,"lake_trace_synthesized":False,"ledger_written":False})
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
        assert self.bound["old_module_count"]==8 and len(self.bound["dependencies"])==8
        assert self.bound["project_closure_sha256"]==digest(PROJECT)
        assert self.bound["legacy_imports_sha256"]==digest(LEGACY) and self.bound["adapter_sha256"]==ADAPTER_SHA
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
            if module=="Std":
                originals=[item for item in self.bound["standard_imports"] if item["module"]=="Std"]
                assert len(originals)==1
                item=originals[0]
                path=Path(self.lean).parent.parent/"lib/lean"/module_path("Std",".olean")
                assert item["path"]==str(path)
                assert item["sha256"]=="7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"
                check(path,item["sha256"])
                result[module]=file_binding(path)
                continue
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
            "old_source_object_files_unchanged":16,"old_module_builds":0,"old_module_replays":0,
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
            "context_artifact_name":"serotine95-head749-filter-arithmetic-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-head749-filter-arithmetic-preflight.log","r95-head749-filter-arithmetic-preparation.log","r95-head749-filter-arithmetic-native.log"):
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
    bundle=TEMP/"r95-head749-filter-arithmetic-evidence.tar.gz"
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
