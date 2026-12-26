#!/usr/bin/env python3
"""Inactive repair gate: ParentBitZero only; one module/two endpoints, original Foundation + accepted SixZero import objects."""
from pathlib import Path, PurePosixPath
import base64, hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-ten-thirteen-parent-bits-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-ten-thirteen-parent-bits-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"INTAKE.json"
CLOSURE=HERE/"minimal-dependency-closure.json"
PROJECT=HERE/"PROJECT_CLOSURE.json"
SOURCE_PACKET="research/checkpoints/serotine95-ten-thirteen-parent-bits-native-gate"
BRANCH="research/serotine95-ten-thirteen-parent-bits-native-20261224"
WORKFLOW=".github/workflows/research-serotine95-ten-thirteen-parent-bits.yml"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
SIX_ZERO="P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction"
EXPECTED_MODULES=[
  "P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero"
]
EXPECTED_ENDPOINTS=[
  "P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero.actual196_row_cannot_have_ten_thirteen_fifteen_zero_or_nine_prefix",
  "P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero.actual196_affine_parent_first_bit_zero"
]
EXPECTED_OLD_MODULES=[FOUNDATION,SIX_ZERO]
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"
PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
TARGET_DESCRIPTOR_SHA="2c9359208ac40cefbaad0bb0eb9f2537e760c2769cf6e1b4e047a0e6f0f82938"
INPUT_PINS={
  "PROJECT_CLOSURE.json": {
    "bytes": 3881,
    "sha256": "8fda72a764ff619857dbe3181ed2750e3a890da7d29d48a217b146b453d77024"
  },
  "FULL_TYPE_INVENTORY.json": {
    "bytes": 4055,
    "sha256": "64aeb5baab711166fc4fe66d0fb0c639c8d8038d528f4b9d42f59382e95bf714"
  },
  "ORIGINAL_GIT_BINDINGS.json": {
    "bytes": 2149,
    "sha256": "ea646b479dc57adf3d6344c449b0219e40d9cc10d8081ad1fe327aacdc1d1026"
  },
  "INTAKE.json": {
    "bytes": 3362,
    "sha256": "463032d8a26d702c4ac92bca18aee29cd24004237f7baa6b5006713afd4a4924"
  },
  "SIX_ZERO_INTAKE.json": {
    "bytes": 8856,
    "sha256": "614e39b752530c4476019824e330bb736d2b80e137b6e065f5ca099c83e091c2"
  },
  "SIX_ZERO_ORIGINAL_PARTIAL_ACCEPTANCE.json": {
    "bytes": 40132,
    "sha256": "cc1d28379fc9fc52fc2ab395512d91dea60020f52f90886f7f06fd8d9ce2180d"
  }
}
CONTROL_PATHS=("tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
 "lean/lakefile.toml","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml")
CONTROL_FILES=[
 "scope.json",
 "PROJECT_CLOSURE.json",
 "FULL_TYPE_INVENTORY.json",
 "ORIGINAL_GIT_BINDINGS.json",
 "INTAKE.json",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "original_provider.py",
 "prepare_ten_thirteen_parent_bits_gate.py",
 "research-serotine95-ten-thirteen-parent-bits.yml.txt",
 "reviews/SixZero.COMBINED_REVIEW.json",
 "reviews/ParentBitZero.COMBINED_REVIEW.json",
 "SIX_ZERO_INTAKE.json",
 "SIX_ZERO_ORIGINAL_PARTIAL_ACCEPTANCE.json",
 "CONTROL_DELTA.json",
 "FUNCTION_BINDINGS.json",
 "AUTHOR_CHECKS.json",
 "READINESS.json",
 "CONTROL_REVIEW_CONTRACT.json",
 "CHECKPOINT.md"
]
EXECUTABLE_INPUT_FILES=[
 "PROJECT_CLOSURE.json",
 "FULL_TYPE_INVENTORY.json",
 "ORIGINAL_GIT_BINDINGS.json",
 "INTAKE.json",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "original_provider.py",
 "prepare_ten_thirteen_parent_bits_gate.py",
 "research-serotine95-ten-thirteen-parent-bits.yml.txt",
 "reviews/SixZero.COMBINED_REVIEW.json",
 "reviews/ParentBitZero.COMBINED_REVIEW.json",
 "SIX_ZERO_INTAKE.json",
 "SIX_ZERO_ORIGINAL_PARTIAL_ACCEPTANCE.json"
]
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
    assert scope["schema"]=="p196-r95-ten-thirteen-parent-bits-fixed-one-repair-scope-v1"
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert sha(canonical_json(scope["targets"]))==TARGET_DESCRIPTOR_SHA
    assert scope["new_module_count"]==1 and scope["new_endpoint_count"]==2
    assert scope["old_module_count"]==2 and scope["new_native_stages"]==3
    assert scope["pending119_dependencies"]==[] and scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    assert scope["target_sources_unchanged"] is True and scope["authentic_original_receipt_binding"] is True
    assert scope["mode"]=="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit"
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert scope["accepted_six_zero_custody_ready"] is True, "BLOCKED: SixZero original byte custody is pending"
        assert scope["status"]=="FROZEN", "BLOCKED: fixed ten-thirteen-parent-bits scope is not frozen"
        assert scope["source_api_review"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert is_hex(scope["activation_base"],40) and is_hex(scope["source_commit"],40)
        assert isinstance(scope["root_control_review"],dict), "BLOCKED: root control review is pending"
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
    assert review["schema"]=="p196-r95-ten-thirteen-parent-bits-one-repair-control-review-v1"
    assert review["status"]=="CONTROL_SOURCE_PASS_NATIVE_PENDING"
    assert review["reviewed_commit"]==scope["source_commit"]
    assert review["new_module_count"]==1 and review["new_endpoint_count"]==2
    assert review["old_module_count"]==2 and review["new_native_stages"]==3
    assert review["target_descriptor_sha256"]==TARGET_DESCRIPTOR_SHA
    assert review["source_api_reviews_preserved"] is True and review["source_audit_changed"] is False
    assert review["blockers"]==[]
    expected={
        "controller":"prepare_ten_thirteen_parent_bits_gate.py",
        "original_provider":"original_provider.py",
        "workflow":"research-serotine95-ten-thirteen-parent-bits.yml.txt",
        "project_closure":"PROJECT_CLOSURE.json",
        "original_import_bindings":"INTAKE.json",
        "original_graft_bindings":"ORIGINAL_GIT_BINDINGS.json",
        "accepted_six_zero_import":"SIX_ZERO_INTAKE.json",
        "original_partial_acceptance":"SIX_ZERO_ORIGINAL_PARTIAL_ACCEPTANCE.json"}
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
    for name,pin in INPUT_PINS.items():
        check(HERE/name,pin["sha256"],pin["bytes"])
    allowed_workflows={"research-serotine95-ten-thirteen-parent-bits.yml","research-serotine95-metadata.yml"}
    assert all(p.name in allowed_workflows for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    assert (ROOT/WORKFLOW).read_bytes()==(HERE/"research-serotine95-ten-thirteen-parent-bits.yml.txt").read_bytes()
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
    assert project["schema"]=="p196-r95-ten-thirteen-parent-bits-repair-project-closure-v1"
    assert project["old_module_count"]==2 and project["new_module_count"]==1
    assert project["new_endpoint_count"]==2 and project["new_native_stages"]==3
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
    bindings=json.loads((HERE/"ORIGINAL_GIT_BINDINGS.json").read_text())
    assert bindings["schema"]=="p196-r126-oldest-prefix-original-git-bindings-v1"
    assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==4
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
        assert target["audit_axiom_commands"]==target["endpoints"]
        assert target["source_axiom_namespace"]==target["module"]
        assert re.findall(r"(?m)^namespace (.+)$",body)==[target["module"]]
        assert re.findall(r"(?m)^end (.+)$",body)==[target["module"]]
        namespace_start=body.index("namespace "+target["module"]+"\n")
        namespace_end=body.rindex("end "+target["module"])
        commands=list(re.finditer(r"(?m)^#print axioms (.+)$",body))
        assert len(commands)==len(target["endpoints"])
        resolved=[]
        for match in commands:
            command=match.group(1)
            assert namespace_start < match.start() < namespace_end
            assert command in target["endpoints"] or re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",command)
            resolved.append(command if "." in command else target["module"]+"."+command)
        assert resolved==target["source_axiom_resolved_endpoints"]==target["endpoints"]
        assert len(re.findall(r"(?m)^example\b",audit))==target["explicit_imported_types"]==len(target["endpoints"])
        reviewed=json.loads(review_bytes(target["original_source_review"]))
        assert index==0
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
    for item in [old[FOUNDATION]]:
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
    record("original-foundation-import.json",{"status":"REUSED_ORIGINAL_ACCEPTED_SOURCE_OBJECTS",
        "selected_modules":[FOUNDATION],"source_object_files":2,
        "historical_archive_modules":[FOUNDATION,PREFIX],"unused_prefix_not_restored":True,
        "original_archive_sha256":digest(archive),"original_manifest_sha256":digest(manifest_path),
        "original_manifest_members_checked":66,"original_foundation_receipt_sha256":digest(receipt_path),
        "original_accepted_keys":{FOUNDATION:old[FOUNDATION]["original_accepted_key"]},
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_original_f9_not_restored":True,"original_traces_kept_as_evidence_only":True,
        "ledger_written":False})
    return {FOUNDATION:old[FOUNDATION]}

def restore_accepted_six_zero():
    spec=json.loads((HERE/"SIX_ZERO_INTAKE.json").read_text())
    assert spec["schema"]=="p196-r126-accepted-six-zero-intake-v1"
    assert spec["status"]=="BOUND_ORIGINAL_SIX_ZERO_BYTES", "BLOCKED: SixZero original byte custody is pending"
    assert spec["blockers"]==[] and spec["module"]==SIX_ZERO
    custody_pin=spec["genuine_intake_review"]
    assert is_hex(custody_pin["commit"],40) and is_hex(custody_pin["git_blob_sha1"],40)
    custody_path=HERE/relative(custody_pin["file"])
    check(custody_path,custody_pin["sha256"],custody_pin["bytes"])
    assert git("rev-parse","HEAD:"+str(custody_path.relative_to(ROOT))).decode().strip()==custody_pin["git_blob_sha1"]
    custody=json.loads(custody_path.read_text())
    assert custody["schema"]=="p196-six-zero-original-byte-intake-review-v1"
    assert custody["status"]=="ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED"
    assert custody["original_artifact_acquisitions"]=={"prior":0,"current":1,"total":1}
    assert custody["checks_failed"]==0 and custody["blockers"]==[]
    assert custody["accepted_module_count"]==1 and custody["accepted_endpoint_count"]==2
    assert custody["original_cohort_status"]=="FAILED_FIRST_MODULE_ACCEPTED"
    assert len(custody["modules"])==1 and custody["modules"][0]["module"]==SIX_ZERO
    identity={"head":"1b6d757bfd291259a65a848b28768f67ddc3cf3d",
        "run_id":51911750729,"job_id":160498405748,"run_attempt":1}
    assert spec["original_identity"]==identity
    assert spec["original_source_packet_commit"]=="636bfa90d03b78e610e0f782a94a2c80802e86d7"
    assert spec["trace"] is None and spec["canonical_replay_key"] is None
    source_pin={"bytes":9035,"sha256":"68e9c2e6c73b6c2018e6eee6eba69ce66641a46d5da573da24b1622ffd93300f"}
    object_pin={"bytes":548056,"sha256":"f933748b593ae883d86da02221c6b1e20146ad6ef04d63147ffb4ca76e62c7d5"}
    audit_pin={"bytes":1400,"sha256":"cf62331b28b0feb7bd6f567fe6827a902d05853cbe783c75acc53d2afef39554"}
    assert {k:spec["source"][k] for k in source_pin}==source_pin
    assert spec["object"]==object_pin
    assert {k:spec["audit"][k] for k in audit_pin}==audit_pin
    root_pin=spec["root_partial_acceptance"]
    root_path=HERE/relative(root_pin["file"])
    check(root_path,root_pin["sha256"],root_pin["bytes"])
    assert git("rev-parse","HEAD:"+str(root_path.relative_to(ROOT))).decode().strip()==root_pin["git_blob_sha1"]
    root=json.loads(root_path.read_text())
    assert root["status"]=="FIRST_MODULE_FULL2_ACCEPTED_SECOND_MODULE_COMPILE_REJECTED"
    assert root["original_identity"]==identity and root["activation"]==identity["head"]
    review=root["root_transcript_review"]
    assert review["checks_passed"]==53 and review["checks_failed"]==0
    assert len(review["checks"])==53 and all(item["pass"] is True for item in review["checks"])
    assert review["accepted_module_count"]==1 and review["accepted_endpoint_count"]==2
    assert review["native_stage_count"]==4 and review["full_cohort_native_acceptance"] is False
    assert root["rejected_second_module"]["native_acceptance"] is False
    arc=spec["artifact"]
    assert arc["id"]==17897178576 and arc["bytes"]==6730205
    assert arc["sha256"]=="093555aeffbf79ceb8dd1d981b4726a4392a9edc9d13a8b019e55068449b9d75"
    original=custody["original"]
    assert original["run_id"]==identity["run_id"] and original["job_id"]==identity["job_id"]
    assert original["head_sha"]==identity["head"] and original["run_attempt"]==1
    assert original["conclusion"]=="failure" and original["artifact_id"]==arc["id"]
    assert original["artifact_bytes"]==arc["bytes"] and original["artifact_sha256"]==arc["sha256"]
    assert custody["carrier"]["commit"]==arc["carrier_commit"]
    assert custody["carrier"]["prefix"]==arc["carrier_path"]
    archived=custody["archive"]
    assert archived["bytes"]==arc["bytes"] and archived["sha256"]==arc["sha256"]
    assert archived["computed_git_blob"]==arc["git_blob"]
    assert archived["commit"]==arc["carrier_commit"] and archived["format"]=="zip"
    assert archived["path"] is None and archived["git_blob"] is None
    assert archived["whole_blob_status"]=="ABSENT"
    original_module=custody["modules"][0]
    for role,pin,member in (("source",source_pin,"actual-target-files/"+str(module_path(SIX_ZERO,".lean"))),
            ("object",object_pin,"actual-target-files/"+str(module_path(SIX_ZERO,".olean"))),
            ("audit",audit_pin,"actual-imported-audits/ImportedAudit1.lean.txt")):
        item=original_module[role]
        assert {k:item[k] for k in pin}==pin and item["member"]==member
        assert item["carrier_commit"]==arc["carrier_commit"]
        assert item["carrier_path"]==arc["carrier_path"]+"/members/"+member
    assert original_module["trace"] is None and original_module["canonical_replay_key"] is None
    assert is_hex(arc["git_blob"],40) and is_hex(arc["carrier_commit"],40)
    assert arc["original_artifact_acquisitions"]=={"prior":0,"current":1,"total":1}
    assert len(arc["parts"])==4
    parts=[]
    for index,item in enumerate(arc["parts"]):
        assert item["index"]==index and item["bytes"]==([2097152]*3+[438749])[index]
        part=HERE/relative(item["file"])
        check(part,item["sha256"],item["bytes"])
        assert git("rev-parse","HEAD:"+str(part.relative_to(ROOT))).decode().strip()==item["git_blob"]
        parts.append(part.read_bytes())
    raw=b"".join(parts)
    assert len(raw)==arc["bytes"] and sha(raw)==arc["sha256"]
    assert hashlib.sha1(("blob "+str(len(raw))+"\0").encode()+raw).hexdigest()==arc["git_blob"]
    assert spec["limits"]=={"max_zip_bytes":64*1024**2,"max_member_bytes":64*1024**2,
        "max_members":133,"max_total_uncompressed_bytes":256*1024**2}
    assert len(raw)<=64*1024**2
    bodies={}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries=archive.infolist()
        assert len(entries)==arc["member_count"] and 1<=len(entries)<=133
        assert sum(item.file_size for item in entries)<=256*1024**2
        for item in entries:
            name=item.filename
            assert str(relative(name))==name and name not in bodies
            assert not item.is_dir() and not item.flag_bits&1
            mode=(item.external_attr>>16)&0o170000
            assert mode in (0,0o100000)
            assert item.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
            assert 0<=item.file_size<=64*1024**2 and 0<=item.compress_size<=64*1024**2
            data=archive.read(item)
            assert len(data)==item.file_size
            bodies[name]=data
    manifest=json.loads(bodies["artifact-bindings.json"])
    assert manifest["head"]==identity["head"] and manifest["mode"]=="standalone"
    assert set(manifest["files"])==set(bodies)-{"artifact-bindings.json"}
    for name,pin in manifest["files"].items():
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    saved_identity=json.loads(bodies["actual-run-identity.json"])
    assert saved_identity["source_commit"]==identity["head"]
    assert saved_identity["github_run_id"]==str(identity["run_id"])
    assert saved_identity["github_run_attempt"]=="1" and saved_identity["mode"]=="standalone"
    assert saved_identity["full_cohort_acceptance_present"] is False
    assert saved_identity["canonical_verifier_invoked"] is False and saved_identity["canonical_ledger_written"] is False
    assert json.loads(bodies["controls/scope.json"])==root["frozen_scope"]
    assert "accepted-targets.json" not in bodies
    accepted_path="accepted-modules/"+SIX_ZERO+".json"
    assert {name for name in bodies if name.startswith("accepted-modules/")}=={accepted_path}
    accepted=json.loads(bodies[accepted_path])
    assert accepted==root["accepted_first_module"]["receipt"]==review["accepted"][0]
    assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE" and accepted["module"]==SIX_ZERO
    assert accepted["source_commit"]==identity["head"]
    assert accepted["original_source_packet_commit"]==spec["original_source_packet_commit"]
    assert accepted["source_bytes"]==source_pin["bytes"] and accepted["source_sha256"]==source_pin["sha256"]
    assert accepted["object"]==object_pin
    assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
    endpoints=[SIX_ZERO+".actual196_row_cannot_have_ten_thirteen_six_zero_prefix",
        SIX_ZERO+".actual196_affine_parent_bits_order"]
    assert accepted["endpoints"]==endpoints and accepted["explicit_imported_types"]==2
    assert set(accepted["observed_axioms"])==set(endpoints)
    assert all(set(values)<=ALLOWED for values in accepted["observed_axioms"].values())
    assert accepted["old_module_builds"]==accepted["old_module_replays"]==accepted["old_mathematical_credit"]==0
    assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
    expected_names=["01-compile","01-replay","01-audit"]
    assert [item["name"] for item in accepted["stage_receipts"]]==expected_names
    assert [item["name"] for item in review["stages"]]==expected_names+["02-compile"]
    for index,name in enumerate(expected_names):
        stage_raw=bodies["stages/"+name+".json"]
        stage=json.loads(stage_raw)
        assert {"name":name,**stage}==review["stages"][index]
        assert sha(stage_raw)==accepted["stage_receipts"][index]["sha256"]
        assert accepted["stage_receipts"][index]["status"]==stage["status"]=="PASS"
        assert stage["module"]==SIX_ZERO and stage["kind"]==name[3:]
        assert stage["returncode"]==0 and not stage["timed_out"] and not stage["interrupted"]
        assert stage["failure"] is None and stage["warning_seen"] is False
        assert stage["address_space_limit_bytes"]==8*1024**3 and len(stage["cpu_affinity"])==1
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["object_hashes_after"][SIX_ZERO]==object_pin
        if index==0:
            assert stage["object_hashes_before"][SIX_ZERO] is None
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
        log=bodies["logs/"+name+".log"]
        assert sha(log)==stage["log_sha256"]
        if index in (0,2):
            assert observed_axioms(log.decode())==accepted["observed_axioms"]
    failed=json.loads(bodies["stages/02-compile.json"])
    assert {"name":"02-compile",**failed}==review["stages"][3]
    assert failed["status"]=="FAILED" and failed["module"]==EXPECTED_MODULES[0]
    assert failed["kind"]=="compile"
    assert "stages/02-replay.json" not in bodies and "stages/02-audit.json" not in bodies
    assert "actual-target-files/"+str(module_path(EXPECTED_MODULES[0],".olean")) not in bodies
    context_raw=bodies["dependency-context.json"]
    assert sha(context_raw)==accepted["dependency_context_sha256"]
    context=json.loads(context_raw)
    assert context["head"]==identity["head"] and context["old_module_count"]==1
    assert set(context["dependencies"])=={FOUNDATION}
    assert context["old_builds"]==context["old_replays"]==context["new_tool_builds"]==0
    assert context["lake_trace_synthesized"] is False and context["ledger_written"] is False
    assert context["toolchain"]["checker"]==accepted["checker"]
    assert accepted["checker"]["sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    original_foundation=context["dependencies"][FOUNDATION]
    assert file_binding(CONTEXT/module_path(FOUNDATION,".lean"))==original_foundation["source"]
    assert file_binding(CONTEXT/module_path(FOUNDATION,".olean"))==original_foundation["object"]
    audit=bodies["actual-imported-audits/ImportedAudit1.lean.txt"]
    assert len(audit)==audit_pin["bytes"] and sha(audit)==audit_pin["sha256"]
    source=bodies["actual-target-files/"+str(module_path(SIX_ZERO,".lean"))]
    obj=bodies["actual-target-files/"+str(module_path(SIX_ZERO,".olean"))]
    assert len(source)==source_pin["bytes"] and sha(source)==source_pin["sha256"]
    assert len(obj)==object_pin["bytes"] and sha(obj)==object_pin["sha256"]
    assert [line.strip()[7:] for line in source.decode().splitlines() if line.strip().startswith("import ")]==[FOUNDATION]
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(SIX_ZERO,suffix)
        put(dest,data);dest.chmod(0o444)
    for name in [accepted_path,"dependency-context.json","actual-run-identity.json",
                 "stages/01-compile.json","stages/01-replay.json","stages/01-audit.json",
                 "stages/02-compile.json","logs/01-compile.log","logs/01-replay.log","logs/01-audit.log"]:
        put(EVIDENCE/"original-six-zero"/name,bodies[name])
    put(EVIDENCE/"original-six-zero"/"root-partial-acceptance.json",root_path.read_bytes())
    put(EVIDENCE/"original-six-zero"/"independent-byte-intake-review.json",custody_path.read_bytes())
    record("original-six-zero-import.json",{"status":"REUSED_ORIGINAL_ACCEPTED_SOURCE_OBJECT",
        "module":SIX_ZERO,"original_identity":identity,"original_archive_sha256":arc["sha256"],
        "original_archive_git_blob":arc["git_blob"],"original_archive_chunks":4,
        "original_member_count":len(bodies),"source":source_pin,"object":object_pin,
        "trace":None,"canonical_replay_key":None,"accepted_endpoints":endpoints,
        "source_object_files":2,"new_compilations":0,"new_replays":0,
        "new_mathematical_credit":0,"ledger_written":False,
        "original_failed_second_module_not_restored":True})
    return {"module":SIX_ZERO,"source_bytes":source_pin["bytes"],"source_sha256":source_pin["sha256"],
        "object_bytes":object_pin["bytes"],"object_sha256":object_pin["sha256"],
        "trace":None,"canonical_replay_key":None}


def prepare():
    scope=preflight()
    closure=json.loads(CLOSURE.read_text())
    intake=json.loads(INTAKE.read_text())
    project=json.loads(PROJECT.read_text())
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    old=restore_original_imports(closure,intake)
    assert set(old)=={FOUNDATION}
    old[SIX_ZERO]=restore_accepted_six_zero()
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
        assert len(dependencies)==2 and set(dependencies)==set(EXPECTED_OLD_MODULES)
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
            "project_closure_sha256":digest(PROJECT),"original_input_provenance":project["old_modules"],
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
        assert self.bound["project_closure_sha256"]==digest(PROJECT)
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
        assert len(self.receipts)==3 and len(self.accepted)==1
        assert set(self.accepted)==set(EXPECTED_MODULES)
        assert [e for t in self.scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
        preflight()
        record("accepted-targets.json",{"status":"STANDALONE_ACCEPTED_ALL_TARGETS",
            "mode":"standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit",
            "source_commit":git("rev-parse","HEAD").decode().strip(),
            "original_source_packet_commit":self.scope["source_commit"],
            "modules":self.accepted,"endpoint_count":2,"explicit_imported_types":2,
            "strict_compilations":1,"official_same_object_replays":1,"native_processes":3,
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
    for index in range(1,2):
        path=CONTEXT/("ImportedAudit"+str(index)+".lean")
        if path.is_file(): put(EVIDENCE/"actual-imported-audits"/(path.name+".txt"),path.read_bytes())
    for name in CONTROL_FILES:
        path=HERE/name
        if path.is_file(): put(EVIDENCE/"controls"/name,path.read_bytes())
    if CONTEXT.is_dir():
        record("actual-context-inventory.json",{
            "files":{str(p.relative_to(CONTEXT)):file_binding(p) for p in sorted(CONTEXT.rglob("*")) if p.is_file()},
            "context_artifact_name":"serotine95-ten-thirteen-parent-bits-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-ten-thirteen-parent-bits-preflight.log","r95-ten-thirteen-parent-bits-preparation.log","r95-ten-thirteen-parent-bits-native.log"):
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
    bundle=TEMP/"r95-ten-thirteen-parent-bits-evidence.tar.gz"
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
