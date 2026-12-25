#!/usr/bin/env python3
"""Excluded preparation: H literal-prefix room, one module and two endpoints."""
from pathlib import Path, PurePosixPath
import base64, binascii, hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-h-prefix-native-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-h-prefix-native-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"INTAKE.json"
CLOSURE=HERE/"minimal-dependency-closure.json"
SOURCE_PACKET="research/checkpoints/serotine95-h-prefix-native-gate"
BRANCH="research/serotine95-h-prefix-native-reviewed-20261224"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
TEMPORAL="P196.Agent119EightFamilies.TemporalResidues"
CONTROL4="P196.Actual196NongrowthAdjacency.OuterElevenNineHundredControls"
DEFS="P196.Agent107FoldedTransducer.Agent107TransducerDefs"
EXPECTED_MODULES=["P196.Direct196Overflow.HPrefixFourteenRoom"]
EXPECTED_ENDPOINTS=["Direct196Overflow.HPrefixFourteenRoom.actual_state_fourteen_prefix_room","Direct196Overflow.HPrefixFourteenRoom.earlier_a_fourteen_prefix_room"]
EXPECTED_SOURCE_COMMITS={"P196.Direct196Overflow.HPrefixFourteenRoom":"f2d840611069e5a7ec16ba927a4bd6b4783549ff"}
EXPECTED_IMPORTS={"P196.Direct196Overflow.HPrefixFourteenRoom":["P196.Agent107FoldedTransducer.Agent107TransducerDefs"]}
DEFS_CARRIER_PREFIX="research/checkpoints/serotine95-agent107defs-global2-custody/evidence/run-51673258253-1/original-byte-carrier"
DEFS_EXPECTED={
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
    "module_binding": {
        "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
        "imports": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "source_member": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean",
        "source_bytes": 3209,
        "source_sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014",
        "object_member": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.olean",
        "object_bytes": 360240,
        "object_sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878",
        "trace_member": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.trace",
        "trace_bytes": 525,
        "trace_sha256": "77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1",
        "original_accepted_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
        "original_acceptance_source_commit": "92af573a93dc23479019fd189ca711318fb086a1",
        "original_acceptance_mode": "recorded-full92-kernel-acceptance-with-separate-global2-cached-object-custody",
        "original_global2_source_commit": "9ddcaaf16e5b8e665b999b9fb4e72a2efa34c44f",
        "original_global2_current_gate_kernel_acceptance": False,
        "original_global2_fresh_replay_status": "not_claimed"
    },
    "global2_original": {
        "run_id": 51673258253,
        "run_attempt": 1,
        "job_id": 159730579168,
        "head_sha": "9ddcaaf16e5b8e665b999b9fb4e72a2efa34c44f",
        "conclusion": "success",
        "artifact_id": 17802723761,
        "artifact_bytes": 29647480,
        "artifact_sha256": "b00a6d9ba41f54c194b4cf50fff7f826062bace09ce021027a4f42842b7b48e6",
        "metadata_checkpoint": "86635387c58d23e34c701d1609c605626af6116c"
    },
    "global2_record": {
        "computed_kernel_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
        "current_gate_kernel_acceptance": False,
        "files": [
            {
                "bytes": 3209,
                "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean",
                "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
            },
            {
                "bytes": 360240,
                "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.olean",
                "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
            },
            {
                "bytes": 525,
                "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.trace",
                "sha256": "77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1"
            }
        ],
        "fresh_replay_status": "not_claimed",
        "imports": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
        "object_status": "present",
        "olean_sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878",
        "reported_kernel_key": None,
        "selected_by_report": False,
        "source_matches_report": True,
        "source_sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014",
        "verification_status": "present_unselected_cache_object"
    },
    "selected_members": {
        "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean": {
            "bytes": 3209,
            "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
        },
        "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.olean": {
            "bytes": 360240,
            "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
        },
        "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.trace": {
            "bytes": 525,
            "sha256": "77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1"
        },
        "manifest.json": {
            "bytes": 239792,
            "sha256": "a8e75dc1c83c56e7f5251149b5036b7e398bb4668f156b38c0e761cb05c10be7"
        },
        "verification.json": {
            "bytes": 767844,
            "sha256": "6dc9fa73b77efebce42c39b3d69188935e59db4adfc73fb26b7126a747ea284c"
        },
        "native_replay_ledger_binding.json": {
            "bytes": 383,
            "sha256": "e3f243939dd5c5744de6882be652eacf559dba83da47f4bd14f9e2c515d7e8a2"
        }
    },
    "source_origin": {
        "commit": "193e097a48df2323611f6f51909dc8e5fb935d16",
        "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean",
        "bytes": 3209,
        "git_blob_sha1": "7742b0b922e0e2de96fa9fba46253f11d211bac2",
        "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
    },
    "prior_full92_source_commit": "92af573a93dc23479019fd189ca711318fb086a1",
    "prior_full92_report": {
        "repository_path": "docs/audit/active_full_92af_verification.json",
        "commit": "12dc1755e0a2c2ae3a585de7df88a44a18bb52bf",
        "bytes": 4009636,
        "sha256": "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
        "git_blob_sha1": "fe957dc781a172e73ced728f21e2f10a62d5a337"
    },
    "prior_full92_module_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
    "toolchain": "leanprover/lean4:v4.19.0",
    "compiler_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
    "official_verifier_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
}
ROOT48_REVIEW={
    "commit": "4eb17c9a3489df7e68dd17f1322d00913f380143",
    "path": "research/checkpoints/serotine95-h-prefix-fourteen-room/independent_review/COMBINED_REVIEW.json",
    "bytes": 31782,
    "sha256": "eae8c678ee4faec29c6b6947c95bda73c50dce30c2a78fff566f8501233a09b1",
    "git_blob": "38b6fd6f27e799d229856201a501e75279293461"
}
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="1ac7303e58c52d9992801e05e57f22d060b84a331a983b1f5714b9b07130fe00"
PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
CONTROL_PATHS=("tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
 "lean/lakefile.toml","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml",
 "docs/audit/active_full_92af_verification.json")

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
 "INTAKE.json",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "reviews/HPrefixFourteenRoom.PUBLICATION_ATTESTATION.json",
 "reviews/ORIGINAL_ROOT48_REVIEW.json",
 "defs-intake-result-contract.json",
 "original-full92-provider-bindings.json",
 "original-control4-acceptance-review.json",
 "original-control4-reuse-bindings.json",
 "original-control4-api-run.json",
 "original-control4-api-jobs.json",
 "original-control4-api-artifacts.json",
 "original_provider.py",
 "prepare_h_prefix_native_gate.py",
 "research-serotine95-h-prefix-native.yml.txt",
 "CONTROL_DELTA.json",
 "READINESS.json",
 "SOURCE_MANIFEST.json",
 "CHECKPOINT.md",
 "baseline-controller.py.txt",
 "baseline-workflow.yml.txt",
)

def load_scope(armed=True):
    scope=json.loads(SCOPE.read_text())
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert scope["new_module_count"]==1 and scope["new_endpoint_count"]==2
    assert scope["source_commits"]==EXPECTED_SOURCE_COMMITS
    assert {t["module"]:t["source_commit"] for t in scope["targets"]}==EXPECTED_SOURCE_COMMITS
    assert scope["old_module_count"]==5 and scope["pending119_dependencies"]==[]
    assert scope["selected_old_modules"]==[FOUNDATION,PREFIX,TEMPORAL,CONTROL4,DEFS]
    assert scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert scope["status"]=="FROZEN", "BLOCKED: h-prefix scope is not frozen"
        assert scope["source_api_review"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert scope["defs_original_custody_ready"] is True
        defs=json.loads(INTAKE.read_text())["defs"]
        assert defs["status"]=="BOUND_ORIGINAL_GLOBAL2_CUSTODY_AND_FULL92_RECORDED_ACCEPTANCE"
        assert defs["expected"]==DEFS_EXPECTED and is_hex(defs["carrier_commit"],40)
        assert all(isinstance(defs[k],dict) for k in
            ("archive","custody_binding","member_map","transport_receipt","independent_intake"))
        assert is_hex(scope["activation_base"],40)
        assert isinstance(scope["root_control_review"],dict)
        assert all(is_hex(t["source_commit"],40) for t in scope["targets"])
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
    commits={scope["activation_base"],scope["root_control_review"]["commit"],ROOT48_REVIEW["commit"]}
    defs=json.loads(INTAKE.read_text())["defs"]
    for role in ("archive","custody_binding","member_map","transport_receipt","independent_intake"):
        commits.add(defs[role]["commit"])
    for target in scope["targets"]:
        commits.add(target["source_commit"])
        commits.add(target["original_source_review"]["commit"])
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
    check(CLOSURE,CLOSURE_SHA,8807)
    check(INTAKE,scope["intake_sha256"])
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    allowed_workflows={"research-serotine95-h-prefix-native.yml","research-serotine95-metadata.yml"}
    assert all(p.name in allowed_workflows for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    workflow=ROOT/".github/workflows/research-serotine95-h-prefix-native.yml"
    assert workflow.read_bytes()==(HERE/"research-serotine95-h-prefix-native.yml.txt").read_bytes()
    paths=git("diff","--name-only",base,"HEAD").decode().splitlines()
    assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}
    raw_review_path=HERE/"reviews/ORIGINAL_ROOT48_REVIEW.json"
    check(raw_review_path,ROOT48_REVIEW["sha256"],ROOT48_REVIEW["bytes"])
    root48_origin=ROOT48_REVIEW["commit"]+":"+ROOT48_REVIEW["path"]
    assert git("rev-parse",root48_origin).decode().strip()==ROOT48_REVIEW["git_blob"]
    assert git("show",root48_origin)==raw_review_path.read_bytes()
    raw_root48=json.loads(raw_review_path.read_bytes())
    source_reviews={}
    for target in scope["targets"]:
        review=target["original_source_review"]
        for role in ("source","audit"):
            path=ROOT/relative(target[role+"_path"])
            check(path,target[role+"_sha256"],target[role+"_bytes"])
            origin=target["source_commit"]+":"+target[role+"_origin_path"]
            assert git("rev-parse",origin).decode().strip()==target[role+"_git_blob"]
            assert git("show",origin)==path.read_bytes()
        body=(ROOT/target["source_path"]).read_text()
        imports=[s.strip()[7:] for s in body.splitlines() if s.strip().startswith("import ")]
        assert imports==target["imports"]==EXPECTED_IMPORTS[target["module"]]
        audit=(ROOT/target["audit_path"]).read_text()
        assert len(re.findall(r"(?m)^example\b",audit))==2
        assert re.findall(r"(?m)^#print axioms (.+)$",audit)==target["endpoints"]
        assert re.findall(r"(?m)^#print axioms (.+)$",body)==target["endpoints"]
        review_path=HERE/relative(review["local_file"])
        check(review_path,review["sha256"],review["bytes"])
        original_review=git("show",review["commit"]+":"+review["path"])
        assert original_review==review_path.read_bytes()
        assert git("rev-parse",review["commit"]+":"+review["path"]).decode().strip()==review["git_blob"]
        reviewed=json.loads(original_review)
        assert reviewed["status"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert reviewed["reviewed_commit"]==target["source_commit"] and reviewed["module"]==target["module"]
        assert reviewed["blockers"]==[] and reviewed["endpoints"]==target["endpoints"]
        assert reviewed["full_expanded_audit_matches_public_type_byte_for_byte"] is True
        assert reviewed["original_review"]["findings"]==raw_root48
        assert reviewed["original_endpoint_records"]==raw_root48["endpoints"]
        assert reviewed["reviewed_commit"]==raw_root48["source_snapshot"]
        assert reviewed["endpoints"]==[e["qualified_name"] for e in raw_root48["endpoints"]]
        assert raw_root48["checks_failed"]==0 and raw_root48["blockers"]==[]
        assert raw_root48["static_checks_passed"]==38 and raw_root48["mathematical_findings_passed"]==10
        for role in ("source","audit"):
            for field in ("bytes","sha256"):
                assert reviewed[role][field]==target[role+"_"+field]
            assert reviewed[role]["git_blob_sha1"]==target[role+"_git_blob"]
            assert reviewed[role]["commit"]==target["source_commit"]
            assert reviewed[role]["path"]==target[role+"_origin_path"]
        source_reviews[target["module"]]={"commit":review["commit"],"sha256":review["sha256"]}
    root_review=scope["root_control_review"]
    root_path=HERE/relative(root_review["local_file"])
    check(root_path,root_review["sha256"],root_review["bytes"])
    root_origin=root_review["commit"]+":"+str(relative(root_review["path"]))
    assert git("rev-parse",root_origin).decode().strip()==root_review["git_blob"]
    assert git("show",root_origin)==root_path.read_bytes()
    put(EVIDENCE/"controls"/"ROOT_CONTROL_REVIEW.json",root_path.read_bytes())
    for name in CONTROL_FILES:
        put(EVIDENCE/"controls"/name,(HERE/name).read_bytes())
    record("preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "base":base,"scope_sha256":digest(SCOPE),"intake_sha256":digest(INTAKE),
        "closure_sha256":digest(CLOSURE),"canonical_verifier_sha256":digest(ROOT/"tools/verify.py"),
        "mode":"standalone","canonical_verifier_invoked":False,"changed_paths":paths,
        "source_reviews":source_reviews,"source_commits":scope["source_commits"],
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

def restore_original_temporal(closure,intake):
    """Restore one authentic canonical dependency; never run or relabel its proof."""
    spec=intake["temporal"]
    origin=spec["archive"]
    item=next(m for m in closure["modules"] if m["module"]==TEMPORAL)
    assert item["imports"]==[FOUNDATION]
    archive=HERE/relative(origin["file"])
    check(archive,origin["sha256"],origin["bytes"])
    assert git("rev-parse","HEAD:"+str(archive.relative_to(ROOT))).decode().strip()==origin["git_blob"]
    bodies={}
    with tarfile.open(archive,"r:gz") as tar:
        members=tar.getmembers()
        names=[member.name for member in members]
        assert len(names)==len(set(names))==origin["original_members"]==85
        for member in members:
            relative(member.name)
            assert member.isfile()
            bodies[member.name]=tar.extractfile(member).read()
    manifest_raw=bodies[origin["manifest_member"]]
    assert len(manifest_raw)==origin["manifest_bytes"]
    assert sha(manifest_raw)==origin["manifest_sha256"]
    manifest=json.loads(manifest_raw)
    assert manifest["head"]==origin["source_commit"]
    assert set(manifest["files"])==set(bodies)-{origin["manifest_member"]}
    assert len(manifest["files"])==84
    for name,pin in manifest["files"].items():
        assert sha(bodies[name])==pin,name
    original_report=json.loads(bodies["r95-consumers-verification.json"])
    assert original_report["source_commit"]==origin["source_commit"]
    assert original_report["status"]==spec["original_consumer_report_status"]=="failed"
    assert original_report["toolchain"]=="leanprover/lean4:v4.19.0"
    assert sha(bodies[spec["import_context_member"]])==spec["import_context_sha256"]
    original_imports=json.loads(bodies[spec["import_context_member"]])
    assert original_imports["status"]=="PASS" and original_imports["head"]==origin["source_commit"]
    assert original_imports["source_count"]==5 and original_imports["companion_count"]==35
    assert original_imports["archive_sha256"]==intake["archive"]["sha256"]
    assert original_imports["original_source_commit"]==intake["archive"]["source_commit"]
    assert original_imports["ledger_generated"] is False
    assert original_imports["temporal_native_verification_performed"] is True
    assert original_imports["temporal_acceptance_sha256"]==spec["acceptance_sha256"]
    for dependency in closure["modules"]:
        module=dependency["module"]
        assert original_imports["accepted_keys"][module]==dependency["original_accepted_key"]
        assert original_report["source_modules_sha256"][module]==dependency["source_sha256"]
        for role in ("source","object","trace"):
            name=dependency[role+"_member"]
            if name.startswith("actual-files/"): name=name[len("actual-files/"):]
            assert original_imports["files"][name]=={
                "bytes":dependency[role+"_bytes"],"sha256":dependency[role+"_sha256"]}
    assert sha(bodies[spec["acceptance_member"]])==spec["acceptance_sha256"]
    accepted=json.loads(bodies[spec["acceptance_member"]])
    assert accepted["status"]==spec["acceptance_status"]=="freshly-verified-proof-repaired-existing-dependency"
    assert accepted["module"]==TEMPORAL and accepted["source_commit"]==origin["source_commit"]
    assert accepted["source_git_blob_sha"]==spec["source_git_blob"]
    assert accepted["declaration_types_changed"] is False
    assert accepted["new_mathematical_credit"]==0 and accepted["ledger_manually_changed"] is False
    assert accepted["observed_axioms"]==spec["original_observed_axioms"]
    assert all(set(v)<=ALLOWED for v in accepted["observed_axioms"].values())
    assert accepted["files"]==spec["files"] and len(spec["files"])==8
    for name,pin in spec["files"].items():
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"]
        put(EVIDENCE/"original-temporal"/relative(name),bodies[name])
    for role in ("source","object","trace"):
        data=bodies[item[role+"_member"]]
        assert len(data)==item[role+"_bytes"] and sha(data)==item[role+"_sha256"]
        assert accepted[role+"_sha256"]==item[role+"_sha256"]
    key=sha(b"leanprover/lean4:v4.19.0"+bodies[item["object_member"]]+bodies[item["trace_member"]])
    assert key==accepted["actual_replay_key"]==spec["original_accepted_key"]==item["original_accepted_key"]
    source=bodies[item["source_member"]].decode()
    assert [line.strip()[7:] for line in source.splitlines() if line.strip().startswith("import ")]==[FOUNDATION]
    assert len(spec["stages"])==3
    for stage in spec["stages"]:
        for role in ("receipt","log","started"):
            name=stage[role+"_member"]
            assert sha(bodies[name])==stage[role+"_sha256"]
            put(EVIDENCE/"original-temporal"/relative(name),bodies[name])
        value=json.loads(bodies[stage["receipt_member"]])
        assert value["returncode"]==0 and value["timeout"] is False and value["interrupted"] is False
        assert value["command"]==stage["command"] and value["cwd"]==stage["cwd"]
        assert value["log_sha256"]==stage["log_sha256"]
    audit=spec["actual_original_audit_source"]
    assert sha(bodies[audit["member"]])==audit["sha256"]
    put(EVIDENCE/"original-temporal"/relative(audit["member"]),bodies[audit["member"]])
    assert sha(bodies[spec["checker_member"]])==spec["checker_sha256"]
    checker=json.loads(bodies[spec["checker_member"]])
    assert checker["source_commit"]==closure["runtime"]["checker_commit"]
    assert checker["executable_sha256"]==closure["toolchain"]["checker"]["sha256"]
    assert checker["toolchain"]=="leanprover/lean4:v4.19.0"
    assert sha(bodies[spec["ledger_member"]])==spec["ledger_sha256"]==accepted["ledger_original_sha256"]
    ledger=json.loads(bodies[spec["ledger_member"]])
    assert len(ledger)==2 and TEMPORAL not in ledger
    for name in (origin["manifest_member"],spec["acceptance_member"],
                 spec["checker_member"],spec["ledger_member"],spec["import_context_member"],
                 "r95-consumers-verification.json"):
        put(EVIDENCE/"original-temporal"/relative(name),bodies[name])
    for role,suffix in (("source",".lean"),("object",".olean")):
        dest=CONTEXT/module_path(TEMPORAL,suffix)
        put(dest,bodies[item[role+"_member"]]);dest.chmod(0o444)
    put(EVIDENCE/"original-import-traces"/(TEMPORAL+".trace"),bodies[item["trace_member"]])
    record("original-temporal-import.json",{
        "status":"REUSED_ORIGINAL_CANONICAL_TEMPORAL_ACCEPTANCE",
        "module":TEMPORAL,"original_source_commit":origin["source_commit"],
        "original_run_id":spec["original_run_id"],"original_job_id":spec["original_job_id"],
        "original_attempt":spec["original_attempt"],
        "original_consumer_report_status":original_report["status"],
        "original_archive_path":str(archive.relative_to(ROOT)),
        "original_archive_git_blob":origin["git_blob"],
        "original_archive_bytes":origin["bytes"],"original_archive_sha256":digest(archive),
        "original_manifest_sha256":sha(manifest_raw),"original_members_checked":85,
        "original_receipt_sha256":spec["acceptance_sha256"],"original_canonical_key":key,
        "original_import_context_sha256":spec["import_context_sha256"],
        "original_source_object_trace_context_modules_matched":3,
        "canonical_provenance_reinterpreted_as_standalone":False,
        "source_object_files":2,"original_product_files_preserved":8,
        "original_native_stages_preserved":3,"new_compilations":0,"new_replays":0,
        "new_mathematical_credit":0,"new_trace_files":0,"new_ledger_entries":0,
        "original_trace_kept_as_evidence_only":True,"ledger_written":False})
    return {TEMPORAL:item}



def restore_original_control4(closure,intake):
    """Reuse the exact accepted standalone4 input, without native execution."""
    spec=intake["control4"]
    assert spec["module"]==CONTROL4
    assert spec["canonical_replay_key"] is None and spec["trace"] is None
    item=next(m for m in closure["modules"] if m["module"]==CONTROL4)
    assert item["imports"]==[PREFIX,TEMPORAL]
    assert item["original_accepted_key"] is None
    assert item["trace_member"] is None and item["trace_sha256"] is None
    origin=spec["archive"]
    archive=HERE/relative(origin["file"])
    check(archive,origin["sha256"],origin["bytes"])
    assert git("rev-parse","HEAD:"+str(archive.relative_to(ROOT))).decode().strip()==origin["git_blob"]
    frozen={}
    for role,entry in {"review":spec["review"],"reuse_bindings":spec["reuse_bindings"],
                       **spec["metadata"]}.items():
        path=HERE/relative(entry["file"])
        check(path,entry["sha256"],entry["bytes"])
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==entry["git_blob"]
        raw=path.read_bytes()
        frozen[role]=json.loads(raw)
        put(EVIDENCE/"original-control4-metadata"/path.name,raw)
    run=frozen["run"]
    assert run["id"]==spec["original_run_id"] and run["run_attempt"]==spec["original_attempt"]==1
    assert run["head_sha"]==origin["source_commit"] and run["head_branch"]=="research/serotine95-mixed-prefix-20261224"
    assert run["status"]=="completed" and run["conclusion"]=="success" and run["event"]=="push"
    job=next(j for j in frozen["jobs"]["jobs"] if j["id"]==spec["original_job_id"])
    assert job["run_id"]==run["id"] and job["head_sha"]==run["head_sha"]
    assert job["status"]=="completed" and job["conclusion"]=="success"
    artifact=next(a for a in frozen["artifacts"]["artifacts"] if a["id"]==origin["artifact_id"])
    assert artifact["size_in_bytes"]==origin["bytes"] and artifact["digest"]=="sha256:"+origin["sha256"]
    assert artifact["workflow_run"]["id"]==run["id"] and artifact["workflow_run"]["head_sha"]==run["head_sha"]
    review=frozen["review"]
    assert review["status"]=="PASS_ACTUAL_STANDALONE_ACCEPTED"
    assert review["source_commit"]==origin["source_commit"]
    assert review["run_id"]==run["id"] and review["job_id"]==job["id"]
    assert review["artifact"]["sha256"]==origin["sha256"]
    reuse=frozen["reuse_bindings"]
    assert reuse["status"]=="ACTUAL_STANDALONE_ACCEPTED"
    assert reuse["source_commit"]==origin["source_commit"] and reuse["run_id"]==run["id"]
    assert reuse["job_id"]==job["id"] and reuse["run_attempt"]==1
    assert reuse["module"]["module"]==CONTROL4 and reuse["module"]["trace"] is None
    assert reuse["module"]["canonical_replay_key"] is None
    assert reuse["original_artifact"]["sha256"]==origin["sha256"]
    bodies={}
    with zipfile.ZipFile(archive) as zipped:
        members=zipped.infolist()
        names=[entry.filename for entry in members]
        assert len(names)==len(set(names))==origin["original_members"]==78
        assert sum(entry.file_size for entry in members)<=64*1024**2
        for entry in members:
            relative(entry.filename)
            assert entry.filename==entry.orig_filename and not entry.is_dir()
            assert ((entry.external_attr>>16)&0xf000) in (0,0x8000)
            assert not (entry.flag_bits&1) and entry.compress_type in (0,8)
            data=zipped.read(entry)
            assert len(data)==entry.file_size
            bodies[entry.filename]=data
    manifest_raw=bodies[origin["manifest_member"]]
    assert len(manifest_raw)==origin["manifest_bytes"] and sha(manifest_raw)==origin["manifest_sha256"]
    manifest=json.loads(manifest_raw)
    assert manifest["head"]==origin["source_commit"] and manifest["mode"]=="standalone"
    assert set(manifest["files"])==set(bodies)-{origin["manifest_member"]}
    assert len(manifest["files"])==origin["manifested_members"]==77
    for name,pin in manifest["files"].items():
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    for role in ("acceptance","module_acceptance","context","identity"):
        assert sha(bodies[spec[role+"_member"]])==spec[role+"_sha256"]
    accepted=json.loads(bodies[spec["acceptance_member"]])
    module=json.loads(bodies[spec["module_acceptance_member"]])
    original_context=json.loads(bodies[spec["context_member"]])
    identity=json.loads(bodies[spec["identity_member"]])
    assert accepted["status"]==spec["acceptance_status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
    assert module["status"]==spec["module_acceptance_status"]=="STANDALONE_ACCEPTED_MODULE"
    assert accepted["source_commit"]==module["source_commit"]==origin["source_commit"]
    assert accepted["original_source_packet_commit"]==module["original_source_packet_commit"]==spec["original_source_packet_commit"]
    assert set(accepted["modules"])=={CONTROL4} and accepted["modules"][CONTROL4]==module
    assert module["module"]==CONTROL4 and module["endpoints"]==spec["expected_endpoints"]
    assert accepted["endpoint_count"]==accepted["explicit_imported_types"]==module["explicit_imported_types"]==4
    assert accepted["strict_compilations"]==accepted["official_same_object_replays"]==1
    assert accepted["native_processes"]==spec["original_stage_count"]==3
    assert accepted["old_source_object_files_unchanged"]==spec["original_source_object_bindings"]==6
    assert accepted["canonical_verifier_invoked"] is False and accepted["canonical_replay_ledger_used"] is False
    for key in ("old_module_builds","old_module_replays","old_mathematical_credit",
                "new_tool_builds","new_trace_files","new_ledger_entries"):
        assert accepted[key]==0
    assert module["trace"] is None and module["canonical_replay_key"] is None
    assert module["canonical_verifier_invoked"] is False and module["ledger_written"] is False
    assert module["source_sha256"]==item["source_sha256"] and module["source_bytes"]==item["source_bytes"]
    wanted_object={"bytes":item["object_bytes"],"sha256":item["object_sha256"]}
    assert module["object"]==wanted_object
    assert module["observed_axioms"]==spec["original_observed_axioms"]
    assert set(module["observed_axioms"])==set(spec["expected_endpoints"])
    assert all(set(v)<=ALLOWED for v in module["observed_axioms"].values())
    assert module["dependency_context_sha256"]==accepted["dependency_context_sha256"]==spec["context_sha256"]
    assert original_context["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"
    assert original_context["head"]==origin["source_commit"] and original_context["mode"]=="standalone"
    assert set(original_context["dependencies"])==set(spec["original_context_modules"])=={FOUNDATION,PREFIX,TEMPORAL}
    assert original_context["old_module_count"]==3 and original_context["source_object_files"]==6
    assert original_context["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for role in ("lean","checker"):
        assert original_context["toolchain"][role]["sha256"]==closure["toolchain"][role]["sha256"]
    assert module["checker"]==original_context["toolchain"]["checker"]
    assert original_context["lake_trace_synthesized"] is False and original_context["ledger_written"] is False
    for dependency in closure["modules"][:3]:
        name=dependency["module"]
        actual=original_context["dependencies"][name]
        for role,suffix in (("source",".lean"),("object",".olean")):
            expected={"bytes":dependency[role+"_bytes"],"sha256":dependency[role+"_sha256"]}
            assert actual[role]==expected
            assert file_binding(CONTEXT/module_path(name,suffix))==expected
    assert identity["source_commit"]==origin["source_commit"] and identity["mode"]=="standalone"
    assert identity["github_run_id"]==str(run["id"]) and identity["github_run_attempt"]=="1"
    assert identity["full_cohort_acceptance_present"] is True
    assert identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False

    for key in ("old_builds","old_replays","new_tool_builds"):
        assert original_context[key]==0
    assert {x["module"]:x["sha256"] for x in original_context["standard_imports"]}=={
        x["module"]:x["sha256"] for x in closure["standard_imports"]}
    assert len(spec["stages"])==3
    receipt_pins=[]
    for stage in spec["stages"]:
        for role in ("receipt","log","started"):
            assert sha(bodies[stage[role+"_member"]])==stage[role+"_sha256"]
        value=json.loads(bodies[stage["receipt_member"]])
        assert value["status"]=="PASS" and value["returncode"]==0
        assert value["timed_out"] is False and value["interrupted"] is False
        assert value["failure"] is None and value["warning_seen"] is False
        assert value["module"]==CONTROL4 and value["kind"]==stage["kind"]
        assert value["command"]==stage["command"] and value["cwd"]==stage["cwd"]
        assert value["log_sha256"]==stage["log_sha256"]
        assert value["dependency_context_sha256"]==spec["context_sha256"]
        assert value["source_hashes_before"]==value["source_hashes_after"]=={CONTROL4:item["source_sha256"]}
        assert value["object_hashes_after"]=={CONTROL4:wanted_object}
        expected_before=None if stage["kind"]=="compile" else wanted_object
        assert value["object_hashes_before"]=={CONTROL4:expected_before}
        assert value["address_space_limit_bytes"]==CAP and len(value["cpu_affinity"])==1
        assert value["direct_dependency_bindings"]=={
            name:original_context["dependencies"][name]["object"] for name in (PREFIX,TEMPORAL)}
        if stage["kind"] in ("compile","audit"):
            assert observed_axioms(bodies[stage["log_member"]].decode())==spec["original_observed_axioms"]
        else:
            assert bodies[stage["log_member"]].decode()=="replaying "+CONTROL4+"\n"
        receipt_pins.append({"name":stage["name"],"sha256":stage["receipt_sha256"],"status":"PASS"})
    assert module["stage_receipts"]==receipt_pins
    audit=bodies[spec["audit_member"]]
    assert len(audit)==spec["audit_bytes"] and sha(audit)==spec["audit_sha256"]
    assert len(re.findall(r"(?m)^example\b",audit.decode()))==4
    assert len(re.findall(r"(?m)^#print axioms ",audit.decode()))==4
    source=bodies[item["source_member"]]
    assert [s.strip()[7:] for s in source.decode().splitlines() if s.strip().startswith("import ")]==[PREFIX,TEMPORAL]
    for role,suffix in (("source",".lean"),("object",".olean")):
        raw=bodies[item[role+"_member"]]
        assert len(raw)==item[role+"_bytes"] and sha(raw)==item[role+"_sha256"]
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==spec[role+"_git_blob"]
        dest=CONTEXT/module_path(CONTROL4,suffix)
        assert not dest.exists()
        put(dest,raw);dest.chmod(0o444)
    assert reuse["module"]["source"]["sha256"]==item["source_sha256"]
    assert reuse["module"]["object"]["sha256"]==item["object_sha256"]
    assert reuse["module"]["audit"]["sha256"]==spec["audit_sha256"]
    assert not (CONTEXT/module_path(CONTROL4,".trace")).exists()
    for name,pin in spec["preserved_members"].items():
        raw=bodies[name]
        assert len(raw)==pin["bytes"] and sha(raw)==pin["sha256"]
        put(EVIDENCE/"original-control4"/relative(name),raw)
    record("original-control4-import.json",{
        "status":"REUSED_ORIGINAL_STANDALONE_CONTROL4_ACCEPTANCE","module":CONTROL4,
        "original_source_commit":origin["source_commit"],
        "original_source_packet_commit":spec["original_source_packet_commit"],
        "original_run_id":run["id"],"original_job_id":job["id"],"original_attempt":1,
        "original_archive_path":str(archive.relative_to(ROOT)),
        "original_archive_git_blob":origin["git_blob"],"original_archive_bytes":origin["bytes"],
        "original_archive_sha256":origin["sha256"],"original_manifest_sha256":origin["manifest_sha256"],
        "original_members_checked":78,"original_manifest_pins_checked":77,
        "original_acceptance_sha256":spec["acceptance_sha256"],
        "original_module_acceptance_sha256":spec["module_acceptance_sha256"],
        "original_dependency_context_sha256":spec["context_sha256"],
        "original_independent_review_sha256":spec["review"]["sha256"],
        "original_reuse_bindings_sha256":spec["reuse_bindings"]["sha256"],
        "original_source_sha256":item["source_sha256"],"original_object_sha256":item["object_sha256"],
        "original_audit_sha256":spec["audit_sha256"],"original_endpoints":spec["expected_endpoints"],
        "original_expanded_type_count":4,"original_native_stage_count":3,
        "original_context_modules_matched":3,"source_object_files":2,
        "canonical_replay_key":None,"trace":None,"standalone_provenance_retained":True,
        "canonical_verifier_invoked":False,"new_compilations":0,"new_replays":0,
        "new_mathematical_credit":0,"new_trace_files":0,"new_ledger_entries":0,
        "ledger_written":False,"preserved_original_member_count":len(spec["preserved_members"])})
    return {CONTROL4:item}


def read_defs_bound_file(binding):
    assert isinstance(binding,dict)
    assert is_hex(binding["commit"],40) and is_hex(binding["git_blob"],40)
    assert is_hex(binding["sha256"],64) and isinstance(binding["bytes"],int) and binding["bytes"]>0
    path=HERE/relative(binding["local_file"])
    check(path,binding["sha256"],binding["bytes"])
    assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==binding["git_blob"]
    origin=binding["commit"]+":"+str(relative(binding["path"]))
    assert git("rev-parse",origin).decode().strip()==binding["git_blob"]
    return path


def restore_original_defs(closure,intake):
    """Reuse original cached Defs bytes with separate full92 recorded acceptance."""
    assert closure["project_module_count"]==5
    assert closure["project_order"]==[FOUNDATION,PREFIX,TEMPORAL,CONTROL4,DEFS]
    spec=intake["defs"]
    assert spec["status"]=="BOUND_ORIGINAL_GLOBAL2_CUSTODY_AND_FULL92_RECORDED_ACCEPTANCE"
    assert spec["expected"]==DEFS_EXPECTED
    assert is_hex(spec["carrier_commit"],40)
    assert spec["carrier_prefix"]==DEFS_CARRIER_PREFIX
    item=next(m for m in closure["modules"] if m["module"]==DEFS)
    assert item==DEFS_EXPECTED["module_binding"] and item["imports"]==[FOUNDATION]
    names={"archive":"original-artifact.zip","custody_binding":"DEFS_CUSTODY_BINDING.json",
        "member_map":"ORIGINAL_MEMBERS.json","transport_receipt":"TRANSPORT_RECEIPT.json"}
    paths={}
    for role,name in names.items():
        binding=spec[role]
        assert binding["commit"]==spec["carrier_commit"]
        assert binding["path"]==spec["carrier_prefix"]+"/"+name
        paths[role]=read_defs_bound_file(binding)
    review_path=read_defs_bound_file(spec["independent_intake"])
    raw_review=review_path.read_bytes()
    reviewed=json.loads(raw_review)
    assert reviewed["status"]=="ORIGINAL_GLOBAL2_DEFS_BYTE_INTAKE_PASS"
    assert reviewed["module"]==DEFS and reviewed["carrier_commit"]==spec["carrier_commit"]
    assert reviewed["original"]==DEFS_EXPECTED["global2_original"]
    assert reviewed["original_module_record"]==DEFS_EXPECTED["global2_record"]
    assert reviewed["selected_member_pins"]==DEFS_EXPECTED["selected_members"]
    assert reviewed["original_computed_key"]==DEFS_EXPECTED["prior_full92_module_key"]
    assert reviewed["prior_acceptance_source_commit"]==DEFS_EXPECTED["prior_full92_source_commit"]
    for key in ("checks_failed","new_Lean_compilations","new_kernel_replays",
                "new_imported_audits","new_provider_proof_calls"):
        assert reviewed[key]==0
    for key in ("original_zip_transport_digest_and_identity_matched","all_selected_crc_sha256_verified",
                "original_global2_manifest_exact","original_full92_source_and_key_binding_verified"):
        assert reviewed[key] is True
    assert reviewed["global2_fresh_acceptance_claimed"] is False
    assert reviewed["ledger_or_trace_constructed"] is False
    archive=paths["archive"]
    original=DEFS_EXPECTED["global2_original"]
    assert spec["archive"]["format"]=="zip"
    assert spec["archive"]["bytes"]==original["artifact_bytes"]
    assert spec["archive"]["sha256"]==original["artifact_sha256"]
    receipt=json.loads(paths["transport_receipt"].read_bytes())
    assert receipt["status"]=="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"
    assert receipt["original"]==original and receipt["original_archive_sha256"]==original["artifact_sha256"]
    assert receipt["original_archive_bytes"]==original["artifact_bytes"]
    assert receipt["artifact_download_attempts"]==1 and receipt["proof_native_commands"]==0
    assert receipt["mathematical_acceptance"] is None and receipt["all_original_bytes_preserved"] is True
    assert receipt["global2_defs_status"]=="present_unselected_cache_object"
    assert receipt["global2_fresh_replay_status"]=="not_claimed"
    custody=json.loads(paths["custody_binding"].read_bytes())
    assert custody["schema"]=="p196-global2-defs-custody-with-separate-prior-acceptance-v1"
    assert custody["status"]=="EXACT_ORIGINAL_CACHED_DEFS_BYTES_BOUND"
    assert custody["original"]==original and custody["original_global2_module_record"]==DEFS_EXPECTED["global2_record"]
    assert custody["global2_fresh_acceptance"] is False and custody["fresh_native_execution"]==0
    assert custody["mathematical_acceptance"] is None
    members=json.loads(paths["member_map"].read_bytes())
    assert members["schema"]=="p196-original-global2-directory-and-selected-member-map-v1"
    assert members["original"]==original and members["selected_member_count"]==6
    assert set(members["selected_members"])==set(DEFS_EXPECTED["selected_members"])
    assert custody["selected_members"]==members["selected_members"]
    bodies={}
    with zipfile.ZipFile(archive,"r") as zipped:
        infos=zipped.infolist()
        assert 0<len(infos)<=2048
        directory={}
        total=0
        for info in infos:
            name=info.filename
            safe=PurePosixPath(name)
            assert 0<len(name.encode())<=512 and str(safe)==name and not safe.is_absolute()
            assert "\\" not in name and all(ord(c)>=32 and ord(c)!=127 for c in name)
            assert all(p not in ("",".","..") and p.casefold()!=".git" for p in safe.parts)
            assert info.orig_filename==name and name not in directory and not info.is_dir()
            assert not(info.external_attr&0x10) and ((info.external_attr>>16)&0o170000) in (0,0o100000)
            assert not(info.flag_bits&1) and info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
            assert 0<=info.file_size<=64*1024**2 and 0<=info.compress_size<=64*1024**2
            total+=info.file_size
            assert total<=256*1024**2
            directory[name]=info
        assert members["original_member_count"]==len(directory)
        assert set(members["directory"])==set(directory)
        for name,info in directory.items():
            assert members["directory"][name]=={"bytes":info.file_size,"crc32":format(info.CRC,"08x"),
                "compressed_bytes":info.compress_size,"compression":info.compress_type,"header_offset":info.header_offset}
        for name,pin in DEFS_EXPECTED["selected_members"].items():
            info=directory[name]
            data=zipped.read(info)
            assert len(data)==info.file_size==pin["bytes"] and sha(data)==pin["sha256"]
            assert (binascii.crc32(data)&0xffffffff)==info.CRC
            exported=members["selected_members"][name]
            assert exported["bytes"]==len(data) and exported["sha256"]==sha(data)
            assert exported["crc32"]==format(info.CRC,"08x")
            assert exported["git_blob"]==hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
            bodies[name]=data
    manifest=json.loads(bodies["manifest.json"])
    report=json.loads(bodies["verification.json"])
    ledger_binding=json.loads(bodies["native_replay_ledger_binding.json"])
    assert manifest["source_commit"]==manifest["github_sha"]==original["head_sha"]
    assert str(manifest["run_id"])==str(original["run_id"]) and str(manifest["run_attempt"])=="1"
    assert manifest["toolchain"]==DEFS_EXPECTED["toolchain"]
    assert manifest["compiler_version_from_report"]==DEFS_EXPECTED["compiler_version"]
    assert manifest["verification_script_sha256"]==DEFS_EXPECTED["official_verifier_sha256"]==VERIFIER_SHA
    assert manifest["gate_status"]=="passed" and manifest["module_count"]==len(manifest["modules"])==167
    rows={row["module"]:row for row in manifest["modules"]}
    assert len(rows)==167 and rows[DEFS]==DEFS_EXPECTED["global2_record"]
    all_pins={}
    for row in manifest["modules"]:
        for pin in row["files"]:
            name=pin["path"]
            assert name not in all_pins and directory[name].file_size==pin["bytes"]
            all_pins[name]=pin
    assert len(all_pins)==members["original_module_manifest_pin_count"]==501
    assert report["status"]=="passed" and report["source_commit"]==original["head_sha"]
    assert report["source_modules_sha256"][DEFS]==item["source_sha256"]
    assert DEFS not in report["requested_build_modules"]
    assert DEFS not in report["phases"]["kernel_replay"]["accepted_module_keys"]
    assert sha(bodies["verification.json"])==manifest["report_sha256"]==ledger_binding["report_sha256"]
    assert ledger_binding["source_commit"]==original["head_sha"]
    assert ledger_binding["status"]=="EXACT_OFFICIAL_LEDGER_COPY" and ledger_binding["entries_created_or_modified"] is False
    foundation=next(m for m in closure["modules"] if m["module"]==FOUNDATION)
    for role,suffix in (("source",".lean"),("object",".olean"),("trace",".trace")):
        actual=next(p for p in rows[FOUNDATION]["files"] if p["path"]=="lean/"+str(module_path(FOUNDATION,suffix)))
        assert actual["bytes"]==foundation[role+"_bytes"] and actual["sha256"]==foundation[role+"_sha256"]
    key=sha(DEFS_EXPECTED["toolchain"].encode()+bodies[item["object_member"]]+bodies[item["trace_member"]])
    assert key==item["original_accepted_key"]==rows[DEFS]["computed_kernel_key"]
    assert key==custody["computed_original_byte_key"]==DEFS_EXPECTED["prior_full92_module_key"]
    full_spec=spec["prior_full92_report"]
    assert full_spec==DEFS_EXPECTED["prior_full92_report"]
    full_path=ROOT/relative(full_spec["repository_path"])
    check(full_path,full_spec["sha256"],full_spec["bytes"])
    assert git("rev-parse","HEAD:"+str(full_path.relative_to(ROOT))).decode().strip()==full_spec["git_blob_sha1"]
    full_raw=full_path.read_bytes()
    full=json.loads(full_raw)
    assert full["status"]=="passed" and full["source_commit"]==DEFS_EXPECTED["prior_full92_source_commit"]
    assert full["toolchain"]==DEFS_EXPECTED["toolchain"] and full["compiler_version"]==DEFS_EXPECTED["compiler_version"]
    assert full["verification_script_sha256"]==VERIFIER_SHA
    for phase in ("rules","build","kernel_replay","axioms"):
        assert full["phases"][phase]["status"]=="passed"
    assert full["source_modules_sha256"][DEFS]==item["source_sha256"]
    assert full["phases"]["kernel_replay"]["accepted_module_keys"][DEFS]==key
    source=bodies[item["source_member"]]
    assert [line.strip()[7:] for line in source.decode().splitlines() if line.strip().startswith("import ")]==[FOUNDATION]
    for role,suffix in (("source",".lean"),("object",".olean")):
        dest=CONTEXT/module_path(DEFS,suffix)
        put(dest,bodies[item[role+"_member"]]);dest.chmod(0o444)
    put(EVIDENCE/"original-import-traces"/(DEFS+".trace"),bodies[item["trace_member"]])
    for name,data in bodies.items():
        put(EVIDENCE/"original-defs-members"/relative(name),data)
    for role in ("custody_binding","member_map","transport_receipt"):
        put(EVIDENCE/"original-defs-custody"/paths[role].name,paths[role].read_bytes())
    put(EVIDENCE/"original-defs-custody"/review_path.name,raw_review)
    put(EVIDENCE/"original-defs-custody"/"full92-verification.original.json",full_raw)
    record("original-defs-import.json",{
        "status":"REUSED_ORIGINAL_FULL92_ACCEPTANCE_WITH_CACHED_GLOBAL2_BYTES","module":DEFS,
        "original_full92_source_commit":full["source_commit"],"original_full92_report_sha256":sha(full_raw),
        "original_global2":original,"carrier_commit":spec["carrier_commit"],
        "original_archive":spec["archive"],"original_independent_intake":spec["independent_intake"],
        "original_source_sha256":item["source_sha256"],"original_object_sha256":item["object_sha256"],
        "original_trace_sha256":item["trace_sha256"],"original_accepted_key":key,
        "global2_original_module_record":rows[DEFS],"global2_fresh_acceptance":False,
        "original_selected_member_count":6,"source_object_files":2,
        "original_trace_kept_as_evidence_only":True,"ledger_written":False,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0})
    return {DEFS:item}


def prepare():
    scope=preflight()
    closure=json.loads(CLOSURE.read_text())
    intake=json.loads(INTAKE.read_text())
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    assert closure["project_module_count"]==5
    assert closure["project_order"]==[FOUNDATION,PREFIX,TEMPORAL,CONTROL4,DEFS]
    assert [m["module"] for m in closure["modules"]]==[FOUNDATION,PREFIX,TEMPORAL,CONTROL4,DEFS]
    original_two={**closure,"project_module_count":2,
        "project_order":[FOUNDATION,PREFIX],"modules":closure["modules"][:2]}
    original_three={**closure,"project_module_count":3,
        "project_order":[FOUNDATION,PREFIX,TEMPORAL],"modules":closure["modules"][:3]}
    original_four={**closure,"project_module_count":4,
        "project_order":[FOUNDATION,PREFIX,TEMPORAL,CONTROL4],"modules":closure["modules"][:4]}
    old=restore_original_imports(original_two,intake)
    old.update(restore_original_temporal(original_three,intake))
    old.update(restore_original_control4(original_four,intake))
    old.update(restore_original_defs(closure,intake))
    assert set(old)=={FOUNDATION,PREFIX,TEMPORAL,CONTROL4,DEFS}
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
        assert len(dependencies)==5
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
            "old_module_count":5,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":10,"lake_trace_synthesized":False,"ledger_written":False})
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
        assert self.bound["old_module_count"]==5 and len(self.bound["dependencies"])==5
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
        print("R95_DEEPER_CONTROLS4_STAGE "+json.dumps({"name":name,**receipt}),flush=True)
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
                "original_source_packet_commit":target["source_commit"],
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
            print("R95_DEEPER_CONTROLS4_MODULE_ACCEPTED "+json.dumps(accepted),flush=True)
        self.require_integrity()
        assert len(self.receipts)==3 and len(self.accepted)==1
        assert set(self.accepted)==set(EXPECTED_MODULES)
        assert [e for t in self.scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
        preflight()
        record("accepted-targets.json",{"status":"STANDALONE_ACCEPTED_ALL_TARGETS",
            "mode":"standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit",
            "source_commit":git("rev-parse","HEAD").decode().strip(),
            "original_source_packet_commits":self.scope["source_commits"],
            "modules":self.accepted,"endpoint_count":2,"explicit_imported_types":2,
            "strict_compilations":1,"official_same_object_replays":1,"native_processes":3,
            "old_source_object_files_unchanged":10,"old_module_builds":0,"old_module_replays":0,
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
            "context_artifact_name":"serotine95-h-prefix-native-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-h-prefix-native-preflight.log","r95-h-prefix-native-preparation.log","r95-h-prefix-native-native.log"):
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
    bundle=TEMP/"r95-h-prefix-native-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_H_PREFIX_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw),"mode":"standalone"}),flush=True)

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
