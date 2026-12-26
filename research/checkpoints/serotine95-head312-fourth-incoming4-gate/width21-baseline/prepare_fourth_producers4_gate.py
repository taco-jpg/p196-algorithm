#!/usr/bin/env python3
"""Incoming upper cuts, ForwardSeventh, and repaired Q9: three modules, six endpoints, nine strict stages; nine original-object inputs, with boundary custody required."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, stat, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-fourth-producers4-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-fourth-producers4-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"ORIGINAL_TWO_INTAKE.json"
CLOSURE=HERE/"original-two-dependency-closure.json"
ALIGNMENT_INTAKE=HERE/"ALIGNMENT_INTAKE.json"
ADDITIONAL_INTAKES=HERE/"ADDITIONAL_INTAKES.json"
FULL_CLOSURE=HERE/"DEPENDENCY_CLOSURE.json"
SOURCE_PACKET="research/checkpoints/serotine95-fourth-producers4-gate"
SOURCE_PACKET_COMMIT="c196d5490dce687e6aec215b09433d13973da474"  # Root-bound exact prepared source/review snapshot.
BRANCH="research/serotine95-mixed-prefix-20261224"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
ALIGNMENT="P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment"
CLASSIFIER="P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier"
UNION_PHYSICAL="P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical"
PAIR_ARITHMETIC="P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic"
FIFTH_ARITHMETIC="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic"
FIFTH_PHYSICAL="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical"
SIX_SUPPORT="P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport"
Q9="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic"
FINITE1="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor1"
BOUNDARY="P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"
BOUNDARY_INTAKE=HERE/"BOUNDARY_INTAKE.json"
BOUNDARY_EXPECTED_SOURCE=json.loads(r"""{"module":"P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","source":{"bytes":4946,"sha256":"4e06c9a4c124b9d02cd229740cb0ada4c3b9f8f57548b5004754e4ecbe5724b1","git_blob":"709a3b192773596e9d3c37dd8e95374de5b31ffa"},"audit":{"bytes":779,"sha256":"b5423dd6290e1e73d3a676fafe33d1c02b4e5dac9697328e0f669611db7503fa","git_blob":"fd5ff83ae4778a46b6dae8a0e0b25a70b6e673e8"},"imports":["P196.Foundations.LychrelDigitSums"],"source_imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero"]}""")
BOUNDARY_OBJECT={"bytes":364648,"sha256":"402d712d3aad4bda63c12d561de637c77b34454b4a38b80392608b2d4b3d9853"}

BOUNDARY_CHUNK_STORAGE_SCHEMA="p196-boundary-chunk-only-storage-v1"
BOUNDARY_CHUNK_ORIGINAL=json.loads(r"""{"run_id":51844442989,"run_attempt":1,"job_id":160282493031,"head_sha":"043c5f4ed16ac4cdb6ff27e296ab05565c4f4b73","conclusion":"success","artifact_id":17871995210,"artifact_bytes":54681896,"artifact_sha256":"3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa","metadata_checkpoint":"6bfc033f58508ddbeb6271802a73f79f1d451e2b"}""")
BOUNDARY_CHUNK_RECOVERY=json.loads(r"""{"schema":"p196-boundary-original-artifact-recovery-provenance-v1","prior_transport":{"run_id":51846648827,"job_id":160289627001,"activation_head":"9d121df94cd02e0aa612547df6b5cca6a836813d","conclusion":"failure","error":"API_HTTP_422","stage":"preserve-original-archive","original_zip_verified":true,"original_artifact_download_attempts":1,"created_git_blob_count":0,"carrier_commit":null,"receipt":{"commit":"c2620f86bd6f683e1f53fbaab97c2730cdcf3aef","path":"research/checkpoints/serotine95-classifier-transport-failure-inspection/boundary-case/evidence/run-51849625545-1/members/RECEIPT.json","bytes":1343,"sha256":"89ef501ad4a142f44ca3a98a1a9d25e3c67d0c685ed730649d357d6c7820bfcf","git_blob":"5fbe3f14fa59300bfd09c53a13e4bcf928c0ee13"},"partial_blobs":{"commit":"c2620f86bd6f683e1f53fbaab97c2730cdcf3aef","path":"research/checkpoints/serotine95-classifier-transport-failure-inspection/boundary-case/evidence/run-51849625545-1/members/PARTIAL_BLOBS.json","bytes":507,"sha256":"4336014871ae696d7e1e09ecbf068cb17412f3df8877ae47be18d1ff74846924","git_blob":"0cffdf26fcced7501a6ae13faac4a7b61df5688a"}},"inspection":{"commit":"c2620f86bd6f683e1f53fbaab97c2730cdcf3aef","path":"research/checkpoints/serotine95-classifier-transport-failure-inspection/boundary-case/evidence/run-51849625545-1/ORIGINAL_INSPECTION.json","bytes":252553,"sha256":"e203e9c6ed487131dadf953e32a2cc27020f2405febcba67f606af4cfd2d0692","git_blob":"f1f917c852e7d6ec5dfa0e8ab2672c065c962ae7"},"authorized_acquisitions":{"prior":1,"current":1,"total":2},"reason":"The same original ZIP was acquired and digest-verified once, but its first whole-file Git blob POST failed with API_HTTP_422. No original blob or chunk was recorded. This authorizes one bounded reacquisition and chunk-only preservation."}""")
BOUNDARY_CHUNK_CARRIER="research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/original-byte-carrier"
BOUNDARY_CHUNK_RAW_CACHE={}
ADDITIONAL_MODULES=[SIX_SUPPORT,PAIR_ARITHMETIC,FIFTH_ARITHMETIC,FIFTH_PHYSICAL,Q9,BOUNDARY]
EXPECTED_OLD_MODULES=[FOUNDATION,PREFIX,ALIGNMENT,*ADDITIONAL_MODULES]
EXPECTED_MODULES=["P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts","P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNinePhysical"]
EXPECTED_ENDPOINTS=["P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts.two_step_head34_nine_one_nine_eighteen_eighth_le_nine","P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts.two_step_head34_nine_one_nine_eighteen_upper_seventh_zero","P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure.nine_step_nine_nine_one_sixth_eighteen_forces_initial_upper_sixth","P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure.nine_step_nine_nine_eighteen_sixth_tail_cases","P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure.nine_step_nine_nine_eighteen_seventh_tail_profile","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNinePhysical.nine_step_fourth_nine_joint_support"]
ALIGNMENT_ENDPOINTS=[ALIGNMENT+".six_step_third_alignment",ALIGNMENT+".canonical_six_step_third_alignment"]
CLASSIFIER_DESCRIPTOR_BINDING=json.loads(r"""{"commit":"f35c1a00d15ee8fd85dc5e654e5d077039ef3d00","path":"research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51800149642-1/independent_intake/CLASSIFIER_INTAKE_BOUND.json","local_file":"original_intake_descriptors/CLASSIFIER_INTAKE_BOUND.json","bytes":16301,"sha256":"af95e4966b40a71b79b242287a282250f2943b9e922b5877170869b383940aa5","git_blob":"e962760a0e1125d8ec845ad98358ef7ba793f454"}""")
CLASSIFIER_EXPECTED=json.loads(r"""{"module":"P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier","run_id":51800149642,"run_attempt":1,"source_commit":"738ac8f704dc5c5f45a91f923ffa65089fc9e73d","original_source_packet_commit":"2a109f92de6b861ea19cf0088536d4d0affd924d","target_index":1,"source":{"bytes":111100,"sha256":"b10a7bd1b2bcbb263f1f870afaa63ef17652705fc75b191d9024c10bf9814918","git_blob":"3161e64e215eddd67feac7f784a953690a58a91f"},"audit":{"bytes":639,"sha256":"a1ca9af6a946741cb2235cbd8b2e799fdfbdc48c1c4c1be8a6a5a108e91cb0cc","git_blob":"67fc343c43cbe7a074062fa330e27af5f0d950eb"},"imports":["P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport"],"source_imports":["Std","P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier.candidate_support"]}""")
CLASSIFIER_OBJECT=json.loads(r"""{"bytes":2556392,"sha256":"c6bbc60256eb5bf73ecfac8b7a03e2d5491327a26f0d891de1c3ddb7688097bd"}""")
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"
PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
ALIGNMENT_RUN=51700876983
ALIGNMENT_HEAD="7bab2c9ef0bfc6a8f68ebfa49e4453e716930582"
ALIGNMENT_SOURCE_SHA="9835eb35d033088129c7b0aee2a9352149a744573b21f6427b4fca40462b980a"
ALIGNMENT_AUDIT_SHA="6ed844f095d0d2bb1f51383732a15da9e03c57fe6d51030d4696170b30f59fae"
ALIGNMENT_ARCHIVE_SHA="bc12ed55b765d9b6b662a384d3f620acf9e4f700819a841f418dca14f1dacc81"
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

Q9_DESCRIPTOR_BINDING=json.loads(r"""{"commit":"8a903f9783f38cc880a2e268112fedfebd404b5b","path":"research/checkpoints/serotine126-q9-original-byte-intake/Q9_INTAKE_BOUND.json","local_file":"original_intake_descriptors/Q9_INTAKE_BOUND.json","bytes":42479,"sha256":"974a69368a9fd995b9ad4890d0a0cb575a3c3f5712e70f249837917da65f5ead","git_blob":"8433c8511c2f37ac6521b353c93ff88a31b9f46a"}""")
Q9_EXPECTED=json.loads(r"""{"module":"P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic","run_id":51785343977,"run_attempt":1,"job_id":160094092615,"source_commit":"b46cca6756f55d4925c26d7aa4efa9bd9419a906","original_source_packet_commit":"13191d6e78329053e67606473991c8906b217e94","target_index":1,"source":{"bytes":29132,"sha256":"5a660a2b43108da489eda6b8ae4e533f1ddf11b2a4a33e4499a6b685444ac52e","git_blob":"8a06bdae7b882cfab785458011204c5a9d414d95"},"audit":{"bytes":8386,"sha256":"2c172ca7b5d0ce3d9b0282a5114830d9e3330a45f4c03e05a6a0bb4af3b5f221","git_blob":"958f71789305f6178834ca1b0e2116f1b9f77289"},"imports":["P196.Foundations.LychrelDigitSums"],"source_imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.future_fifth_support","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_two_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_six_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_four_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_eight_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_nine_fifth_tuple_cover"]}""")
Q9_OBJECT=json.loads(r"""{"bytes":24831688,"sha256":"6e28c972dbed060aa05680c27d8030adf089df8fd5a0ca9737f8227e7dd9cb47","git_blob":"42a863e99d30bde412a6b9f59ce6971d5e73df59"}""")
CONTROL_FILES=(
 "BOUNDARY_INTAKE.json",
 "BOUND_SEVENTH_Q9_SOURCE_API_BINDINGS.json",
 "BOUND_SEVENTH_Q9_CONTROL_DELTA.json",
 "BOUND_SEVENTH_Q9_PREPARATION_MANIFEST.json",
 "BOUND_SEVENTH_Q9_STATIC_CHECKS.json",
 "reviews/UpperCuts.COMBINED_REVIEW.json",
 "reviews/ForwardSeventh.COMBINED_REVIEW.json",
 "reviews/GrowingBoundary.COMBINED_REVIEW.json",
 "BOUNDARY_FRONTIER_CONTROL_DELTA.json",
 "BOUNDARY_FRONTIER_PREPARATION.json",
 "original_intake_descriptors/Q9_INTAKE_BOUND.json",
 "original-q9-intake-review.json",
 "READY_FIFTH3_CONTROL_DELTA.json",
 "READY_FIFTH3_PREPARATION_MANIFEST.json",
 "READY_FIFTH3_SOURCE_API_BINDINGS.json",
 "READY_FIFTH3_STATIC_CHECKS.json",
 "reviews/Q9Physical.COMBINED_REVIEW.json",
 "reviews/Forward17.COMBINED_REVIEW.json",
 "reviews/Finite1.COMBINED_REVIEW.json",
 "scope.json",
 "SOURCE_MANIFEST.json",
 "ALIGNMENT_INTAKE.json",
 "ADDITIONAL_INTAKES.json",
 "original_intake_descriptors/CLASSIFIER_INTAKE_BOUND.json",
 "original-classifier-partial-intake-review.json",
 "PHYSICAL3_CONTROL_DELTA.json",
 "PHYSICAL3_PREPARATION_MANIFEST.json",
 "PHYSICAL3_SOURCE_API_BINDINGS.json",
 "PHYSICAL3_STATIC_CHECKS.json",
 "original_intake_descriptors/SIX_SUPPORT_INTAKE_BOUND.json",
 "original_intake_descriptors/PAIR_ARITHMETIC_INTAKE_BOUND.json",
 "original_intake_descriptors/FIFTH_ARITHMETIC_INTAKE_BOUND.json",
 "original_intake_descriptors/FIFTH_PHYSICAL_INTAKE_BOUND.json",
 "ORIGINAL_INPUTS.json",
 "reviews/Classifier.COMBINED_REVIEW.json",
 "reviews/PhysicalUnion.COMBINED_REVIEW.json",
 "reviews/Physical13.COMBINED_REVIEW.json",
 "reviews/Physical11.COMBINED_REVIEW.json",
 "DEPENDENCY_CLOSURE.json",
 "ORIGINAL_TWO_INTAKE.json",
 "original-two-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "original_provider.py",
 "prepare_fourth_producers4_gate.py",
 "research-serotine95-fourth-producers4.yml.txt",
 "CONTROL_DELTA.json",
 "READINESS.json",
 "CHECKPOINT.md",
 "baseline-controller.py.txt",
 "baseline-workflow.yml.txt",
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
 "LOG_BOUND_ALIGNMENT_CONSTRAINTS.json",
)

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

def load_scope(armed=True):
    scope=json.loads(SCOPE.read_text())
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==6
    assert scope["old_module_count"]==9
    assert scope["selected_old_modules"]==EXPECTED_OLD_MODULES
    assert scope["source_commit"]==SOURCE_PACKET_COMMIT
    assert scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert scope["status"]=="FROZEN", "BLOCKED: bound-seventh-Q9 scope is not frozen"
        assert scope["source_api_review"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert is_hex(SOURCE_PACKET_COMMIT,40), "BLOCKED: source snapshot not bound"
        assert is_hex(scope["activation_base"],40)
        assert isinstance(scope["root_control_review"],dict)
        assert scope["raw_original_alignment_acceptance_ready"] is True
        assert scope["raw_additional_acceptance_ready"] is True
        assert scope["raw_boundary_acceptance_ready"] is True, "BLOCKED: original boundary custody and intake pending"
        assert scope["source_api_reviews_complete"] is True
    return scope

def alignment_spec(scope):
    check(ALIGNMENT_INTAKE,scope["alignment_intake_sha256"])
    spec=json.loads(ALIGNMENT_INTAKE.read_text())
    assert spec["status"]=="ORIGINAL_ALIGNMENT_MODULE_INTAKE_VERIFIED"
    expected=spec["expected"]
    assert expected["module"]==ALIGNMENT and expected["run_id"]==ALIGNMENT_RUN
    assert expected["run_attempt"]==1 and expected["source_commit"]==ALIGNMENT_HEAD
    assert expected["original_source_packet_commit"]=="c4042e38f25b945cc4b9e263ea78a35154aa6ef1"
    assert expected["source"]["bytes"]==15750 and expected["source"]["sha256"]==ALIGNMENT_SOURCE_SHA
    assert expected["audit"]["bytes"]==2795 and expected["audit"]["sha256"]==ALIGNMENT_AUDIT_SHA
    assert expected["endpoints"]==ALIGNMENT_ENDPOINTS
    metadata=spec["original_artifact_metadata"]
    assert metadata["artifact_id"]==17813664804 and metadata["bytes"]==7187459
    assert metadata["sha256"]==ALIGNMENT_ARCHIVE_SHA
    assert metadata["run_id"]==ALIGNMENT_RUN and metadata["job_id"]==159821707475
    assert metadata["source_commit"]==ALIGNMENT_HEAD
    assert metadata["raw_payload_status"]=="VERIFIED_ORIGINAL_BYTES"
    for name in ("archive","manifest","accepted_module","source_member","audit_member","object",
                 "dependency_context","run_identity","native_result","intake_review"):
        assert isinstance(spec[name],dict), "BLOCKED: original alignment "+name+" not intaken"
    assert isinstance(spec["stage_receipts"],list) and len(spec["stage_receipts"])==3
    assert isinstance(spec["stage_logs"],list) and len(spec["stage_logs"])==3
    assert isinstance(spec["stage_started"],list) and len(spec["stage_started"])==3
    assert spec["canonical_replay_key"] is None and spec["trace"] is None
    assert spec["old_builds"]==spec["old_replays"]==0
    assert spec["unused_original_inverse_not_restored"] is True
    return spec

def preflight():
    scope=load_scope()
    assert os.environ.get("GITHUB_ACTIONS")=="true"
    assert os.environ.get("GITHUB_REPOSITORY")=="taco-jpg/p196-algorithm"
    assert os.environ.get("GITHUB_EVENT_NAME")=="push"
    assert os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH
    assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
    assert os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()
    assert "LEAN4CHECKER" not in os.environ
    fetch_commit(scope["activation_base"]);fetch_commit(SOURCE_PACKET_COMMIT)
    base=scope["activation_base"]
    assert git("merge-base","--is-ancestor",base,"HEAD")==b""
    assert git("diff","--exit-code",base,"--","lean","tools")==b""
    assert git("ls-files","--others","--exclude-standard","--","lean","tools")==b""
    for path in CONTROL_PATHS:
        assert git("show",base+":"+path)==(ROOT/path).read_bytes()
    check(ROOT/"tools/verify.py",VERIFIER_SHA)
    check(CLOSURE,CLOSURE_SHA,4268)
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    check(INTAKE,scope["original_two_intake_sha256"])
    check(FULL_CLOSURE,scope["full_closure_sha256"])
    check(HERE/"LOG_BOUND_ALIGNMENT_CONSTRAINTS.json","43b9f6bb7aa5879d1be68f1e42f5fb29063642ae64e238eb72ea1b59b9892cd7",7204)
    graph=json.loads(FULL_CLOSURE.read_text())
    assert graph["old_modules"]==EXPECTED_OLD_MODULES
    assert graph["new_modules"]==EXPECTED_MODULES
    assert graph["new_endpoints"]==EXPECTED_ENDPOINTS
    assert graph["old_native_calls"]==0
    additional=additional_specs(scope)
    assert [s["expected"]["module"] for s in additional]==ADDITIONAL_MODULES
    assert graph["project_order"]==EXPECTED_OLD_MODULES+EXPECTED_MODULES
    assert set(graph["edges"])==set(graph["project_order"])
    seen={"Std"}
    for module in graph["project_order"]:
        assert set(graph["edges"][module])<=seen
        seen.add(module)
    for target in scope["targets"]:
        assert graph["edges"][target["module"]]==target["source_imports"]
    for item in additional:
        assert graph["edges"][item["expected"]["module"]]==item["expected"]["source_imports"]
    spec=alignment_spec(scope)
    # Authentic review/archive origins are required before any provider or native call.
    bound_origin(spec["intake_review"])
    archive=spec["archive"]
    assert archive["bytes"]==7187459 and archive["sha256"]==ALIGNMENT_ARCHIVE_SHA
    assert archive["format"]=="zip"
    bound_origin(archive)
    root_review=bound_origin(scope["root_control_review"])
    put(EVIDENCE/"controls"/"ROOT_CONTROL_REVIEW.json",root_review)
    allowed={"research-serotine95-fourth-producers4.yml","research-serotine95-metadata.yml"}
    assert all(p.name in allowed for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    workflow=ROOT/".github/workflows/research-serotine95-fourth-producers4.yml"
    assert workflow.read_bytes()==(HERE/"research-serotine95-fourth-producers4.yml.txt").read_bytes()
    paths=git("diff","--name-only",base,"HEAD").decode().splitlines()
    assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}
    manifest_path=HERE/"SOURCE_MANIFEST.json"
    assert git("show",SOURCE_PACKET_COMMIT+":"+str(manifest_path.relative_to(ROOT)))==manifest_path.read_bytes()
    manifest=json.loads(manifest_path.read_text())
    assert manifest["targets"]==scope["targets"]
    for target in scope["targets"]:
        assert target["source_transport_commit"]==target["audit_transport_commit"]==target["review"]["commit"]
        assert target["review"]["path"]==str(HERE.relative_to(ROOT)/relative(target["review"]["local_file"]))
        original_review=target["original_source_review"]
        assert is_hex(original_review["commit"],40)
        relative(original_review["path"])
        for field in ("bytes","sha256","git_blob"):
            assert original_review[field]==target["review"][field]
        for role in ("source","audit"):
            path=ROOT/relative(target[role+"_path"])
            check(path,target[role+"_sha256"],target[role+"_bytes"])
            assert target[role+"_transport_path"]==target[role+"_path"]
            assert is_hex(target[role+"_transport_commit"],40)
            fetch_commit(target[role+"_transport_commit"])
            origin=target[role+"_transport_commit"]+":"+str(relative(target[role+"_transport_path"]))
            assert git("show",origin)==path.read_bytes()
            assert git("rev-parse",origin).decode().strip()==target[role+"_git_blob"]
            assert git("show",SOURCE_PACKET_COMMIT+":"+str(path.relative_to(ROOT)))==path.read_bytes()
        review=json.loads(bound_origin(target["review"]))
        assert review["status"]==target["review"]["status"] and review["blockers"]==[]
        assert review["module"]==target["module"]
        if target["review"]["format"]=="legacy-source-endpoint":
            assert review["source_commit"]==target["source_origin_commit"]
            assert [target["module"]+"."+review["endpoint"]]==target["endpoints"]
            git_key="git_blob"
        else:
            assert target["review"]["format"] in ("expanded-reviewed-commit","expanded-type-digest-reviewed-commit","expanded-normalized-reviewed-commit","expanded-map-reviewed-commit")
            assert review["schema"]=="p196-independent-source-api-review-v1"
            assert review["reviewed_commit"]==target["source_origin_commit"]
            assert review["endpoints"]==target["endpoints"]
            if target["review"]["format"]=="expanded-normalized-reviewed-commit":
                assert review["full_expanded_audit_matches_public_type_after_whitespace_normalization"] is True
                assert review["static_checks_passed"]==13 and review["semantic_checks_passed"]==22
                assert review["checks_passed"]==35
                assert review["native_acceptance"] is False and review["native_calls"]==0
            else:
                if target["review"]["format"] in ("expanded-reviewed-commit","expanded-map-reviewed-commit"):
                    assert review["full_expanded_audit_matches_public_type_byte_for_byte"] is True
                else:
                    assert review["public_type"]["full_expanded_audit_matches_byte_for_byte"] is True
                assert review["checks_failed"]==0
            git_key="git_blob_sha1"
        for role,key in (("source","source"),("audit",target["review"]["audit_field"])):
            item=review[key]
            for field in ("bytes","sha256"):
                assert item[field]==target[role+"_"+field]
            assert item[git_key]==target[role+"_git_blob"]
            if "path" in item:
                reviewed_path=str(relative(item["path"]))
                if reviewed_path.startswith("sources/"):
                    reviewed_path=str(relative(review["packet"])/relative(reviewed_path))
                assert reviewed_path==target[role+"_origin_path"]
            else:
                assert review["schema"]=="p196-independent-fourth-pair-physical-source-review-v1"
                expected_name=target["module"].split(".")[-1]+".lean.txt" if role=="source" else "ImportedAudit.lean.txt"
                assert str(relative(review["packet"])/"sources"/expected_name)==target[role+"_origin_path"]
        source=(ROOT/target["source_path"]).read_text()
        imports=[line.strip()[7:] for line in source.splitlines() if line.strip().startswith("import ")]
        assert imports==target["source_imports"]
        if target["module"]==FINITE1:
            assert imports==target["imports"]==["Std"]
        else:
            assert [m for m in imports if m!="Std"]==target["imports"]
        assert re.findall(r"(?m)^#print axioms (.+)$",source)==target["source_axiom_commands"]
        audit=(ROOT/target["audit_path"]).read_text()
        examples=list(re.finditer(r"(?m)^example(?=\s|\()",audit))
        assert len(examples)==len(target["endpoints"])
        assert re.findall(r"(?m)^#print axioms (.+)$",audit)==target["endpoints"]
        if target["review"]["format"]=="expanded-map-reviewed-commit":
            assert set(review["full_public_types"])==set(target["endpoints"])
            assert set(review["full_expanded_types"])==set(target["endpoints"])
        else:
            assert len(target["endpoints"])==1
        for endpoint_index,endpoint in enumerate(target["endpoints"]):
            declaration="theorem "+endpoint.split(".")[-1]+"\n"
            assert source.count(declaration)==1
            begin=source.index(declaration)+len(declaration)
            public_type_raw=source[begin:source.index(" := by",begin)]
            public_type=public_type_raw.strip()
            example_begin=examples[endpoint_index].end()
            example_end=examples[endpoint_index+1].start() if endpoint_index+1<len(examples) else len(audit)
            example_text=audit[example_begin:example_end]
            body=re.search(r" :=[ \t]*(?:by[ \t]*\n|\n)",example_text)
            assert body is not None
            expanded_type=example_text[:body.start()].strip()
            assert expanded_type==public_type
            assert target["public_source_types"][endpoint]==declaration+public_type_raw
            assert target["expanded_audit_types"][endpoint]==expanded_type
            if target["review"]["format"]=="expanded-normalized-reviewed-commit":
                reviewed_type=review["full_public_type"]
                assert reviewed_type.strip()==public_type
                assert review["full_type"]["bytes"]==len(reviewed_type.encode())
                assert review["full_type"]["sha256"]==sha(reviewed_type.encode())
                assert review["full_type"]["normalized_sha256"]==sha(" ".join(public_type.split()).encode())
            elif target["review"]["format"]=="expanded-reviewed-commit":
                assert review["full_public_type"].strip()==public_type
            elif target["review"]["format"]=="expanded-map-reviewed-commit":
                assert review["full_public_types"][endpoint].strip()==public_type
                assert review["full_expanded_types"][endpoint].strip()==expanded_type
            elif target["review"]["format"]=="expanded-type-digest-reviewed-commit":
                assert review["public_type"]["bytes"]==len(public_type_raw.encode())
                assert review["public_type"]["sha256"]==sha(public_type_raw.encode())
    for name in CONTROL_FILES:
        put(EVIDENCE/"controls"/name,(HERE/name).read_bytes())
    record("preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "base":base,"scope_sha256":digest(SCOPE),"intake_sha256":digest(INTAKE),
        "closure_sha256":digest(CLOSURE),"full_closure_sha256":digest(FULL_CLOSURE),
        "alignment_intake_sha256":digest(ALIGNMENT_INTAKE),
        "additional_intakes_sha256":digest(ADDITIONAL_INTAKES),
        "canonical_verifier_sha256":digest(ROOT/"tools/verify.py"),
        "mode":"standalone","canonical_verifier_invoked":False,"changed_paths":paths,
        "new_modules":EXPECTED_MODULES,"new_endpoints":EXPECTED_ENDPOINTS,
        "old_modules":EXPECTED_OLD_MODULES})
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

def checked_member(bodies,pin):
    assert isinstance(pin,dict)
    name=str(relative(pin["member"]))
    assert name==pin["member"] and name in bodies
    assert type(pin["bytes"]) is int and is_hex(pin["sha256"],64)
    data=bodies[name]
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
    return data

def original_alignment_zip(spec):
    raw=bound_origin(spec["archive"])
    assert len(raw)==7187459 and sha(raw)==ALIGNMENT_ARCHIVE_SHA
    bodies={}
    total=0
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
    assert manifest["head"]==ALIGNMENT_HEAD and manifest["mode"]=="standalone"
    pins=manifest["files"]
    assert set(bodies)==set(pins)|{"artifact-bindings.json"}
    for name,pin in pins.items():
        assert str(relative(name))==name
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    return raw,bodies

def restore_accepted_alignment(scope,closure,old):
    spec=alignment_spec(scope)
    observations=json.loads((HERE/"LOG_BOUND_ALIGNMENT_CONSTRAINTS.json").read_text())
    expected_old=observations["old_alignment_to_restore"]
    raw,bodies=original_alignment_zip(spec)
    source_name="actual-target-files/"+str(module_path(ALIGNMENT,".lean"))
    object_name="actual-target-files/"+str(module_path(ALIGNMENT,".olean"))
    assert spec["source_member"]["member"]==source_name
    assert spec["object"]["member"]==object_name
    assert spec["audit_member"]["member"]=="actual-imported-audits/ImportedAudit1.lean.txt"
    assert spec["accepted_module"]["member"]=="accepted-modules/"+ALIGNMENT+".json"
    assert spec["dependency_context"]["member"]=="dependency-context.json"
    assert spec["run_identity"]["member"]=="actual-run-identity.json"
    assert spec["native_result"]["member"]=="native-attempt-result.json"
    source=checked_member(bodies,spec["source_member"])
    audit=checked_member(bodies,spec["audit_member"])
    obj=checked_member(bodies,spec["object"])
    assert len(source)==15750 and sha(source)==ALIGNMENT_SOURCE_SHA
    assert len(audit)==2795 and sha(audit)==ALIGNMENT_AUDIT_SHA
    assert [line.strip()[7:] for line in source.decode().splitlines() if line.strip().startswith("import ")]==[PREFIX]
    object_pin={"bytes":len(obj),"sha256":sha(obj)}
    assert object_pin==expected_old["object_expected_from_original_log"]
    accepted=json.loads(checked_member(bodies,spec["accepted_module"]))
    dep=json.loads(checked_member(bodies,spec["dependency_context"]))
    identity=json.loads(checked_member(bodies,spec["run_identity"]))
    outcome=json.loads(checked_member(bodies,spec["native_result"]))
    assert identity["source_commit"]==ALIGNMENT_HEAD
    assert identity["github_run_id"]==str(ALIGNMENT_RUN) and identity["github_run_attempt"]=="1"
    assert identity["mode"]=="standalone"
    assert identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False
    assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE" and accepted["module"]==ALIGNMENT
    assert accepted["source_commit"]==ALIGNMENT_HEAD
    assert accepted["original_source_packet_commit"]=="c4042e38f25b945cc4b9e263ea78a35154aa6ef1"
    assert accepted["source_sha256"]==ALIGNMENT_SOURCE_SHA and accepted["source_bytes"]==15750
    assert accepted["object"]==object_pin and accepted["endpoints"]==ALIGNMENT_ENDPOINTS
    assert accepted["explicit_imported_types"]==2
    assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
    assert accepted["old_module_builds"]==accepted["old_module_replays"]==0
    assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
    assert dep["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dep["head"]==ALIGNMENT_HEAD
    assert dep["old_module_count"]==2 and set(dep["dependencies"])=={FOUNDATION,PREFIX}
    assert dep["old_builds"]==dep["old_replays"]==dep["new_tool_builds"]==0
    assert dep["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for module,item in old.items():
        for role in ("source","object"):
            assert dep["dependencies"][module][role]=={"bytes":item[role+"_bytes"],"sha256":item[role+"_sha256"]}
    for role,item in closure["toolchain"].items():
        assert dep["toolchain"][role]["sha256"]==item["sha256"]
    assert accepted["checker"]==dep["toolchain"]["checker"]
    assert accepted["dependency_context_sha256"]==sha(checked_member(bodies,spec["dependency_context"]))
    assert accepted["dependency_context_sha256"]==expected_old["dependency_context_expected_sha256"]
    standard={v["module"]:v["sha256"] for v in dep["standard_imports"]}
    assert standard=={v["module"]:v["sha256"] for v in closure["standard_imports"]}
    receipts=[];logs={}
    for i,kind in enumerate(("compile","replay","audit")):
        name="01-"+kind
        pin=spec["stage_receipts"][i];logpin=spec["stage_logs"][i]
        started_pin=spec["stage_started"][i]
        assert started_pin["member"]=="stages/"+name+".started.json"
        started=json.loads(checked_member(bodies,started_pin))
        assert pin["member"]=="stages/"+name+".json"
        assert logpin["member"]=="logs/"+name+".log"
        raw_stage=checked_member(bodies,pin)
        stage=json.loads(raw_stage)
        log=checked_member(bodies,logpin)
        assert stage["status"]=="PASS" and stage["returncode"]==0
        assert stage["module"]==ALIGNMENT and stage["kind"]==kind
        assert stage["timed_out"] is False and stage["interrupted"] is False
        assert stage["failure"] is None and stage["warning_seen"] is False
        assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1
        assert 0<=stage["elapsed_seconds"]<=BUDGET and 0<=stage["aggregate_wall_seconds"]<=BUDGET
        assert stage["dependency_context_sha256"]==accepted["dependency_context_sha256"]
        assert stage["direct_dependency_bindings"]=={PREFIX:dep["dependencies"][PREFIX]["object"]}
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["source_hashes_before"][ALIGNMENT]==ALIGNMENT_SOURCE_SHA
        assert stage["object_hashes_after"][ALIGNMENT]==object_pin
        if kind=="compile":
            assert stage["object_hashes_before"][ALIGNMENT] is None
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"-o",
                str(module_path(ALIGNMENT,".olean")),str(module_path(ALIGNMENT,".lean"))]
        elif kind=="replay":
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["checker"]["path"],"-v",ALIGNMENT]
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"ImportedAudit1.lean"]
        assert stage["command"]==expected_command
        for key in ("command","cwd","environment","module","kind","source_hashes_before",
                    "object_hashes_before","direct_dependency_bindings"):
            assert started[key]==stage[key]
        assert started["source_sha256"]==ALIGNMENT_SOURCE_SHA
        assert 0<started["timeout_seconds"]<=BUDGET
        assert stage["environment"]["LEAN_PATH"]==stage["cwd"]
        for key in ("LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"):
            assert stage["environment"][key]=="1"
        assert stage["log_sha256"]==sha(log)
        receipts.append({"name":name,"sha256":sha(raw_stage),"status":"PASS"})
        logs[kind]=log.decode("utf-8")
    assert accepted["stage_receipts"]==receipts
    assert receipts==expected_old["original_stage_receipt_hashes_expected_from_original_log"]
    compile_axioms=observed_axioms(logs["compile"])
    audit_axioms=observed_axioms(logs["audit"])
    assert set(compile_axioms)==set(ALIGNMENT_ENDPOINTS)
    assert compile_axioms==audit_axioms==accepted["observed_axioms"]
    assert audit_axioms==expected_old["observed_axioms_from_original_log"]
    assert outcome["status"] in ("FAILED","STANDALONE_ACCEPTED_ALL_TARGETS")
    assert outcome["status"]==spec["original_cohort_status"]
    assert ALIGNMENT in outcome["completed_modules"]
    assert outcome["produced_objects"][ALIGNMENT]==object_pin
    assert outcome["native_stage_count"]==len(outcome["receipts"])>=3
    assert outcome["receipts"][:3]==receipts
    cohort_present="accepted-targets.json" in bodies
    if cohort_present:
        assert isinstance(spec["cohort_receipt"],dict)
        assert spec["cohort_receipt"]["member"]=="accepted-targets.json"
        cohort=json.loads(checked_member(bodies,spec["cohort_receipt"]))
        assert cohort["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
        assert cohort["source_commit"]==ALIGNMENT_HEAD
        assert cohort["original_source_packet_commit"]=="c4042e38f25b945cc4b9e263ea78a35154aa6ef1"
        assert cohort["modules"][ALIGNMENT]==accepted
        assert cohort["endpoint_count"]==cohort["explicit_imported_types"]==3
        assert cohort["old_module_builds"]==cohort["old_module_replays"]==0
        assert cohort["canonical_verifier_invoked"] is False
        assert cohort["canonical_replay_ledger_used"] is False
    else:
        assert spec["cohort_receipt"] is None
    if outcome["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS":
        assert cohort_present
    # Whole-cohort failure is permitted only after the selected module's actual
    # three stages and module acceptance have independently passed every check above.
    review_raw=bound_origin(spec["intake_review"])
    # Preserve the independently bound intake report verbatim. Its future schema
    # is not guessed; the original module and all three native stages are checked above.
    assert isinstance(json.loads(review_raw),dict)
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(ALIGNMENT,suffix)
        put(dest,data);dest.chmod(0o444)
    assert not (CONTEXT/module_path("P196.Actual196NongrowthAdjacency.OuterTenSevenSixteenInverse",".olean")).exists()
    put(EVIDENCE/"original-inputs"/Path(spec["archive"]["local_file"]).name,raw)
    put(EVIDENCE/"original-alignment"/"intake-review.json",review_raw)
    selected=[spec[name] for name in ("manifest","accepted_module","source_member","audit_member",
        "dependency_context","run_identity","native_result")]
    selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]
    if spec["cohort_receipt"] is not None: selected.append(spec["cohort_receipt"])
    for pin in selected:
        put(EVIDENCE/"original-alignment"/relative(pin["member"]),checked_member(bodies,pin))
    record("original-alignment-restoration.json",{
        "status":"RESTORED_ORIGINAL_STANDALONE_ACCEPTED_MODULE",
        "module":ALIGNMENT,"original_run_id":ALIGNMENT_RUN,"original_head":ALIGNMENT_HEAD,
        "original_cohort_status":outcome["status"],
        "archive_sha256":sha(raw),"manifest_sha256":spec["manifest"]["sha256"],
        "accepted_module_sha256":spec["accepted_module"]["sha256"],
        "source":{"bytes":len(source),"sha256":sha(source)},"object":object_pin,
        "original_stage_receipts":receipts,"observed_axioms":audit_axioms,
        "selected_endpoints":ALIGNMENT_ENDPOINTS,"canonical_replay_key":None,"trace":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_original_inverse_not_restored":True,"ledger_written":False})
    return {"module":ALIGNMENT,"source_bytes":len(source),"source_sha256":sha(source),
        "object_bytes":len(obj),"object_sha256":sha(obj)}

def classifier_spec(scope):
    assert scope["classifier_descriptor_sha256"]==CLASSIFIER_DESCRIPTOR_BINDING["sha256"]
    spec=json.loads(bound_origin(CLASSIFIER_DESCRIPTOR_BINDING))
    assert spec["schema"]=="p196-original-standalone-module-intake-bound-v1"
    assert spec["expected"]==CLASSIFIER_EXPECTED
    assert spec["expected_object"]==CLASSIFIER_OBJECT
    assert spec["original_cohort_status"]=="FAILED"
    assert spec["cohort_receipt"] is None
    assert spec["standalone_trace"] is None and spec["canonical_replay_key"] is None
    for role in ("source","audit"):
        member=spec[role+"_member"]
        for field in ("bytes","sha256","git_blob"):
            assert member[field]==CLASSIFIER_EXPECTED[role][field]
    assert {"bytes":spec["object"]["bytes"],"sha256":spec["object"]["sha256"]}==CLASSIFIER_OBJECT
    assert spec["object"]["git_blob"]=="4ef61ef791b2820063a4be2af21c644f68d85eb1"
    assert CLASSIFIER_EXPECTED["imports"]==[SIX_SUPPORT]
    assert CLASSIFIER_EXPECTED["source_imports"]==["Std",SIX_SUPPORT]
    for name in ("archive","manifest","accepted_module","source_member","audit_member",
                 "object","dependency_context","run_identity","native_result","intake_review"):
        assert isinstance(spec[name],dict)
    for kind in ("stage_receipts","stage_logs","stage_started"):
        assert isinstance(spec[kind],list) and len(spec[kind])==3
    archive=spec["archive"]
    assert archive["format"]=="zip" and archive["bytes"]==38850129
    assert archive["sha256"]=="36b623324f37cef4a7f536b7e09a8e0b9e1802b8b2101cf14b610090bfeeea99"
    assert archive["git_blob"]=="d58eff923e8339d30bda21052b97fac2cf1bf1d0"
    review=json.loads(bound_origin(spec["intake_review"]))
    assert review["schema"]=="p196-independent-original-module-intake-v1"
    assert review["status"]=="PASS" and review["checks_failed"]==0 and review["blockers"]==[]
    assert review["unresolved_checker_or_evidence_failures"]==0
    assert review["original_run_id"]==51800149642 and review["original_job_id"]==160141239906
    assert review["original_attempt"]==1
    assert review["original_head"]==CLASSIFIER_EXPECTED["source_commit"]
    assert review["accepted_modules"]==[CLASSIFIER] and review["accepted_endpoint_count"]==1
    assert review["original_cohort_status"]=="FAILED" and review["whole_cohort_acceptance"] is None
    assert review["failed_module"]==UNION_PHYSICAL and review["failed_stage"]=="02-compile"
    assert review["failed_module_object"] is None
    assert review["unstarted_modules"]==EXPECTED_MODULES[1:]
    assert review["artifact"]["id"]==17855270025
    for field in ("bytes","sha256","git_blob"):
        assert review["artifact"][field]==archive[field]
    assert review["artifact"]["original_member_count"]==204
    assert review["artifact"]["original_manifest_pin_count"]==203
    assert review["consumer_contract"]["source_imports"]==CLASSIFIER_EXPECTED["source_imports"]
    assert review["consumer_contract"]["project_imports"]==CLASSIFIER_EXPECTED["imports"]
    assert spec["original_failure_preserved"]["module"]==UNION_PHYSICAL
    assert spec["original_failure_preserved"]["object"] is None
    assert [v["module"] for v in spec["original_unstarted_modules"]]==EXPECTED_MODULES[1:]
    assert all(v["object"] is None for v in spec["original_unstarted_modules"])
    bound_origin(archive)
    return spec

def q9_spec(scope):
    assert scope["q9_descriptor_sha256"]==Q9_DESCRIPTOR_BINDING["sha256"]
    spec=json.loads(bound_origin(Q9_DESCRIPTOR_BINDING))
    assert spec["schema"]=="p196-r95-original-standalone-module-intake-v1"
    assert spec["status"]=="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED"
    assert spec["expected"]==Q9_EXPECTED
    assert Q9_EXPECTED["imports"]==Q9_EXPECTED["source_imports"]==[FOUNDATION]
    assert spec["original_cohort_status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
    assert isinstance(spec["cohort_receipt"],dict)
    assert spec["trace"] is None and spec["canonical_replay_key"] is None
    assert spec["old_builds"]==spec["old_replays"]==0
    assert spec["unused_historical_modules_not_required_for_reuse"] is True
    assert spec["new_native_verification_by_this_intake"] is False
    assert spec["minimal_direct_dependencies"]==[FOUNDATION]
    for role in ("source","audit"):
        for field in ("bytes","sha256","git_blob"):
            assert spec[role+"_member"][field]==Q9_EXPECTED[role][field]
    assert {field:spec["object"][field] for field in ("bytes","sha256","git_blob")}==Q9_OBJECT
    for name in ("archive","manifest","accepted_module","source_member","audit_member",
                 "object","dependency_context","run_identity","native_result","intake_review"):
        assert isinstance(spec[name],dict)
    for kind in ("stage_receipts","stage_logs","stage_started"):
        assert isinstance(spec[kind],list) and len(spec[kind])==3
    archive=spec["archive"]
    assert archive["format"]=="zip" and archive["bytes"]==15856036
    assert archive["sha256"]=="9fd389aaaab59fd42a48fef759f9d124394da32cdc3fda71c6f30e545880cca3"
    assert archive["git_blob"]=="43486fa5ed938bc52ef6c14d1cc4c50a3d359b07"
    metadata=spec["original_artifact_metadata"]
    assert metadata["id"]==17847833768 and metadata["size_in_bytes"]==archive["bytes"]
    assert metadata["digest"]=="sha256:"+archive["sha256"]
    assert metadata["workflow_run"]["id"]==Q9_EXPECTED["run_id"]
    assert metadata["workflow_run"]["head_sha"]==Q9_EXPECTED["source_commit"]
    review=json.loads(bound_origin(spec["intake_review"]))
    assert review["schema"]=="p196-independent-original-standalone-intake-review-v1"
    assert review["status"]=="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED"
    assert review["checks_failed"]==0 and review["blockers"]==[]
    assert review["independent_review"] is True and review["module"]==Q9
    assert review["reviewed_carrier_commit"]==archive["commit"]
    assert review["original_run_id"]==Q9_EXPECTED["run_id"]==51785343977
    assert review["original_run_attempt"]==1 and review["original_job_id"]==160094092615
    assert review["original_native_head"]==Q9_EXPECTED["source_commit"]
    assert review["original_source_packet_commit"]==Q9_EXPECTED["original_source_packet_commit"]
    assert review["original_stage_count"]==3 and review["original_endpoint_count"]==6
    assert [item["endpoint"] for item in review["types"]]==Q9_EXPECTED["endpoints"]
    assert review["full_expanded_audit_matches_public_type_byte_for_byte"] is True
    for role in ("source","audit"):
        assert review[role]["bytes"]==Q9_EXPECTED[role]["bytes"]
        assert review[role]["sha256"]==Q9_EXPECTED[role]["sha256"]
        assert review[role]["git_blob_sha1"]==Q9_EXPECTED[role]["git_blob"]
    boundary=review["evidence_boundary"]
    assert boundary==spec["evidence_boundary"]
    assert boundary["whole_zip_sha256_and_git_streamed"] is True
    assert boundary["whole_object_sha256_git_and_crc_streamed"] is True
    assert boundary["all128_member_metadata_and127_original_manifest_pins_checked"] is True
    assert boundary["original_zip_members_decompressed_again"] is False
    assert boundary["new_native_calls"]==boundary["artifact_downloads"]==0
    bound_origin(archive)
    return spec

def boundary_spec(scope):
    assert scope["raw_boundary_acceptance_ready"] is True, "BLOCKED: original boundary intake pending"
    check(BOUNDARY_INTAKE,scope["boundary_intake_sha256"])
    slot=json.loads(BOUNDARY_INTAKE.read_text())
    assert slot["schema"]=="p196-r140-boundary-original-intake-slot-v1"
    assert slot["status"]=="BOUND_ORIGINAL_STANDALONE_MODULE_INTAKE"
    assert slot["module"]==BOUNDARY and slot["expected_source"]==BOUNDARY_EXPECTED_SOURCE
    assert isinstance(slot["descriptor_binding"],dict)
    spec=json.loads(bound_origin(slot["descriptor_binding"]))
    assert spec["schema"]=="p196-r95-original-standalone-module-intake-v1"
    assert spec["status"]=="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED"
    expected=spec["expected"]
    for field,value in BOUNDARY_EXPECTED_SOURCE.items():
        assert expected[field]==value
    assert expected["run_id"]==51844442989 and expected["run_attempt"]==1
    assert expected["target_index"]==1
    assert is_hex(slot["expected_native_head"],40)
    assert is_hex(slot["expected_original_source_packet_commit"],40)
    assert expected["source_commit"]==slot["expected_native_head"]
    assert expected["original_source_packet_commit"]==slot["expected_original_source_packet_commit"]
    assert spec["original_artifact_metadata"]["job_id"]==160282493031
    assert spec["original_cohort_status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
    assert {"bytes":spec["object"]["bytes"],"sha256":spec["object"]["sha256"]}==BOUNDARY_OBJECT
    assert isinstance(spec["cohort_receipt"],dict)
    assert spec["trace"] is None and spec["canonical_replay_key"] is None
    assert slot["archive"]==spec["archive"] and slot["intake_review"]==spec["intake_review"]
    assert spec["archive"]["storage_schema"]==BOUNDARY_CHUNK_STORAGE_SCHEMA
    assert is_hex(slot["carrier_commit"],40) and slot["carrier_commit"]==spec["archive"]["commit"]
    review=json.loads(bound_origin(spec["intake_review"]))
    assert isinstance(slot["intake_review_schema"],str) and slot["intake_review_schema"]
    assert isinstance(slot["intake_review_status"],str) and slot["intake_review_status"]
    assert review["schema"]==slot["intake_review_schema"] and review["status"]==slot["intake_review_status"]
    assert review["checks_failed"]==0 and review["blockers"]==[]
    assert contains_node(review,BOUNDARY) and contains_node(review,51844442989)
    assert contains_node(review,BOUNDARY_OBJECT["sha256"])
    assert contains_node(review,BOUNDARY_EXPECTED_SOURCE["source"]["sha256"])
    return spec

def additional_specs(scope):
    check(ADDITIONAL_INTAKES,scope["additional_intakes_sha256"])
    data=json.loads(ADDITIONAL_INTAKES.read_text())
    assert data["schema"]=="p196-r95-five-additional-original-standalone-inputs-v1"
    assert [s["expected"]["module"] for s in data["modules"]]==ADDITIONAL_MODULES[:-1]
    modules=data["modules"]+[boundary_spec(scope)]
    assert [s["expected"]["module"] for s in modules]==ADDITIONAL_MODULES
    assert scope["raw_additional_acceptance_ready"] is True
    for spec in modules:
        if spec["expected"]["module"]==Q9:
            assert spec==q9_spec(scope)
            continue
        if spec["expected"]["module"]==CLASSIFIER:
            assert spec==classifier_spec(scope)
            continue
        assert spec["status"]=="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED", "BLOCKED: original module intake pending"
        expected=spec["expected"]
        assert type(expected["run_id"]) is int and expected["run_id"]>0
        assert expected["run_attempt"]==1
        assert is_hex(expected["source_commit"],40)
        assert is_hex(expected["original_source_packet_commit"],40)
        assert type(expected["target_index"]) is int and expected["target_index"]>0
        assert isinstance(expected["endpoints"],list) and expected["endpoints"]
        assert expected["module"] in ADDITIONAL_MODULES
        assert all(e.startswith(expected["module"]+".") for e in expected["endpoints"])
        for role in ("source","audit"):
            pin=expected[role]
            assert isinstance(pin,dict) and type(pin["bytes"]) is int and pin["bytes"]>0
            assert is_hex(pin["sha256"],64) and is_hex(pin["git_blob"],40)
        assert expected["imports"]==[m for m in expected["source_imports"] if m!="Std"]
        metadata=spec["original_artifact_metadata"]
        assert isinstance(metadata,dict) and type(metadata["artifact_id"]) is int
        assert type(metadata["bytes"]) is int and 0<metadata["bytes"]<=64*1024**2
        assert is_hex(metadata["sha256"],64)
        assert metadata["run_id"]==expected["run_id"] and type(metadata["job_id"]) is int
        assert metadata["source_commit"]==expected["source_commit"]
        assert metadata["raw_payload_status"]=="VERIFIED_ORIGINAL_BYTES"
        for name in ("archive","manifest","accepted_module","source_member","audit_member",
                     "object","dependency_context","run_identity","native_result","intake_review"):
            assert isinstance(spec[name],dict), "BLOCKED: original "+expected["module"]+" "+name
        assert spec["archive"]["format"]=="zip"
        assert spec["archive"]["bytes"]==metadata["bytes"]
        assert spec["archive"]["sha256"]==metadata["sha256"]
        for kind in ("stage_receipts","stage_logs","stage_started"):
            assert isinstance(spec[kind],list) and len(spec[kind])==3
        assert spec["canonical_replay_key"] is None and spec["trace"] is None
        assert spec["old_builds"]==spec["old_replays"]==0
        assert spec["unused_historical_modules_not_restored"] is True
        bound_origin(spec["intake_review"])
        if expected["module"]==BOUNDARY:
            boundary_chunk_zip(spec)
        else:
            bound_origin(spec["archive"])
    return modules

ORIGINAL_STANDALONE_CACHE={}

def boundary_chunk_zip(spec):
    expected=spec["expected"];binding=spec["archive"]
    assert expected["module"]==BOUNDARY
    assert expected["run_id"]==51844442989 and expected["run_attempt"]==1
    assert expected["source_commit"]==BOUNDARY_CHUNK_ORIGINAL["head_sha"]
    assert binding["storage_schema"]==BOUNDARY_CHUNK_STORAGE_SCHEMA
    assert binding["format"]=="zip"
    assert type(binding["bytes"]) is int and binding["bytes"]==54681896
    assert binding["sha256"]==BOUNDARY_CHUNK_ORIGINAL["artifact_sha256"]
    assert is_hex(binding["commit"],40) and is_hex(binding["computed_git_blob"],40)
    assert binding["path"] is None and binding["git_blob"] is None
    assert binding["whole_blob_status"]=="ABSENT"
    assert binding["local_file"]=="original-boundary-forward17-finite1-artifact.zip"
    assert binding["local_file_role"]=="RECONSTRUCTED_EVIDENCE_NAME_ONLY"
    acquisitions={"prior":1,"current":1,"total":2}
    assert binding["original_artifact_acquisitions"]==acquisitions
    metadata=spec["original_artifact_metadata"]
    for key,value in (("artifact_id",17871995210),("bytes",54681896),("run_id",51844442989),
                      ("job_id",160282493031),("source_commit",BOUNDARY_CHUNK_ORIGINAL["head_sha"]),
                      ("sha256",BOUNDARY_CHUNK_ORIGINAL["artifact_sha256"])):
        assert metadata[key]==value
    roles=(("chunks_manifest","archive_parts/CHUNKS.json","original_boundary_chunks/CHUNKS.json"),
           ("file_manifest","FILE_MANIFEST.json","original-boundary-file-manifest.json"),
           ("transport_receipt","TRANSPORT_RECEIPT.json","original-boundary-transport-receipt.json"))
    for role,path,local_file in roles:
        item=binding[role]
        assert isinstance(item,dict) and item["commit"]==binding["commit"]
        assert item["path"]==BOUNDARY_CHUNK_CARRIER+"/"+path and item["local_file"]==local_file
        assert type(item["bytes"]) is int and 0<item["bytes"]<=16*1024**2
        assert is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
    cache_key=sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode())
    if cache_key in BOUNDARY_CHUNK_RAW_CACHE:
        return BOUNDARY_CHUNK_RAW_CACHE[cache_key]
    map_binding=binding["chunks_manifest"]
    chunk_map=json.loads(bound_origin(map_binding))
    inventory=json.loads(bound_origin(binding["file_manifest"]))
    receipt=json.loads(bound_origin(binding["transport_receipt"]))
    assert chunk_map["schema"]=="p196-exact-consecutive-zip-chunks-v2"
    assert inventory["schema"]=="p196-carrier-file-inventory-v2"
    assert receipt["schema"]=="p196-original-byte-carrier-receipt-v2"
    for item in (chunk_map,inventory,receipt):
        assert item["storage_schema"]==BOUNDARY_CHUNK_STORAGE_SCHEMA
        assert item["original"]==BOUNDARY_CHUNK_ORIGINAL
        assert item["original_zip_git_blob"] is None and item["original_zip_path"] is None
        assert item["original_zip_git_blob_status"]=="ABSENT"
        assert item["computed_original_zip_git_blob"]==binding["computed_git_blob"]
        assert item["computed_original_zip_git_blob_status"]=="COMPUTED_ONLY"
        assert item["original_artifact_acquisitions"]==acquisitions
        assert item["recovery_provenance"]==BOUNDARY_CHUNK_RECOVERY
    assert type(chunk_map["bytes"]) is int and chunk_map["bytes"]==binding["bytes"]
    assert chunk_map["sha256"]==binding["sha256"]
    assert type(chunk_map["chunk_bytes"]) is int and chunk_map["chunk_bytes"]==2097152
    assert type(chunk_map["chunk_count"]) is int and chunk_map["chunk_count"]==27
    assert isinstance(chunk_map["chunks"],list) and len(chunk_map["chunks"])==27
    map_pin={"path":"archive_parts/CHUNKS.json","bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"]}
    for item in (inventory,receipt):
        assert item["original_archive_bytes"]==binding["bytes"]
        assert item["original_archive_sha256"]==binding["sha256"]
        assert item["original_zip_chunk_count"]==27 and item["original_zip_chunk_map"]==map_pin
        assert item["mathematical_acceptance"] is None
    assert inventory["excludes"]==["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"]
    files=inventory["files"]
    assert isinstance(files,dict) and 0<len(files)<=296 and "original-artifact.zip" not in files
    assert files["archive_parts/CHUNKS.json"]=={"bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"],"role":"transport-chunk-map"}
    assert receipt["status"]=="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"
    assert receipt["ref_update_status"]=="NOT_ATTEMPTED"
    assert receipt["carrier_commit_identity"]=="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"
    assert receipt["proof_native_commands"]==0 and receipt["artifact_download_attempts"]==1
    assert receipt["original_zip_verified"] is True and receipt["all_original_bytes_preserved"] is True
    assert receipt["all_original_member_crc_and_manifest_pins_verified"] is True
    parts=[];offset=0
    sha256=hashlib.sha256()
    git_sha1=hashlib.sha1(b"blob "+str(binding["bytes"]).encode()+b"\0")
    for index,item in enumerate(chunk_map["chunks"]):
        size=2097152 if index<26 else 155944
        path="archive_parts/part-"+str(index).zfill(4)+".bin"
        assert type(item["index"]) is int and item["index"]==index
        assert type(item["offset"]) is int and item["offset"]==offset
        assert type(item["bytes"]) is int and item["bytes"]==size
        assert item["path"]==path and is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
        assert files[path]=={"bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"],
            "role":"unchanged-consecutive-original-zip-bytes"}
        part=bound_origin({"commit":binding["commit"],"path":BOUNDARY_CHUNK_CARRIER+"/"+path,
            "local_file":"original_boundary_chunks/"+PurePosixPath(path).name,
            "bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"]})
        assert len(part)==size
        parts.append(part);sha256.update(part);git_sha1.update(part);offset+=size
    assert offset==binding["bytes"]
    assert sha256.hexdigest()==binding["sha256"]
    assert git_sha1.hexdigest()==binding["computed_git_blob"]
    raw=b"".join(parts)
    assert len(raw)==binding["bytes"]
    BOUNDARY_CHUNK_RAW_CACHE[cache_key]=raw
    return raw

def original_standalone_zip(spec):
    binding=spec["archive"]
    if binding.get("storage_schema")==BOUNDARY_CHUNK_STORAGE_SCHEMA:
        assert spec["expected"]["module"]==BOUNDARY
        cache_key=(BOUNDARY_CHUNK_STORAGE_SCHEMA,
            sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode()),BOUNDARY)
    else:
        cache_key=(binding["commit"],binding["path"],binding["sha256"])
    if cache_key in ORIGINAL_STANDALONE_CACHE:
        return ORIGINAL_STANDALONE_CACHE[cache_key]
    if binding.get("storage_schema")==BOUNDARY_CHUNK_STORAGE_SCHEMA:
        raw=boundary_chunk_zip(spec)
    else:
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
    if module==BOUNDARY and spec["archive"].get("storage_schema")==BOUNDARY_CHUNK_STORAGE_SCHEMA:
        record("original-inputs/"+Path(spec["archive"]["local_file"]).name+".provenance.json",{
            "schema":"p196-fixed-boundary-original-archive-reference-v1",
            "status":"VALIDATED_ORIGINAL_ARCHIVE_REFERENCED_WITHOUT_REDUNDANT_ZIP_COPY",
            "module":module,"original":BOUNDARY_CHUNK_ORIGINAL,
            "archive_descriptor":spec["archive"],
            "original_module_intake_descriptor":spec,
            "recovery_provenance":BOUNDARY_CHUNK_RECOVERY,
            "validated_archive_bytes":len(raw),"validated_archive_sha256":sha(raw),
            "computed_original_zip_git_blob":spec["archive"]["computed_git_blob"],
            "computed_original_zip_git_blob_status":"COMPUTED_ONLY",
            "original_zip_git_blob":None,"original_zip_git_blob_status":"ABSENT",
            "original_archive_body_embedded_in_this_evidence":False,
            "original_archive_custody":"IMMUTABLE_AUTHENTICATED_CONSECUTIVE_CHUNKS",
            "original_member_receipt_and_object_checks_unchanged":True})
    else:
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
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    old=restore_original_imports(closure,intake)
    assert set(old)=={FOUNDATION,PREFIX}
    old[ALIGNMENT]=restore_accepted_alignment(scope,closure,old)
    assert set(old)=={FOUNDATION,PREFIX,ALIGNMENT}
    for spec in additional_specs(scope):
        module=spec["expected"]["module"]
        old[module]=restore_additional_module(spec,closure,old)
    assert list(old)==EXPECTED_OLD_MODULES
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
        assert len(dependencies)==9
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
            "old_module_count":9,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":18,
            "alignment_intake_sha256":digest(ALIGNMENT_INTAKE),
            "additional_intakes_sha256":digest(ADDITIONAL_INTAKES),
            "boundary_intake_sha256":digest(BOUNDARY_INTAKE),
            "full_closure_sha256":digest(FULL_CLOSURE),"lake_trace_synthesized":False,"ledger_written":False})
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
        assert self.bound["old_module_count"]==9 and len(self.bound["dependencies"])==9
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
        print("R95_FOURTH_PRODUCERS4_STAGE "+json.dumps({"name":name,**receipt}),flush=True)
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
            print("R95_FOURTH_PRODUCERS4_MODULE_ACCEPTED "+json.dumps(accepted),flush=True)
        self.require_integrity()
        assert len(self.receipts)==9 and len(self.accepted)==3
        assert set(self.accepted)==set(EXPECTED_MODULES)
        assert [e for t in self.scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
        preflight()
        record("accepted-targets.json",{"status":"STANDALONE_ACCEPTED_ALL_TARGETS",
            "mode":"standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit",
            "source_commit":git("rev-parse","HEAD").decode().strip(),
            "original_source_packet_commit":self.scope["source_commit"],
            "modules":self.accepted,"endpoint_count":6,"explicit_imported_types":6,
            "strict_compilations":3,"official_same_object_replays":3,"native_processes":9,
            "old_source_object_files_unchanged":18,"old_module_builds":0,"old_module_replays":0,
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
    for index in range(1,4):
        path=CONTEXT/("ImportedAudit"+str(index)+".lean")
        if path.is_file(): put(EVIDENCE/"actual-imported-audits"/(path.name+".txt"),path.read_bytes())
    for name in CONTROL_FILES:
        path=HERE/name
        if path.is_file(): put(EVIDENCE/"controls"/name,path.read_bytes())
    if CONTEXT.is_dir():
        record("actual-context-inventory.json",{
            "files":{str(p.relative_to(CONTEXT)):file_binding(p) for p in sorted(CONTEXT.rglob("*")) if p.is_file()},
            "context_artifact_name":"serotine95-fourth-producers4-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-fourth-producers4-preflight.log","r95-fourth-producers4-preparation.log","r95-fourth-producers4-native.log"):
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
    bundle=TEMP/"r95-fourth-producers4-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_FOURTH_PRODUCERS4_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw),"mode":"standalone"}),flush=True)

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
