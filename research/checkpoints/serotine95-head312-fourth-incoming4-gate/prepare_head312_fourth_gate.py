#!/usr/bin/env python3
"""Inactive incoming/classification/composition with Width23 and Width25: fifteen originals, six new modules."""
from pathlib import Path, PurePosixPath
import base64, hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-head312-fourth-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-head312-fourth-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"INTAKE.json"
CLOSURE=HERE/"minimal-dependency-closure.json"
PROJECT=HERE/"PROJECT_CLOSURE.json"
LEGACY=HERE/"LEGACY_IMPORTS.json"
SOURCE_PACKET="research/checkpoints/serotine95-head312-fourth-incoming4-gate"
BRANCH="research/serotine95-six39-row-abstraction-native-20261224"
WORKFLOW=".github/workflows/research-serotine95-head312-fourth.yml"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
EXPECTED_MODULES=[
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile",
 "P196.Actual196NongrowthAdjacency.WidthTwentyOneForwardClassification",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineWidthTwentyOneExclusion",
 "P196.Actual196NongrowthAdjacency.WidthTwentyThreeForwardCounterexample",
 "P196.Actual196NongrowthAdjacency.WidthTwentyFiveSeventeenForwardCounterexample",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness"
]
EXPECTED_ENDPOINTS=[
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_nine_nine_sixth_support",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_nine_nine_sixth_support",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_nine_nine_sixth_is_one",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_nine_nine_sixth_is_one",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_nine_nine_upper_sixth_pressure",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_nine_nine_upper_sixth_pressure",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_nine_nine_seventh_support",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_nine_nine_seventh_support",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_nine_nine_seventh_is_nine",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_nine_nine_seventh_is_nine",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_nine_nine_eighth_is_nine",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_nine_nine_eighth_is_nine",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_nine_nine_ninth_le_eleven",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_nine_nine_ninth_le_eleven",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_sixteen_tail_predecessor_eighth",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_sixteen_tail_predecessor_eighth",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_width_twenty_one_tenth_exclusion",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_width_twenty_one_tenth_exclusion",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.six_step_head749_seventeen_forces_eleventh_nine",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile.actual196_head749_seventeen_forces_eleventh_nine",
 "P196.Actual196NongrowthAdjacency.WidthTwentyOneForwardClassification.width_twenty_one_terminal_middle_cases",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineWidthTwentyOneExclusion.six_step_ninth_prefix_terminal_low_width_ne_twenty_one",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineWidthTwentyOneExclusion.actual196_ninth_prefix_terminal_low_width_ne_twenty_one",
 "P196.Actual196NongrowthAdjacency.WidthTwentyThreeForwardCounterexample.explicit_numeric_start_realizes_columns",
 "P196.Actual196NongrowthAdjacency.WidthTwentyThreeForwardCounterexample.explicit_width_twenty_three_forward_window",
 "P196.Actual196NongrowthAdjacency.WidthTwentyThreeForwardCounterexample.explicit_numeric_first_palindrome_at_ten",
 "P196.Actual196NongrowthAdjacency.WidthTwentyThreeForwardCounterexample.forward_prefix_and_upper_six_do_not_force_tenth_high",
 "P196.Actual196NongrowthAdjacency.WidthTwentyFiveSeventeenForwardCounterexample.explicit_numeric_start_realizes_columns",
 "P196.Actual196NongrowthAdjacency.WidthTwentyFiveSeventeenForwardCounterexample.explicit_width_twenty_five_forward_window",
 "P196.Actual196NongrowthAdjacency.WidthTwentyFiveSeventeenForwardCounterexample.explicit_numeric_first_palindrome_at_ten",
 "P196.Actual196NongrowthAdjacency.WidthTwentyFiveSeventeenForwardCounterexample.incoming_seventeen_prefix_does_not_exclude_forward_terminal_low",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.explicit_ancestor_numeral_realizes_columns",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.explicit_six_predecessor_nine_step_window",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.explicit_numeric_first_palindrome_at_sixteen",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.six_predecessors_do_not_exclude_seventeen_forward_terminal",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.residue_zero_ancestor_numeral_realizes_columns",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.residue_zero_six_predecessor_nine_step_window",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.residue_zero_numeric_first_palindrome_at_sixteen",
 "P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness.residue_zero_six_predecessors_do_not_exclude_seventeen_forward_terminal"
]
EXPECTED_OLD_MODULES=[
 "P196.Foundations.LychrelDigitSums",
 "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
 "P196.Agent1PeriodicEighteenReturn.RunAncestry",
 "P196.Direct196Nongrowth.OuterOneSupportScalar",
 "P196.Direct196Nongrowth.OuterOneSupportWitness",
 "P196.Direct196Nongrowth.OuterOneSupport",
 "P196.Actual196NongrowthAdjacency.OuterThreeBound",
 "P196.Actual196NongrowthAdjacency.OuterThreeTwelvePriorClockMatrix",
 "P196.Actual196NongrowthAdjacency.Head117FourthIncoming",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound",
 "P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary",
 "P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts"
]
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"
PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
ADAPTER_SHA="728ba3a199d6aa506a8d4cb83e15c3902930156197f1cac152dfc05f0e00d1dd"
ADAPTER_BYTES=17907
TARGET_DESCRIPTOR_SHA="966198a925690e6daef87be7bce9b391c8eba0dfbccda0d5086f7ded6545e4c2"
INPUT_PINS={
 "PROJECT_CLOSURE.json": {
  "bytes": 36921,
  "sha256": "347a575b23523cdc1dd3577d51e225cbc992b5f95a03660a4d02d676280849b2"
 },
 "LEGACY_IMPORTS.json": {
  "bytes": 68229,
  "sha256": "1786cc7359b8320e16486e4d11d2afd5456e2fcadbaa16645ad654c4dc8c91c8"
 },
 "FULL_TYPE_INVENTORY.json": {
  "bytes": 47274,
  "sha256": "76ae836743e65cee31a7fedca98f1b467fcd02880587178283a69ec0dc24db0b"
 },
 "ORIGINAL_GIT_BINDINGS.json": {
  "bytes": 26189,
  "sha256": "9b828d1c3fb168bd3c3367d32057c6f5a979f01a32de4945b7d01c8dbe2d3be9"
 },
 "INTAKE.json": {
  "bytes": 3226,
  "sha256": "4ce7b644c15c1712718c1cf087b91752cbc35c5cabfa1a7060e18aeb4765b434"
 },
 "continuation/BASE_PROJECT_CLOSURE.json": {
  "bytes": 9823,
  "sha256": "e11a9769a3fe6044b787b4911494f7cad3b11edca0a50cbb5b7d367e4124aedc"
 },
 "continuation/ORIGINAL_PROGRESS_BINDING.json": {
  "bytes": 31932,
  "sha256": "e53da3aacd9813036bf2c83ee4dc6c7654d354e4f2922c7140cc48e298d0429e"
 },
 "continuation/ORIGINAL_TARGETS.json": {
  "bytes": 5624,
  "sha256": "81aa6ae92b324d7dde4d2b16072d1e428c3b48e8ba16b1be07410830e58e5a06"
 },
 "continuation/ORIGINAL_CONTINUATION.json": {
  "bytes": 38279,
  "sha256": "a62f86f815fa3a9020b61451b25e7db42dfb53433e07800f2fa27986488edfe9"
 },
 "continuation/restore_original_continuation.py": {
  "bytes": 44673,
  "sha256": "bdbf72b6927e821a9c2d6858053d426c83e71f9cd4b30586163bd0a60c7dba37"
 },
 "continuation/HEAD74_COMPOSITE_INTAKE.json": {
  "bytes": 39919,
  "sha256": "3af4533907fb68198d7ba2062261fa1dbd5f3c5b2f777f0e436a073f915c0922"
 },
 "WIDTH21_ORIGINAL_INPUTS.json": {
  "bytes": 2851,
  "sha256": "560c4fcf863fb836ef2bfdd995a83ad7af02ea9bbb12237b8e73f168658a3f3f"
 },
 "CUTS_INTAKE.json": {
  "bytes": 7184,
  "sha256": "f46bd5d707d169112048df617ad2b0d26b01efc07c37d1233f617893118ca43c"
 },
 "ADDITIONAL_GIT_BINDINGS.json": {
  "bytes": 40351,
  "sha256": "d25b919722ea12f4d1f5e506021d8d80c74f8a389f281a7c6f245a03ef656ec6"
 },
 "restore_width21_original_inputs.py": {
  "bytes": 59996,
  "sha256": "91f0acd768fd02287ecec63e63244b21c4e2922490d9c131b62cca37508fee73"
 }
}
CONTROL_PATHS=("tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
 "lean/lakefile.toml","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml")
CONTROL_FILES=[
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
 "prepare_head312_fourth_gate.py",
 "restore_existing_head312_imports.py",
 "research-serotine95-head312-fourth.yml.txt",
 "reviews/Head312.COMBINED_REVIEW.json",
 "reviews/FourthIncoming.source_api_review.json",
 "reviews/Head74.COMBINED_REVIEW.json",
 "reviews/Head749.COMBINED_REVIEW.json",
 "HEAD749_EXTENSION_DELTA.json",
 "HEAD749_FUNCTION_BINDINGS.json",
 "HEAD749_STATIC_COMPATIBILITY.json",
 "HEAD74_EXTENSION_DELTA.json",
 "HEAD74_FUNCTION_BINDINGS.json",
 "HEAD74_STATIC_COMPATIBILITY.json",
 "CONTROL_DELTA.json",
 "FUNCTION_BINDINGS.json",
 "STATIC_COMPATIBILITY.json",
 "READINESS.json",
 "CONTROL_REVIEW_CONTRACT.json",
 "CHECKPOINT.md",
 "continuation/BASE_PROJECT_CLOSURE.json",
 "continuation/ORIGINAL_PROGRESS_BINDING.json",
 "continuation/ORIGINAL_TARGETS.json",
 "continuation/ORIGINAL_CONTINUATION.json",
 "continuation/restore_original_continuation.py",
 "reviews/Head74AuditRepair.COMBINED_REVIEW.json",
 "continuation/CUSTODY_REQUEST.json",
 "continuation/CONTROL_DELTA.json",
 "continuation/FUNCTION_BINDINGS.json",
 "continuation/AUTHOR_CHECKS.json",
 "continuation/PREPARATION_MANIFEST.json",
 "continuation/HEAD74_COMPOSITE_INTAKE.json",
 "continuation/HEAD749_ONLY_CONTROL_DELTA.json",
 "continuation/HEAD749_ONLY_FUNCTION_BINDINGS.json",
 "continuation/HEAD749_ONLY_AUTHOR_CHECKS.json",
 "continuation/HEAD749_ONLY_PREPARATION_MANIFEST.json",
 "restore_width21_original_inputs.py",
 "WIDTH21_ORIGINAL_INPUTS.json",
 "CUTS_INTAKE.json",
 "ADDITIONAL_GIT_BINDINGS.json",
 "reviews/Incoming.NATIVE_REVIEW.json",
 "reviews/Incoming.ORIGINAL_COMBINED_REVIEW.json",
 "reviews/Incoming.REVIEW_ORDER_ADAPTER.json",
 "reviews/Incoming.RowAbstraction.COMBINED_REVIEW.json",
 "ROW_ABSTRACTION_LINEAGE.json",
 "reviews/Classification.COMBINED_REVIEW.json",
 "reviews/Composition.COMBINED_REVIEW.json",
 "reviews/Width23.COMBINED_REVIEW.json",
 "WIDTH21_NATIVE_CONTROL_DELTA.json",
 "WIDTH21_NATIVE_FUNCTION_BINDINGS.json",
 "WIDTH21_NATIVE_AUTHOR_CHECKS.json",
 "WIDTH21_NATIVE_PREPARATION_MANIFEST.json",
 "WIDTH21_NATIVE_SOURCE_API_BINDINGS.json",
 "WIDTH21_NATIVE_READBACK_RECEIPT.json",
 "reviews/Width25.COMBINED_REVIEW.json",
 "reviews/Width25.ORIGINAL_COMBINED_REVIEW.json",
 "reviews/Width25.STATUS_COMPATIBILITY.json",
 "WIDTH21_FIVE_CONTROL_DELTA.json",
 "WIDTH21_FIVE_SUPERSESSION.json",
 "WIDTH21_FIVE_SOURCE_READBACK.json",
 "reviews/SixAncestorWitness.COMBINED_REVIEW.json",
 "WIDTH21_SIX_CONTROL_DELTA.json",
 "WIDTH21_SIX_SUPERSESSION.json",
 "WIDTH21_SIX_SOURCE_READBACK.json",
 "ROW_ABSTRACTION_CONTROL_DELTA.json",
 "ROW_ABSTRACTION_FUNCTION_BINDINGS.json",
 "ROW_ABSTRACTION_AUTHOR_CHECKS.json",
 "ROW_ABSTRACTION_PREPARATION.json",
 "reviews/Incoming.ScalarContext.COMBINED_REVIEW.json",
 "SCALAR_CONTEXT_LINEAGE.json",
 "SCALAR_CONTEXT_SOURCE_DELTA.json",
 "SCALAR_CONTEXT_CONTROL_DELTA.json",
 "SCALAR_CONTEXT_FUNCTION_BINDINGS.json",
 "SCALAR_CONTEXT_AUTHOR_CHECKS.json",
 "SCALAR_CONTEXT_PREPARATION.json",
 "reviews/Incoming.NineError.COMBINED_REVIEW.json",
 "NINE_ERROR_LINEAGE.json",
 "NINE_ERROR_SOURCE_DELTA.json",
 "NINE_ERROR_CONTROL_DELTA.json",
 "NINE_ERROR_FUNCTION_BINDINGS.json",
 "NINE_ERROR_AUTHOR_CHECKS.json",
 "NINE_ERROR_PREPARATION.json"
]
EXECUTABLE_INPUT_FILES=[
 "prepare_head312_fourth_gate.py",
 "restore_existing_head312_imports.py",
 "research-serotine95-head312-fourth.yml.txt",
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
 "reviews/Head312.COMBINED_REVIEW.json",
 "reviews/FourthIncoming.source_api_review.json",
 "reviews/Head74.COMBINED_REVIEW.json",
 "reviews/Head749.COMBINED_REVIEW.json",
 "continuation/BASE_PROJECT_CLOSURE.json",
 "continuation/ORIGINAL_PROGRESS_BINDING.json",
 "continuation/ORIGINAL_TARGETS.json",
 "continuation/ORIGINAL_CONTINUATION.json",
 "continuation/restore_original_continuation.py",
 "reviews/Head74AuditRepair.COMBINED_REVIEW.json",
 "continuation/HEAD74_COMPOSITE_INTAKE.json",
 "restore_width21_original_inputs.py",
 "WIDTH21_ORIGINAL_INPUTS.json",
 "CUTS_INTAKE.json",
 "ADDITIONAL_GIT_BINDINGS.json",
 "reviews/Incoming.NATIVE_REVIEW.json",
 "reviews/Incoming.ORIGINAL_COMBINED_REVIEW.json",
 "reviews/Incoming.REVIEW_ORDER_ADAPTER.json",
 "reviews/Incoming.RowAbstraction.COMBINED_REVIEW.json",
 "ROW_ABSTRACTION_LINEAGE.json",
 "reviews/Classification.COMBINED_REVIEW.json",
 "reviews/Composition.COMBINED_REVIEW.json",
 "reviews/Width23.COMBINED_REVIEW.json",
 "reviews/Width25.COMBINED_REVIEW.json",
 "reviews/Width25.ORIGINAL_COMBINED_REVIEW.json",
 "reviews/Width25.STATUS_COMPATIBILITY.json",
 "reviews/SixAncestorWitness.COMBINED_REVIEW.json",
 "reviews/Incoming.ScalarContext.COMBINED_REVIEW.json",
 "SCALAR_CONTEXT_LINEAGE.json",
 "reviews/Incoming.NineError.COMBINED_REVIEW.json",
 "NINE_ERROR_LINEAGE.json"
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
    assert scope["schema"]=="p196-width21-incoming-classification-counterexample-scope-v1"
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert sha(canonical_json(scope["targets"]))==TARGET_DESCRIPTOR_SHA
    assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==39
    assert scope["old_module_count"]==15 and scope["new_native_stages"]==18
    assert scope["pending119_dependencies"]==[] and scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    assert scope["target_sources_unchanged"] is True and scope["authentic_original_receipt_binding"] is True
    assert scope["mode"]=="standalone-original-composite-context-plus-six-new-modules"
    assert scope["partial_object_count"]==0 and scope["old_composite_module_count"]==1
    assert scope["strict_compilations"]==scope["official_same_object_replays"]==6
    assert scope["imported_audit_processes"]==6
    assert scope["phase_schedule"]==[
        {"module":module,"stages":["compile","replay","audit"]} for module in EXPECTED_MODULES]
    assert scope["additional_original_modules"]==EXPECTED_OLD_MODULES[10:]
    assert scope["accepted_dependency_native_calls"]==0
    assert scope["original_run_id"]==51812133932
    assert scope["original_head"]=="0bdecf294837b0a0b832667d4cd336b687209385"
    assert scope["composite_audit_run_id"]==51821057275
    assert scope["composite_audit_head"]=="04136fe07f83ae13b013f92237f71671a257a3fa"
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert scope["status"]=="FROZEN", "BLOCKED: cohort is not frozen"
        assert scope["additional_original_inputs_ready"] is True, "BLOCKED: original Cuts custody pending"
        assert scope["cuts_custody_ready"] is True
        assert scope["head74_composite_ready"] is True, "BLOCKED: composite Head74 custody is pending"
        assert scope["original_progress_ready"] is True, "BLOCKED: original byte custody is pending"
        assert json.loads((HERE/"continuation/ORIGINAL_CONTINUATION.json").read_text())["ready"] is True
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
    assert review["schema"]=="p196-width21-incoming-classification-counterexample-control-review-v1"
    assert review["status"]=="CONTROL_SOURCE_PASS_NATIVE_PENDING"
    assert review["reviewed_commit"]==scope["source_commit"]
    assert review["new_module_count"]==6 and review["new_endpoint_count"]==39
    assert review["old_module_count"]==15 and review["new_native_stages"]==18
    assert review["target_descriptor_sha256"]==TARGET_DESCRIPTOR_SHA
    assert review["source_api_reviews_preserved"] is True and review["target_sources_copied_verbatim"] is True
    assert review["head74_composite_acceptance_preserved"] is True
    assert review["original_compile_replay_preserved"] is True
    assert review["accepted_head74_native_calls"]==0
    assert review["accepted_dependency_native_calls"]==0
    assert review["additional_original_receipts_preserved"] is True
    assert review["scalar_authentic_schema_preserved"] is True
    assert review["cuts_chunk_only_custody_preserved"] is True
    assert review["blockers"]==[]
    expected={
        "controller":"prepare_head312_fourth_gate.py",
        "adapter":"restore_existing_head312_imports.py",
        "continuation_adapter":"continuation/restore_original_continuation.py",
        "additional_adapter":"restore_width21_original_inputs.py",
        "workflow":"research-serotine95-head312-fourth.yml.txt",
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


def width21_adapter():
    path=HERE/"restore_width21_original_inputs.py"
    pin=INPUT_PINS["restore_width21_original_inputs.py"]
    check(path,pin["sha256"],pin["bytes"])
    module_spec=importlib.util.spec_from_file_location("r140_width21_original_inputs",path)
    adapter=importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(adapter)
    return adapter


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
    allowed_workflows={"research-serotine95-head312-fourth.yml","research-serotine95-metadata.yml"}
    assert all(p.name in allowed_workflows for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    assert (ROOT/WORKFLOW).read_bytes()==(HERE/"research-serotine95-head312-fourth.yml.txt").read_bytes()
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
    assert project["schema"]=="p196-width21-incoming-classification-counterexample-project-closure-v1"
    assert project["old_module_count"]==15 and project["new_module_count"]==6
    assert project["new_endpoint_count"]==39 and project["new_native_stages"]==18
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
    assert legacy["old_modules"]==EXPECTED_OLD_MODULES[2:7]
    bindings=json.loads((HERE/"ORIGINAL_GIT_BINDINGS.json").read_text())
    assert bindings["schema"]=="p196-head312-original-git-bindings-v1"
    assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==59
    for item in bindings["grafts"]:
        path=HERE/relative(item["path"])
        assert path.is_file() and path.stat().st_size==item["bytes"]
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==item["git_blob"]
        if item["sha256"] is not None:
            check(path,item["sha256"],item["bytes"])
    extra_bindings=json.loads((HERE/"ADDITIONAL_GIT_BINDINGS.json").read_text())
    assert extra_bindings["schema"]=="p196-width21-additional-original-git-bindings-v1"
    assert extra_bindings["original_payload_downloads"]==extra_bindings["original_intake_validator_invocations"]==0
    for item in extra_bindings["grafts"]:
        path=HERE/relative(item["path"])
        assert path.is_file() and not path.is_symlink() and path.stat().st_size==item["bytes"]
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==item["git_blob"]
    specs=width21_adapter().validated_specs(scope)
    assert [item["expected"]["module"] for item in specs]==EXPECTED_OLD_MODULES[10:]
    for index,target in enumerate(scope["targets"]):
        for role in ("source","audit"):
            path=ROOT/relative(target[role+"_path"])
            check(path,target[role+"_sha256"],target[role+"_bytes"])
            assert role+"_transport" not in target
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
        "old_modules":EXPECTED_OLD_MODULES,"source_edits":0,"audit_namespace_delta_bytes":0,
        "reviewed_head749_private_proof_removed_bytes":5,"accepted_head74_native_calls":0})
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
    project=json.loads(PROJECT.read_text())
    legacy=json.loads(LEGACY.read_text())
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    old=restore_original_imports(closure,intake)
    assert set(old)=={FOUNDATION,PREFIX}
    check(HERE/"restore_existing_head312_imports.py",ADAPTER_SHA,ADAPTER_BYTES)
    spec=importlib.util.spec_from_file_location("r95_existing_head312_imports",
        HERE/"restore_existing_head312_imports.py")
    adapter=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    base_project=json.loads((HERE/"continuation/BASE_PROJECT_CLOSURE.json").read_text())
    extra=adapter.restore(HERE,CONTEXT,EVIDENCE,base_project,legacy,{
        "sha":sha,"check":check,"put":put,"git":git,"module_path":module_path,
        "observed_axioms":observed_axioms,"allowed":ALLOWED,"root":ROOT})
    assert not (set(old)&set(extra)) and set(extra)==set(EXPECTED_OLD_MODULES[2:7])
    old.update(extra)
    assert set(old)==set(EXPECTED_OLD_MODULES[:7])
    record("original-five-additional-imports.json",{
        "status":"REUSED_FIVE_ORIGINAL_INPUT_OBJECTS","generated_restoration_receipt":True,
        "selected_modules":EXPECTED_OLD_MODULES[2:7],"project_closure_sha256":digest(PROJECT),
        "legacy_imports_sha256":digest(LEGACY),"adapter_sha256":ADAPTER_SHA,
        "provenance":{m:extra[m]["restoration_provenance"] for m in EXPECTED_OLD_MODULES[2:7]},
        "original_receipts_preserved_byte_for_byte":True,"new_compilations":0,"new_replays":0,
        "new_mathematical_credit":0,"original_trace_provenance_retained":True,
        "context_trace_written":False,"ledger_written":False})
    continuation_path=HERE/"continuation/restore_original_continuation.py"
    continuation_spec=importlib.util.spec_from_file_location("r95_head74_original_continuation",continuation_path)
    continuation=importlib.util.module_from_spec(continuation_spec)
    continuation_spec.loader.exec_module(continuation)
    contract=json.loads((HERE/"continuation/ORIGINAL_CONTINUATION.json").read_text())
    original_targets=json.loads((HERE/"continuation/ORIGINAL_TARGETS.json").read_text())
    progress=json.loads((HERE/"continuation/ORIGINAL_PROGRESS_BINDING.json").read_text())
    composite_spec=json.loads((HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json").read_text())
    additions,head74=continuation.restore_composite(HERE,CONTEXT,EVIDENCE,closure,old,contract,original_targets,progress,composite_spec,{
        "sha":sha,"check":check,"put":put,"git":git,"module_path":module_path,
        "observed_axioms":observed_axioms,"record":record,"relative":relative,"is_hex":is_hex,
        "allowed":ALLOWED,"flags":FLAGS,"cap":CAP,"budget":BUDGET,"root":ROOT})
    assert set(additions)==set(EXPECTED_OLD_MODULES[7:10])
    assert set(old)==set(EXPECTED_OLD_MODULES[:10])
    assert head74["module"]==EXPECTED_OLD_MODULES[9]
    assert head74["status"]=="RESTORED_ORIGINAL_COMPOSITE_ACCEPTED_MODULE"
    assert head74["source"]=={"bytes":old[head74["module"]]["source_bytes"],"sha256":old[head74["module"]]["source_sha256"]}
    width21=width21_adapter()
    five=width21.restore(HERE,CONTEXT,EVIDENCE,closure,old,scope)
    assert set(five)==set(EXPECTED_OLD_MODULES[10:])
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
        assert len(dependencies)==15 and set(dependencies)==set(EXPECTED_OLD_MODULES)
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
        assert head74["original_checker_sha256"]==toolchain["checker"]["sha256"]
        record("dependency-context.json",{
            "status":"RESTORED_ORIGINAL_ACCEPTED_CONTEXT","mode":"standalone",
            "head":git("rev-parse","HEAD").decode().strip(),"scope_sha256":digest(SCOPE),
            "closure_sha256":digest(CLOSURE),"intake_sha256":digest(INTAKE),
            "project_closure_sha256":digest(PROJECT),"legacy_imports_sha256":digest(LEGACY),
            "adapter_sha256":ADAPTER_SHA,"original_input_provenance":project["old_modules"],
            "dependencies":dependencies,"toolchain":toolchain,"standard_imports":standard,
            "checker_source_commit":closure["runtime"]["checker_commit"],
            "old_module_count":15,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":30,"partial_object_count":0,
            "original_composite":head74,"old_composite_module_count":1,"partial_source_object_files":0,
            "head74_composite_binding_sha256":digest(HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json"),
            "continuation_adapter_sha256":digest(continuation_path),
            "width21_additional_adapter_sha256":digest(HERE/"restore_width21_original_inputs.py"),
            "width21_original_inputs_sha256":digest(HERE/"WIDTH21_ORIGINAL_INPUTS.json"),
            "cuts_intake_sha256":digest(HERE/"CUTS_INTAKE.json"),
            "original_continuation_sha256":digest(HERE/"continuation/ORIGINAL_CONTINUATION.json"),"lake_trace_synthesized":False,"ledger_written":False})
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
        assert self.bound["old_module_count"]==15 and len(self.bound["dependencies"])==15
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
        assert self.bound["continuation_adapter_sha256"]==digest(HERE/"continuation/restore_original_continuation.py")
        assert self.bound["original_continuation_sha256"]==digest(HERE/"continuation/ORIGINAL_CONTINUATION.json")
        assert self.bound["head74_composite_binding_sha256"]==digest(HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json")
        assert self.bound["width21_additional_adapter_sha256"]==digest(HERE/"restore_width21_original_inputs.py")
        assert self.bound["width21_original_inputs_sha256"]==digest(HERE/"WIDTH21_ORIGINAL_INPUTS.json")
        assert self.bound["cuts_intake_sha256"]==digest(HERE/"CUTS_INTAKE.json")
        self.head74=self.bound["original_composite"]
        assert self.head74["status"]=="RESTORED_ORIGINAL_COMPOSITE_ACCEPTED_MODULE"
        assert self.head74["module"]==EXPECTED_OLD_MODULES[9]
        assert self.head74["object"]==self.bound["dependencies"][EXPECTED_OLD_MODULES[9]]["object"]
        assert self.head74["original_checker_sha256"]==self.bound["toolchain"]["checker"]["sha256"]
        self.produced={}
        self.accepted={}
        self.receipts=[]
        self.started=time.monotonic()
        self.require_integrity()
        assert all(not (CONTEXT/module_path(module,".olean")).exists() for module in EXPECTED_MODULES)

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
        current_head=git("rev-parse","HEAD").decode().strip()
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
                "source_commit":current_head,"original_source_packet_commit":self.scope["source_commit"],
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
        assert [x["name"] for x in self.receipts]==[
            str(index).zfill(2)+"-"+kind for index in range(1,7) for kind in ("compile","replay","audit")]
        assert len(self.accepted)==6 and set(self.accepted)==set(EXPECTED_MODULES)
        assert [e for t in self.scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
        preflight()
        record("accepted-targets.json",{"status":"STANDALONE_ACCEPTED_ALL_TARGETS",
            "mode":"standalone-original-composite-context-plus-six-new-modules",
            "source_commit":current_head,"original_source_packet_commit":self.scope["source_commit"],
            "modules":self.accepted,"endpoint_count":39,"explicit_imported_types":39,
            "strict_compilations":6,"official_same_object_replays":6,"imported_audit_processes":6,
            "native_processes":18,"resumed_original_compile_replay_stages":0,
            "restored_composite_module_count":1,"old_source_object_files_unchanged":30,
            "resumed_source_object_files_unchanged":0,"old_module_builds":0,"old_module_replays":0,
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
    for index in range(1,7):
        path=CONTEXT/("ImportedAudit"+str(index)+".lean")
        if path.is_file(): put(EVIDENCE/"actual-imported-audits"/(path.name+".txt"),path.read_bytes())
    for name in CONTROL_FILES:
        path=HERE/name
        if path.is_file(): put(EVIDENCE/"controls"/name,path.read_bytes())
    if CONTEXT.is_dir():
        record("actual-context-inventory.json",{
            "files":{str(p.relative_to(CONTEXT)):file_binding(p) for p in sorted(CONTEXT.rglob("*")) if p.is_file()},
            "context_artifact_name":"serotine95-head312-fourth-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-head312-fourth-preflight.log","r95-head312-fourth-preparation.log","r95-head312-fourth-native.log"):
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
    bundle=TEMP/"r95-head312-fourth-evidence.tar.gz"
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
