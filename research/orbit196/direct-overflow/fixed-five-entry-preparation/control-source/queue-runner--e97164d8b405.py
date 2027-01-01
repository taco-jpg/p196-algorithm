#!/usr/bin/env python3
"""Disabled fifth fixed-five queue. Copy96 exact providers after custody; retain firstlive/lasthead and G42Three/KStep dependencies."""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import sys
import time
import traceback
import types
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1]
BASE=Path("/workspace/scratch/5c8c105226cc")
CONTEXT=BASE/"local_firstentry_646137_v2/contexts/fixed_five5_v1"
CONSUMPTION=BASE/"local_first_entry_consumption"
DONOR_PIN={"bytes":90934,"sha256":"c1a5a6859ad268e5bbb27062ecb07bdc3f863343073143a11b3d7d95dce2da9a","git_blob":"c25245ce841a1d2d95e6bf856330748a6852dd10"}
ORIGINAL_RUNNER_PIN={"bytes":105930,"sha256":"cf24dd0889a37525c73a1be5b8bb2daa48a96549eeadbc571b4cccd49c27a190","git_blob":"a0c243df19181b5181d8979930b752c1b494b375"}
D=None
POLICY=None
CACHED_CONFIG=None
CACHED_CONFIG_PIN=None
CACHED_SELECTION=None
DURABLE_BINDINGS=[]
CURRENT_READY_PATH=None
CURRENT_READY_PIN=None
QUEUE_STARTED_PIN=None
class QueueError(RuntimeError):
    pass
def need(value,message):
    if not value:
        raise QueueError(message)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def import_exact(name,path,expected):
    path=Path(path)
    need(path.is_file() and not path.is_symlink(),"Missing regular code input")
    raw=path.read_bytes()
    need(pin(raw)==expected,"Code identity differs: "+name)
    S=importlib.util.spec_from_file_location(name,path)
    M=importlib.util.module_from_spec(S)
    S.loader.exec_module(M)
    return M
def repair_files(C):
    """Every control/input pin and every completed queue receipt remains immutable."""
    D.exact(ROOT/"CONFIG.local.json",CACHED_CONFIG_PIN)
    D.exact(__file__,C["adapter_pin"])
    seen=set()
    for item in C["immutable_inputs"]:
        need(item["path"] not in seen,"Duplicate immutable input path")
        seen.add(item["path"])
        D.exact(D.safe(ROOT,item["path"]),item["pin"])
    need(C["fresh_authority"]["path"] in seen and C["selection"]["path"] in seen and
         C["provider_plan"]["path"] in seen,"Critical control omitted from immutable scope")
    for item in DURABLE_BINDINGS:
        D.exact(item["path"],item["pin"])
    if CURRENT_READY_PIN is not None:
        D.exact(CURRENT_READY_PATH,{**CURRENT_READY_PIN,"permissions":0o444})
    if QUEUE_STARTED_PIN is not None:
        D.exact(ROOT/"QUEUE_STARTED.json",{**QUEUE_STARTED_PIN,"permissions":0o444})
def selected(source):
    rows=[r for r in CACHED_SELECTION["targets"] if r["source"]["git_blob"]==source]
    need(len(rows)==1,"Source outside the fixed queue")
    return {"module":rows[0]["module"],"source":source,"context":str(CONTEXT)}
def bind_support(C):
    global POLICY
    controls=C["controls"]
    for name in ("policy","authority","finalizer"):
        D.exact(D.safe(ROOT,controls[name]["path"]),controls[name]["pin"])
    POLICY=import_exact("fixed_five_policy",D.safe(ROOT,controls["policy"]["path"]),controls["policy"]["pin"])
    Q=import_exact("fixed_five_authority",D.safe(ROOT,controls["authority"]["path"]),controls["authority"]["pin"])
    need(Q.authority.__code__.co_freevars==(),"Unexpected authority closure")
    D.ROOT=ROOT
    D.__file__=str(Path(__file__).resolve())
    D.selection=selected
    D.repair_files=repair_files
    D.QUEUED_SOURCES=[r[0] for r in POLICY.FIXED]
    D.QUEUE_TARGET_IDENTITIES=[{"source":r[0],"module":r[1]} for r in POLICY.FIXED]
    D.BASE_ROOT_RESERVED=C["base_root_reserved_sources"]
    D.ENTRY_READY_PIN=None
    D.ENTRY_READY_PATH=None
    D.authority=types.FunctionType(Q.authority.__code__,D.__dict__,"authority")
    D.LOCAL_VERIFIED_SPECS=C["local_verified_providers"]
    rules=json.loads("{\"P196.Direct196Overflow.BSavedSevenPathEighthObstructions\":{\"dependency_modules\":[\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.PrefixInverse\"],\"ready_key\":\"three_provider_ready\",\"report_context_key\":\"three_provider_context\",\"ready_schema\":\"p196.root972.three-provider-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_THREE_PROVIDER_PREPARATION_UNENTERED\",\"provider_count\":3,\"context_files\":9,\"query_counts\":[4,8,4],\"literal_declarations\":4},\"P196.Direct196Overflow.BHighCarryShortBlock\":{\"dependency_modules\":[\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.PrefixInverse\",\"P196.Direct196Overflow.BSavedSevenPathEighthObstructions\"],\"ready_key\":\"copied_provider_ready\",\"report_context_key\":\"copied_provider_context\",\"ready_schema\":\"p196.root972.copied-provider-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED\",\"provider_count\":4,\"context_files\":11,\"query_counts\":[1,2,1],\"literal_declarations\":1},\"P196.Direct196Overflow.EighthBoundaryLift\":{\"dependency_modules\":[\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.PrefixInverse\"],\"ready_key\":\"three_provider_ready\",\"report_context_key\":\"three_provider_context\",\"ready_schema\":\"p196.root972.three-provider-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_THREE_PROVIDER_PREPARATION_UNENTERED\",\"provider_count\":3,\"context_files\":9,\"query_counts\":[7,14,7],\"literal_declarations\":7},\"P196.Direct196Overflow.ActualPrefixFromTwo\":{\"dependency_modules\":[\"P196.Agent104P620Witness.PrefixCertificate\",\"P196.Agent104P620Witness.PrefixInverse\",\"P196.Agent104P620Witness.LongRowsBase\",\"P196.Agent104P620Witness.FastInverse\",\"P196.Agent104P620Witness.FastRowsBase\",\"P196.Agent117P2641.Agent124FastPred\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Agent104P620Witness.PalindromeBridge\",\"P196.Agent104P620Witness.ShortBoundary\",\"P196.Agent104P620Witness.Agent124PrefixK\",\"P196.Agent117P2641.Agent124PrefixR\",\"P196.Agent117P2641.Agent124CodeCert\",\"P196.Agent124ForwardInvariant.A124W3Data000\",\"P196.Agent124ForwardInvariant.A124W3Data001\",\"P196.Agent124ForwardInvariant.A124W3Tree\",\"P196.Agent117P2641.Agent124LeadOne\",\"P196.Agent117P2641.Agent124PrefixL\",\"P196.Agent124ForwardInvariant.Agent124Forward\",\"P196.Agent124ForwardInvariant.A124W3Fwd000\",\"P196.Agent124ForwardInvariant.A124W3Fwd001\",\"P196.Agent124ForwardInvariant.A124W3Fwd002\",\"P196.Agent124ForwardInvariant.A124W3Fwd003\",\"P196.Agent124ForwardInvariant.A124W3Branch\",\"P196.Agent124ForwardInvariant.A124W3Final\",\"P196.Direct196Overflow.ForwardPrefix\"],\"ready_key\":\"clock_two_ready\",\"report_context_key\":\"clock_two_context\",\"ready_schema\":\"p196.root972.clock-two-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_CLOCK_TWO_PREPARATION_UNENTERED\",\"provider_count\":26,\"context_files\":55,\"query_counts\":[2,4,2],\"literal_declarations\":2},\"P196.Direct196Overflow.EighthBoundaryTrace\":{\"dependency_modules\":[\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.PrefixInverse\",\"P196.Direct196Overflow.EighthBoundaryLift\"],\"ready_key\":\"copied_provider_ready\",\"report_context_key\":\"copied_provider_context\",\"ready_schema\":\"p196.root972.copied-provider-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED\",\"provider_count\":4,\"context_files\":11,\"query_counts\":[6,12,6],\"literal_declarations\":6},\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock\":{\"dependency_modules\":[\"P196.Direct196Overflow.ZeroGapASecondActual\",\"P196.Direct196Overflow.ZeroGap196Strong\",\"P196.Direct196Overflow.ZeroGapAImageWidth\",\"P196.Direct196Overflow.ZeroGapAWhole\",\"P196.Direct196Overflow.ZeroGapAActual\",\"P196.Direct196Overflow.ZeroGapA\",\"P196.Agent117P2641.Agent124FastPred\",\"P196.Agent104P620Witness.FastRowsBase\",\"P196.Agent104P620Witness.LongRowsBase\",\"P196.Agent104P620Witness.PrefixCertificate\",\"P196.Agent104P620Witness.PrefixInverse\",\"P196.Agent104P620Witness.FastInverse\",\"P196.Direct196Overflow.ZeroGapBActual\",\"P196.Direct196Overflow.ZeroGapB\",\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Foundations.LychrelDigitSums\",\"P196.Direct196Overflow.ZeroGapBWhole\",\"P196.Agent104P620Witness.Agent124PrefixK\",\"P196.Agent104P620Witness.PalindromeBridge\",\"P196.Agent104P620Witness.ShortBoundary\",\"P196.Direct196Overflow.ZeroGapBImageWidth\",\"P196.Direct196Overflow.ZeroGap196\",\"P196.Direct196Overflow.ZeroGapCoverage\",\"P196.Direct196Overflow.SeventhBoundary\",\"P196.Direct196Overflow.SixthBoundary\",\"P196.Direct196Overflow.Boundary\",\"P196.Direct196Overflow.ForwardPrefix\",\"P196.Agent124ForwardInvariant.A124W3Final\",\"P196.Agent124ForwardInvariant.A124W3Fwd000\",\"P196.Agent124ForwardInvariant.A124W3Tree\",\"P196.Agent124ForwardInvariant.A124W3Data000\",\"P196.Agent117P2641.Agent124CodeCert\",\"P196.Agent117P2641.Agent124PrefixR\",\"P196.Agent124ForwardInvariant.A124W3Data001\",\"P196.Agent124ForwardInvariant.Agent124Forward\",\"P196.Agent117P2641.Agent124PrefixL\",\"P196.Agent117P2641.Agent124LeadOne\",\"P196.Agent124ForwardInvariant.A124W3Fwd001\",\"P196.Agent124ForwardInvariant.A124W3Fwd002\",\"P196.Agent124ForwardInvariant.A124W3Fwd003\",\"P196.Agent124ForwardInvariant.A124W3Branch\",\"P196.Direct196Overflow.Prefix11011\",\"P196.Direct196Overflow.Prefix1011Fifth\",\"P196.Direct196Overflow.Prefix10101Sixth\",\"P196.Direct196Overflow.Prefix10101SixthRows0\",\"P196.Direct196Overflow.Prefix10101SixthData\",\"P196.Direct196Overflow.Prefix10101SixthRows1\",\"P196.Direct196Overflow.Prefix10101SixthRows2\",\"P196.Direct196Overflow.Prefix10101SixthRows3\",\"P196.Direct196Overflow.Prefix10101SixthShort\",\"P196.Direct196Overflow.Prefix1100Sixth\",\"P196.Direct196Overflow.DigitBoundary\",\"P196.Direct196Overflow.Prefix101001Seventh\",\"P196.Direct196Overflow.Prefix101001SeventhRows0\",\"P196.Direct196Overflow.Prefix101001SeventhData\",\"P196.Direct196Overflow.Prefix101001SeventhRows1\",\"P196.Direct196Overflow.Prefix101001SeventhRows2\",\"P196.Direct196Overflow.Prefix101001SeventhRows3\",\"P196.Direct196Overflow.Prefix101001SeventhRows4\",\"P196.Direct196Overflow.Prefix101001SeventhRows5\",\"P196.Direct196Overflow.Prefix101001SeventhRows6\",\"P196.Direct196Overflow.Prefix101001SeventhRows7\",\"P196.Direct196Overflow.Prefix101001SeventhRows8\",\"P196.Direct196Overflow.Prefix101001SeventhRows9\",\"P196.Direct196Overflow.Prefix101001SeventhRows10\",\"P196.Direct196Overflow.Prefix101001SeventhRows11\",\"P196.Direct196Overflow.Prefix101001SeventhRows12\",\"P196.Direct196Overflow.Prefix101001SeventhRows13\",\"P196.Direct196Overflow.Prefix101001SeventhRows14\",\"P196.Direct196Overflow.Prefix101001SeventhRows15\",\"P196.Direct196Overflow.Prefix101001SeventhShort\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices0\",\"P196.Direct196Overflow.Prefix101001SeventhShortBase\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices1\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices2\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices3\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices4\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices5\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices6\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices7\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices8\",\"P196.Direct196Overflow.Prefix101001SeventhShortSlices9\",\"P196.Direct196Overflow.ZeroGapASecond\",\"P196.Direct196Overflow.BSavedSevenPathEighthObstructions\",\"P196.Direct196Overflow.BHighCarryShortBlock\"],\"ready_key\":\"copied_provider_ready\",\"report_context_key\":\"copied_provider_context\",\"ready_schema\":\"p196.root972.copied-provider-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED\",\"provider_count\":85,\"context_files\":173,\"query_counts\":[2,4,2],\"literal_declarations\":2}}")
    D.LOCAL_PROVIDER_RULES=rules
    need(set(D.LOCAL_VERIFIED_SPECS)==set(rules),
         "Wrong six original singleton provider descriptors")
    return import_exact("original_four_gate_support",C["original_runner"]["path"],ORIGINAL_RUNNER_PIN)
def configuration(expected_sha):
    global D,CACHED_CONFIG,CACHED_CONFIG_PIN,CACHED_SELECTION
    need(ROOT==BASE/"fixed_five_native_queue5_v1","Wrong fixed queue root")
    D=import_exact("original_singleton_donor",ROOT/"original/SINGLETON_ADAPTER.py",DONOR_PIN)
    raw=(ROOT/"CONFIG.local.json").read_bytes()
    CP=pin(raw)
    need(CP["sha256"]==expected_sha,"Config digest differs")
    C=D.unique(raw)
    need(C["schema"]=="p196.root972.fixed-five-native-config.v1" and
         C["status"]=="ROOT_FROZEN_FIXED_FIVE_QUEUE" and C["execution_authorized"] is True,
         "Fixed queue is disabled")
    need(C["control_root"]==str(ROOT) and C["context"]==str(CONTEXT) and
         C["consumption_root"]==str(CONSUMPTION),"Wrong fixed queue paths")
    need(C["adapter_pin"]==pin(Path(__file__).read_bytes()) and
         C["original_runner"]["pin"]==ORIGINAL_RUNNER_PIN and
         C["donor_adapter"]["pin"]==DONOR_PIN,"Unselected operational source")
    need(C["automatic_source_retry"] is False and C["automatic_queue_retry"] is False,
         "Retry is not authorized")
    CACHED_CONFIG,CACHED_CONFIG_PIN=C,CP
    repair_files(C)
    O=bind_support(C)
    S=D.read(D.safe(ROOT,C["selection"]["path"]))
    POLICY.require_selected(S)
    CACHED_SELECTION=S
    need(C["limits"]==O.LIMITS==D.LIMITS and
         O.RUNNER_BUDGET_NS==750*10**9 and O.FINAL_RESERVE_NS==30*10**9,
         "Original stage or per-source limits differ")
    need(C["queue_limits"]==S["limits"],"Queue limits differ")
    need(C["basis_ready"]=={"path":str(D.BASIS_ROOT/"contexts/646137/READY.json"),
                              "pin":D.BASIS_READY},"Wrong original READY descriptor")
    history=C["historical_guard"]
    D.exact(D.safe(ROOT,history["path"]),history["pin"])
    historical_guard=D.read(D.safe(ROOT,history["path"]))
    need(history["pin"]["git_blob"]=="cf100d23bcd73e3c74c516e427518c22e2376da6" and
         C["base_root_reserved_sources"][:len(historical_guard["root_reserved_sources"])]==
             historical_guard["root_reserved_sources"],"Original owner reservation prefix differs")
    immediate=C["preceding_fixed_queue4"]["guard"]
    D.exact(D.safe(ROOT,immediate["path"]),immediate["pin"])
    immediate_guard=D.read(D.safe(ROOT,immediate["path"]))
    need(immediate["pin"]["git_blob"]=="0b8fa816c4f53b1b6f70f9a974295a876c1e9587" and
         C["base_root_reserved_sources"]==immediate_guard["root_reserved_sources"],
         "Original queue4 owner reservation prefix differs")
    F=import_exact("fixed_five_count_finalizer",D.safe(ROOT,C["controls"]["finalizer"]["path"]),
                   C["controls"]["finalizer"]["pin"])
    need(F.finalize_three.__code__.co_freevars==(),"Unexpected finalizer closure")
    O.LOCAL_FINALIZE_125=types.FunctionType(F.finalize_three.__code__,O.__dict__,"finalize_three")
    return C,CP,S,O
def source_peer_binding(peer,row,files):
    """Read one of seven exact, pinned existing independent-review schemas."""
    need(peer["schema"]==row["source_peer_schema"] and
         peer["status"]==row["source_peer_status"],"Original distinct peer schema/status differs")
    if row["source_peer_format"]=="SELECTED_PIN_REPORT":
        need(peer["failed"]==0,"Original distinct source peer has findings")
        selected_pins=peer["selected"]
    elif row["source_peer_format"]=="TOP_LEVEL_PINS_REVIEW_PACKET":
        need(peer["review"]["failures"]==0,"Original distinct source peer has findings")
        selected_pins={kind:peer[kind] for kind in ("source","full","imported","plan")}
    elif row["source_peer_format"]=="TOP_LEVEL_PINS_FAILED_PACKET":
        need(peer["failed"]==0,"Original distinct source peer has findings")
        selected_pins={kind:peer[kind] for kind in ("source","full","imported","plan")}
    elif row["source_peer_format"]=="SELECTED_FAILURES_PACKET":
        need(peer["failures"]==0,"Original distinct source peer has findings")
        selected_pins=peer["selected"]
    elif row["source_peer_format"]=="TOP_LEVEL_PINS_FAILURES_PACKET":
        need(peer["failures"]==0,"Original distinct source peer has findings")
        selected_pins={kind:peer[kind] for kind in ("source","full","imported","plan")}
    elif row["source_peer_format"]=="SELECTED_GIT_IDS_FAILED_PACKET":
        need(peer["failed"]==0,"Original distinct source peer has findings")
        for kind,field in (("source","source"),("full","audit"),("imported","imported_axiom"),("plan","plan")):
            need(peer["selected_"+kind]==files[field]["pin"]["git_blob"],
                 "Original peer exact Git identity differs")
        return
    elif row["source_peer_format"]=="NESTED_SELECTED_GIT_IDS_FAILED_PACKET":
        need(peer["failed"]==0,"Original distinct source peer has findings")
        for kind,field in (("source","source"),("full","audit"),("imported","imported_axiom"),("plan","plan")):
            need(peer["selected"][kind]==files[field]["pin"]["git_blob"],
                 "Original nested peer exact Git identity differs")
        return
    else:
        raise QueueError("Unsupported original distinct peer format")
    for kind,field in (("source","source"),("full","audit"),("imported","imported_axiom"),("plan","plan")):
        need(selected_pins[kind]==files[field]["pin"],"Original peer tuple differs")
def validate_targets(C,S):
    records=[]
    for index,row in enumerate(S["targets"]):
        files=row["files"]
        need(set(files)=={"source","imported_axiom","audit","plan","peer","spec"},
             "Incomplete fixed target input set")
        raw={}
        for kind,item in files.items():
            path=D.safe(ROOT,item["path"]);D.exact(path,item["pin"]);raw[kind]=path.read_bytes()
        spec=D.unique(raw["spec"]);old_plan=D.unique(raw["plan"]);peer=D.unique(raw["peer"])
        source_peer_binding(peer,row,files)
        matches=[t for t in old_plan["targets"] if t["module"]==row["module"]]
        need(len(matches)==1,"Original exact mathematical target missing")
        original=matches[0]
        need(original["source"]==row["source"] and original["audit"]==row["full"] and
             original["imported_audit"]==row["imported"],"Original source plan tuple differs")
        need(spec==row["spec"] and spec["module"]==row["module"] and
             spec["source_git_sha1"]==row["source"]["git_blob"] and
             spec["source_plan_git_sha1"]==row["source_plan"]["git_blob"] and
             spec["source_review_packet"]==row["source_peer"]["git_blob"] and
             spec["required_leaf_stage_order"]==D.STAGES and spec["required_leaf_stage_count"]==4 and
             spec["enabled"] is False,"Exact per-source spec differs")
        namespace=original["query_names"][0].rsplit(".",1)[0]
        for kind in ("source","imported_axiom","audit"):
            text=raw[kind].decode("utf-8");got=pin(raw[kind])
            need(got==files[kind]["pin"] and got["git_blob"]==spec[kind+"_git_sha1"] and
                 [got["bytes"],got["sha256"]]==spec[kind+"_pin"],"Target source/audit bytes differ")
            commands=[line for line in text.splitlines() if line.lstrip().startswith("#")]
            need(commands==spec[kind+"_commands"],"Literal source commands differ")
            expected=[]
            for line in commands:
                match=re.fullmatch(r"#(check|print axioms) ([A-Za-z0-9_.]+)",line)
                need(match is not None,"Unsupported native query")
                name=match.group(2);name=name if "." in name else namespace+"."+name
                need(name in original["query_names"],"Query outside the reviewed public surface")
                expected.append(["check" if match.group(1)=="check" else "axioms",name])
            need(expected==spec[kind+"_queries"] and
                 re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",text)==spec[kind+"_imports"],
                 "Ordered query or import contract differs")
        events=[len(spec["source_queries"]),0,len(spec["imported_axiom_queries"]),len(spec["audit_queries"])]
        need(events==row["events"] and
             len(re.findall(r"(?m)^example\b",raw["audit"].decode()))==spec["literal_declarations"],
             "Full literal declarations or native event counts differ")
        records.append((row,spec,raw))
    need(len(records)==5,"Wrong target count")
    return records
QUEUE2_ORIGINAL_PROVIDER_PLAN_PIN = {
    "bytes": 175727,
    "sha256": "3df296223a5f67a20eff94f709598b2ef443baf1fb7d4a408eb1fd928bc1ad8f",
    "git_blob": "d6f10aad11dac9fafe55aaf3b8c22159220f1066"
}
QUEUE2_EXACT_REPRESENTATION_ROWS = {
    "P196.Direct196Overflow.EighthBoundaryLift": {
        "source": "24c2d96d2f94ab7010a120ce8f84b99c00ba695d",
        "old_authority": {
            "schema": "p196.exact-local-native-four-gate-authority.v1",
            "status": "LOCAL_FOUR_GATE_VERIFIED",
            "run": {
                "run_id": 52990395298,
                "job_id": 164071227975,
                "head": "141d9f65b6d203d265f2627d65ea6b8590e5f5b1"
            },
            "original_artifact": {
                "run": 52990395298,
                "job": 164071227975,
                "head": "141d9f65b6d203d265f2627d65ea6b8590e5f5b1",
                "run_attempt": 1,
                "conclusion": "success",
                "artifact": 18340990116,
                "archive_bytes": 3189859,
                "archive_sha256": "9d4eec30ab3cbefc6ce33a721b199ec796b7107252ca6cda0bb84bbe70549112",
                "expected_file_count": None
            },
            "report": {
                "bytes": 116471,
                "sha256": "8eb072661baa142043749760193b53fbfd3b3e38a64b91a51b216898413989b2",
                "git_blob": "f9ea6004afb1cea9f76124acfa01b3c29daf489e"
            },
            "completion": {
                "bytes": 646,
                "sha256": "38fa038f3bf2c3598f15fd30183cd8c32e35e757a7564b31391b6f4c95382a21",
                "git_blob": "c0807c7e844f385a7bc72b70d31f0230dd4893d3"
            },
            "source_consumption": {
                "bytes": 1900,
                "sha256": "56658eef60c74d802922eaad25a27980411f70f0da73af01b99467563982972f",
                "git_blob": "8e6df6c9bf5e656ed4f4447bfc8ffffc67ba9110"
            },
            "original_ready": {
                "bytes": 584258,
                "sha256": "9beee48320a07352e4b0c1c461e51628bc81c1b8335bcf553247e9aba8dbc7e5",
                "git_blob": "debbe7687b8323a169d374dd0dfc165412c9b209"
            },
            "source_plan": {
                "bytes": 7601,
                "sha256": "bdcdbb97e1bc35a2598a482ca0bd2d824499ed32d500eebd86fc31da8b6dc945",
                "git_blob": "ff2459a83d9e6244230b1c88ac440bfec2efbb4b"
            },
            "source": {
                "bytes": 7810,
                "sha256": "7b761f8b3677c992482f1fea2e5c8e26b17be4b18b6931b4abfbf13e992c6c91",
                "git_blob": "24c2d96d2f94ab7010a120ce8f84b99c00ba695d"
            },
            "object": {
                "bytes": 674856,
                "sha256": "1b275f505890f68cab5ee30e3aa34bf7447422f0b8b604c3b154ceb9e0c74273",
                "git_blob": "32745bd79a1ea3aa5ec4c6791ac684232823aa68"
            },
            "full": {
                "bytes": 2334,
                "sha256": "12eff47f37b92556df26895a924f84cd970a63dd338705a465fddaf3adcddd4d",
                "git_blob": "95e16fb80a37ddb7f7339b3d9e4a426c59ea74a8"
            },
            "imported": {
                "bytes": 924,
                "sha256": "8d104fd1b1c25d789bf4dadc769f5a106e1745f3c57a65427b2ea141bb97f5d4",
                "git_blob": "6416b4c28a9b46a1ed752604eef05af4eec58bc3"
            },
            "stage_logs": {
                "compile": {
                    "bytes": 621,
                    "sha256": "1353c4caab0b24002197edf025f10c772bf0e0501312f7f1536b3cfdcaab4fc0",
                    "git_blob": "d4e68110d23a88f978fd07ef0de5b68c4bb57657"
                },
                "default_replay": {
                    "bytes": 0,
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
                },
                "imported_axiom_audit": {
                    "bytes": 1974,
                    "sha256": "9cdc9754b930c8707fa09722f77234a8a169b95c3fe49a9f1d7a41995d35832a",
                    "git_blob": "22885a83b604552b1f12e008c00a860cbf455604"
                },
                "full_literal_audit": {
                    "bytes": 621,
                    "sha256": "1353c4caab0b24002197edf025f10c772bf0e0501312f7f1536b3cfdcaab4fc0",
                    "git_blob": "d4e68110d23a88f978fd07ef0de5b68c4bb57657"
                }
            },
            "publication_manifest": {
                "bytes": 174413,
                "sha256": "2b6da445efb9f5388247dd458bb1f2b6d4cc819f920b68cbd145407cb34c90f5",
                "git_blob": "1f3e0ce4a004093b1b69e84a8380db5729d8b748"
            },
            "publication_run": {
                "run_id": 52993324208,
                "job_id": 164081144928
            },
            "canonical_registry_admission": False,
            "provider_recompilation": False,
            "custody_qualification": "Exact original four-gate result and copy-only published bytes; no replay."
        },
        "selected_authority": {
            "schema": "p196.exact-local-native-four-gate-authority.v1",
            "status": "LOCAL_FOUR_GATE_VERIFIED",
            "run": {
                "run_id": 52990395298,
                "job_id": 164071227975,
                "head": "141d9f65b6d203d265f2627d65ea6b8590e5f5b1"
            },
            "original_artifact": {
                "run": 52990395298,
                "job": 164071227975,
                "head": "141d9f65b6d203d265f2627d65ea6b8590e5f5b1",
                "run_attempt": 1,
                "conclusion": "success",
                "artifact": 18340990116,
                "archive_bytes": 3189859,
                "archive_sha256": "9d4eec30ab3cbefc6ce33a721b199ec796b7107252ca6cda0bb84bbe70549112",
                "expected_file_count": None
            },
            "report": {
                "bytes": 116471,
                "sha256": "8eb072661baa142043749760193b53fbfd3b3e38a64b91a51b216898413989b2",
                "git_blob": "f9ea6004afb1cea9f76124acfa01b3c29daf489e"
            },
            "source_consumption": {
                "bytes": 1900,
                "sha256": "56658eef60c74d802922eaad25a27980411f70f0da73af01b99467563982972f",
                "git_blob": "8e6df6c9bf5e656ed4f4447bfc8ffffc67ba9110"
            },
            "completion": {
                "bytes": 646,
                "sha256": "38fa038f3bf2c3598f15fd30183cd8c32e35e757a7564b31391b6f4c95382a21",
                "git_blob": "c0807c7e844f385a7bc72b70d31f0230dd4893d3"
            },
            "original_ready": {
                "bytes": 584258,
                "sha256": "9beee48320a07352e4b0c1c461e51628bc81c1b8335bcf553247e9aba8dbc7e5",
                "git_blob": "debbe7687b8323a169d374dd0dfc165412c9b209"
            },
            "source_plan": {
                "bytes": 7601,
                "sha256": "bdcdbb97e1bc35a2598a482ca0bd2d824499ed32d500eebd86fc31da8b6dc945",
                "git_blob": "ff2459a83d9e6244230b1c88ac440bfec2efbb4b"
            },
            "source": {
                "bytes": 7810,
                "sha256": "7b761f8b3677c992482f1fea2e5c8e26b17be4b18b6931b4abfbf13e992c6c91",
                "git_blob": "24c2d96d2f94ab7010a120ce8f84b99c00ba695d"
            },
            "object": {
                "bytes": 674856,
                "sha256": "1b275f505890f68cab5ee30e3aa34bf7447422f0b8b604c3b154ceb9e0c74273",
                "git_blob": "32745bd79a1ea3aa5ec4c6791ac684232823aa68"
            },
            "full": {
                "bytes": 2334,
                "sha256": "12eff47f37b92556df26895a924f84cd970a63dd338705a465fddaf3adcddd4d",
                "git_blob": "95e16fb80a37ddb7f7339b3d9e4a426c59ea74a8"
            },
            "imported": {
                "bytes": 924,
                "sha256": "8d104fd1b1c25d789bf4dadc769f5a106e1745f3c57a65427b2ea141bb97f5d4",
                "git_blob": "6416b4c28a9b46a1ed752604eef05af4eec58bc3"
            },
            "stage_logs": {
                "compile": {
                    "bytes": 621,
                    "sha256": "1353c4caab0b24002197edf025f10c772bf0e0501312f7f1536b3cfdcaab4fc0",
                    "git_blob": "d4e68110d23a88f978fd07ef0de5b68c4bb57657"
                },
                "default_replay": {
                    "bytes": 0,
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
                },
                "imported_axiom_audit": {
                    "bytes": 1974,
                    "sha256": "9cdc9754b930c8707fa09722f77234a8a169b95c3fe49a9f1d7a41995d35832a",
                    "git_blob": "22885a83b604552b1f12e008c00a860cbf455604"
                },
                "full_literal_audit": {
                    "bytes": 621,
                    "sha256": "1353c4caab0b24002197edf025f10c772bf0e0501312f7f1536b3cfdcaab4fc0",
                    "git_blob": "d4e68110d23a88f978fd07ef0de5b68c4bb57657"
                }
            },
            "canonical_registry_admission": False,
            "provider_recompilation": False,
            "custody_qualification": "Exact original24c four-gate report and successful copy-only publication are bound to the same source/object. This author read the complete published report and manifest only; raw provider object and original stage files are verified by the selected future copy-only preparation, never regenerated.",
            "publication_manifest": {
                "bytes": 174413,
                "sha256": "2b6da445efb9f5388247dd458bb1f2b6d4cc819f920b68cbd145407cb34c90f5",
                "git_blob": "1f3e0ce4a004093b1b69e84a8380db5729d8b748"
            },
            "publication_run": {
                "run_id": 52993324208,
                "job_id": 164081144928
            }
        },
        "old_has_query_names": True,
        "old_query_names": ["Direct196Overflow.EighthBoundaryLift.lowCarry", "Direct196Overflow.EighthBoundaryLift.inferredGrowth", "Direct196Overflow.EighthBoundaryLift.seventhImage", "Direct196Overflow.EighthBoundaryLift.eighthImage", "Direct196Overflow.EighthBoundaryLift.liftCandidates", "Direct196Overflow.EighthBoundaryLift.inferredGrowth_actual", "Direct196Overflow.EighthBoundaryLift.actual_eighth_lift"],
        "selected_has_query_names": True,
        "selected_query_names": ["Direct196Overflow.EighthBoundaryLift.lowCarry", "Direct196Overflow.EighthBoundaryLift.inferredGrowth", "Direct196Overflow.EighthBoundaryLift.seventhImage", "Direct196Overflow.EighthBoundaryLift.eighthImage", "Direct196Overflow.EighthBoundaryLift.liftCandidates", "Direct196Overflow.EighthBoundaryLift.inferredGrowth_actual", "Direct196Overflow.EighthBoundaryLift.actual_eighth_lift"]
    },
    "P196.Direct196Overflow.ActualPrefixFromTwo": {
        "source": "9187de358d85e89f094769be886f58a236f07169",
        "old_authority": {
            "schema": "p196.exact-local-native-four-gate-authority.v1",
            "status": "LOCAL_FOUR_GATE_VERIFIED",
            "run": {
                "run_id": 52994080384,
                "job_id": 164083689386,
                "head": "af23827d06b505390207e62b84325d116a34e4df"
            },
            "original_artifact": {
                "run": 52994080384,
                "job": 164083689386,
                "head": "af23827d06b505390207e62b84325d116a34e4df",
                "run_attempt": 1,
                "conclusion": "success",
                "artifact": 18341807080,
                "archive_bytes": 2927453,
                "archive_sha256": "b50e68bcc89111486eaa4a9ab9942266d03fa9383d74976944a8b5830de24831",
                "expected_file_count": None
            },
            "report": {
                "bytes": 258410,
                "sha256": "475b174d0d8981885dec9623dc01ef71d43e3d3c29cbbce21a37dd931117720d",
                "git_blob": "11babc5ce327789de74c5f37d84bbd82e52f214b"
            },
            "completion": {
                "bytes": 647,
                "sha256": "5ab074f56ae742610d3bc1dae1f199fdf8e6573f258def51e6e685400f83398c",
                "git_blob": "ab349f24801f5350436cfd543c29301b58d1d7e1"
            },
            "source_consumption": {
                "bytes": 1886,
                "sha256": "3b819f9896c4cc4020030ec54e6a60647d1d4145dc19d6200f73fec9fda05693",
                "git_blob": "8e7f0fd11085ff4b9af866bde0270fe236d393d8"
            },
            "original_ready": {
                "bytes": 636358,
                "sha256": "19665a6dd36281b5c9f1c93679f1639df7d598676a4c4bf9ccb2a9f20ae0f103",
                "git_blob": "76773dc867fe3c919adf24659c3d2e60bb60130d"
            },
            "source_plan": {
                "bytes": 42761,
                "sha256": "f4eb711b2cb295f7db747df1d062b68236291e9795aeab2c83b3001ad314d508",
                "git_blob": "d10be6b501b9db0cca6b39ad00774753a3fc41cb"
            },
            "source": {
                "bytes": 3648,
                "sha256": "625d39d21e158e2b5b57a6d2afe721e2b0655d4b1ba0a3bc21e8868bf71269e3",
                "git_blob": "9187de358d85e89f094769be886f58a236f07169"
            },
            "object": {
                "git_blob": "39543ed9fc613f379c04521c8d00ac2a9742b76a",
                "bytes": 190392,
                "sha256": "8212ca1aade120cee95338c9e3032ae29c2bbbae8d73c400715d9b2f6864d1c2"
            },
            "full": {
                "bytes": 680,
                "sha256": "35e441055826116879a62532f27aeb2b53a84d0a9936a770a5dc49fa6ad10428",
                "git_blob": "36d7380693775385470ed652d575932a71215fcd"
            },
            "imported": {
                "bytes": 340,
                "sha256": "a67c5d7b3a730089468e856816e6366f9e21f7dbe51ea0f72f6c35d22d190fdc",
                "git_blob": "91a6b4b01f4b0e636d6888698f5b6ca2b094051d"
            },
            "stage_logs": {
                "compile": {
                    "bytes": 219,
                    "sha256": "8bcacc6b81c8dbd51d55e3275a0d8648360b68123b43a5bbd911aca7d737b5e1",
                    "git_blob": "b92c7a059fc59f2008c6844889360df7edf77213"
                },
                "default_replay": {
                    "bytes": 0,
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
                },
                "imported_axiom_audit": {
                    "bytes": 636,
                    "sha256": "713ca462c61f4a6aa1f501aa74d719fbaa990c999500c62e4acd9bc323a68252",
                    "git_blob": "dd22e96412a3670a388a31456bb8624a69da870f"
                },
                "full_literal_audit": {
                    "bytes": 219,
                    "sha256": "8bcacc6b81c8dbd51d55e3275a0d8648360b68123b43a5bbd911aca7d737b5e1",
                    "git_blob": "b92c7a059fc59f2008c6844889360df7edf77213"
                }
            },
            "publication_manifest": {
                "bytes": 190163,
                "sha256": "983f339fcda47671e2338fbc24519e9aaf4875193a4ab5e62c1812eec8744501",
                "git_blob": "a017fd6c4b5ad7d9c5f09387ea50ba852986feca"
            },
            "publication_run": {
                "run_id": 52999033061,
                "job_id": 164100288206
            },
            "canonical_registry_admission": False,
            "provider_recompilation": False,
            "custody_qualification": "Exact original four-gate result and copy-only published bytes; no replay."
        },
        "selected_authority": {
            "schema": "p196.exact-local-native-four-gate-authority.v1",
            "status": "LOCAL_FOUR_GATE_VERIFIED",
            "run": {
                "run_id": 52994080384,
                "job_id": 164083689386,
                "head": "af23827d06b505390207e62b84325d116a34e4df"
            },
            "original_artifact": {
                "run": 52994080384,
                "job": 164083689386,
                "head": "af23827d06b505390207e62b84325d116a34e4df",
                "run_attempt": 1,
                "conclusion": "success",
                "artifact": 18341807080,
                "archive_bytes": 2927453,
                "archive_sha256": "b50e68bcc89111486eaa4a9ab9942266d03fa9383d74976944a8b5830de24831",
                "expected_file_count": None
            },
            "report": {
                "bytes": 258410,
                "sha256": "475b174d0d8981885dec9623dc01ef71d43e3d3c29cbbce21a37dd931117720d",
                "git_blob": "11babc5ce327789de74c5f37d84bbd82e52f214b"
            },
            "source_consumption": {
                "git_blob": "8e7f0fd11085ff4b9af866bde0270fe236d393d8",
                "bytes": 1886,
                "sha256": "3b819f9896c4cc4020030ec54e6a60647d1d4145dc19d6200f73fec9fda05693"
            },
            "completion": {
                "git_blob": "ab349f24801f5350436cfd543c29301b58d1d7e1",
                "bytes": 647,
                "sha256": "5ab074f56ae742610d3bc1dae1f199fdf8e6573f258def51e6e685400f83398c"
            },
            "original_ready": {
                "git_blob": "76773dc867fe3c919adf24659c3d2e60bb60130d",
                "bytes": 636358,
                "sha256": "19665a6dd36281b5c9f1c93679f1639df7d598676a4c4bf9ccb2a9f20ae0f103"
            },
            "source_plan": {
                "git_blob": "d10be6b501b9db0cca6b39ad00774753a3fc41cb",
                "bytes": 42761,
                "sha256": "f4eb711b2cb295f7db747df1d062b68236291e9795aeab2c83b3001ad314d508"
            },
            "source": {
                "bytes": 3648,
                "sha256": "625d39d21e158e2b5b57a6d2afe721e2b0655d4b1ba0a3bc21e8868bf71269e3",
                "git_blob": "9187de358d85e89f094769be886f58a236f07169"
            },
            "object": {
                "git_blob": "39543ed9fc613f379c04521c8d00ac2a9742b76a",
                "bytes": 190392,
                "sha256": "8212ca1aade120cee95338c9e3032ae29c2bbbae8d73c400715d9b2f6864d1c2"
            },
            "full": {
                "bytes": 680,
                "sha256": "35e441055826116879a62532f27aeb2b53a84d0a9936a770a5dc49fa6ad10428",
                "git_blob": "36d7380693775385470ed652d575932a71215fcd"
            },
            "imported": {
                "bytes": 340,
                "sha256": "a67c5d7b3a730089468e856816e6366f9e21f7dbe51ea0f72f6c35d22d190fdc",
                "git_blob": "91a6b4b01f4b0e636d6888698f5b6ca2b094051d"
            },
            "stage_logs": {
                "compile": {
                    "git_blob": "b92c7a059fc59f2008c6844889360df7edf77213",
                    "bytes": 219,
                    "sha256": "8bcacc6b81c8dbd51d55e3275a0d8648360b68123b43a5bbd911aca7d737b5e1"
                },
                "default_replay": {
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "bytes": 0,
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                },
                "imported_axiom_audit": {
                    "git_blob": "dd22e96412a3670a388a31456bb8624a69da870f",
                    "bytes": 636,
                    "sha256": "713ca462c61f4a6aa1f501aa74d719fbaa990c999500c62e4acd9bc323a68252"
                },
                "full_literal_audit": {
                    "git_blob": "b92c7a059fc59f2008c6844889360df7edf77213",
                    "bytes": 219,
                    "sha256": "8bcacc6b81c8dbd51d55e3275a0d8648360b68123b43a5bbd911aca7d737b5e1"
                }
            },
            "canonical_registry_admission": False,
            "provider_recompilation": False,
            "publication_manifest": {
                "bytes": 190163,
                "sha256": "983f339fcda47671e2338fbc24519e9aaf4875193a4ab5e62c1812eec8744501",
                "git_blob": "a017fd6c4b5ad7d9c5f09387ea50ba852986feca"
            },
            "publication_run": {
                "run_id": 52999033061,
                "head_sha": "b43ec1552b86bdab87f7207fdd0ac25c160c93a6"
            },
            "custody_adoption": {
                "bytes": 3915,
                "sha256": "00ad34fcabe262c4c4e7347cdeecd072217f6e1745dee72967a26c69032f5341",
                "git_blob": "86378b6771812411d923118da3c15f99069e23ae"
            },
            "custody_qualification": "Original copy-only publication completed with whole remote readbacks. This plan reuses exact source and compiled-object identities without executing providers."
        },
        "old_has_query_names": False,
        "old_query_names": None,
        "selected_has_query_names": True,
        "selected_query_names": ["Direct196Overflow.ActualPrefixFromTwo.second_prefix_member", "Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two"]
    }
}

def queue2_original_row_identity(name,old,current):
    """Bind both exact historical representations; all source/public/import fields stay equal."""
    if name not in QUEUE2_EXACT_REPRESENTATION_ROWS:
        need(current==old,"Original85 provider row changed")
        return
    expected=QUEUE2_EXACT_REPRESENTATION_ROWS[name]
    need(old["source"]["git_blob"]==current["source"]["git_blob"]==expected["source"] and
         old["authority"]==expected["old_authority"] and
         current["authority"]==expected["selected_authority"] and
         ("query_names" in old)==expected["old_has_query_names"] and
         old.get("query_names")==expected["old_query_names"] and
         ("query_names" in current)==expected["selected_has_query_names"] and
         current.get("query_names")==expected["selected_query_names"],
         "Exact two-row historical metadata representation differs")
    need({k:v for k,v in old.items() if k not in ("authority","query_names")}==
         {k:v for k,v in current.items() if k not in ("authority","query_names")},
         "Original85 public source/object/import metadata changed")

def verify_queue_provider(descriptor,P,B,raw,module):
    """Validate one of three fixed original queue2 results; no execution or network."""
    original_order=[
        "ffb9d481a4a38ec010b4ca9f1a6ea017118062f0",
        "46a77e061a42c14181f8bfd274cd1867e0cb42eb",
        "a060844dafb2edd2fb85ed079c0d6a38896c7f85",
        "a438961c93d4b40707a4db81402d78d895d1c56c",
        "e8c50b0b492e8eb9828aad391840e3f7094bd819"]
    rules={
        "P196.Direct196Overflow.COneOnePairedNine":(0,[3,0,6,3],3),
        "P196.Direct196Overflow.COneAOneFiveParentFinite":(1,[3,0,6,3],3),
        "P196.Direct196Overflow.COneAOneG42G47EighthLower":(4,[2,0,4,2],2)}
    need(module in rules,"Unselected original queue provider")
    index,events,declarations=rules[module];source=original_order[index]
    wanted_roles={"source","audit","imported_axiom","plan","target","report","completion",
        "source_consumption","ready","promotion","accepted_object","publication_manifest",
        "queue_result","queue_completion","queue_ready","queue_started","config","adapter","guard",
        "selection","provider_plan","stage_compile","stage_default_replay",
        "stage_imported_axiom_audit","stage_full_literal_audit","custody_adoption","qualified_row"}
    need(set(raw)==set(descriptor["files"])==wanted_roles and
         descriptor["schema"]=="p196.original-queued-four-gate-copied-provider.v1" and
         descriptor["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY" and
         descriptor["module"]==module and descriptor["source"]["git_blob"]==source and
         descriptor["query_events"]==events and descriptor["provider_execution_permitted"] is False and
         descriptor["canonical_registry_promotion"] is False,
         "Original queue provider descriptor differs or remains pending")
    for role,data in raw.items():
        need(pin(data)==descriptor["files"][role]["pin"],"Original queue input identity differs: "+role)
    need(pin(raw["provider_plan"])==QUEUE2_ORIGINAL_PROVIDER_PLAN_PIN,
         "Pinned original queue2 provider plan differs")
    def doc(role):
        return D.unique(raw[role])
    def bound(role,want):
        got=pin(raw[role])
        need(got["bytes"]==want["bytes"] and got["sha256"]==want["sha256"] and
             ("git_blob" not in want or got["git_blob"]==want["git_blob"]),
             "Original queue evidence link differs: "+role)
        return got
    need(descriptor["original_run"]=={"run_id":53031160724,"job_id":164207650509,
        "head":"709277b64a236cb1afaa3218ac0d0348b9a23942"},
        "Wrong original queue run")
    publication=doc("publication_manifest")
    need(publication["schema"]=="P196_ROOT972_FIXED_FIVE_ORIGINAL_BLOB_MANIFEST_V1" and
         publication["repository"]=="taco-jpg/p196-algorithm" and
         publication["original_run"]==53031160724 and publication["original_job"]==164207650509 and
         publication["original_head"]==descriptor["original_run"]["head"] and
         publication["publication_run"]==descriptor["publication_run"]["run_id"] and
         publication["fixed_source_order"]==original_order and
         publication["original_artifact"]["artifact"]==18357521157 and
         publication["original_archive"]["bytes"]==13860203 and
         publication["original_archive"]["sha256"]=="bb96107fcaa5cbb92210e6c155f6dde02c602ebe019585d4d0a1e48416af0222",
         "Original queue publication custody differs")
    for role in ("report","completion","source_consumption","ready","promotion","accepted_object",
                 "stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit",
                 "queue_result","queue_completion","queue_ready","queue_started"):
        published_role=role if role.startswith("queue_") else source+"/"+role
        matches=[r for r in publication["selected"] if r["role"]==published_role]
        need(len(matches)==1 and matches[0]["original"]==descriptor["files"][role]["pin"],
             "Original queue publication member differs: "+role)
    work=[r for r in publication["selected"] if r["role"]==source+"/work_object"]
    need(len(work)==1 and work[0]["original"]==descriptor["object"]==
         descriptor["files"]["accepted_object"]["pin"],"Original queued object aliases differ")
    queue=doc("queue_result");queue_done=doc("queue_completion");base=doc("queue_ready")
    start=doc("queue_started");old_config=doc("config");old_guard=doc("guard")
    old_selection=doc("selection");old_providers=doc("provider_plan")
    need([r["source"]["git_blob"] for r in old_selection["targets"]]==original_order and
         queue_done["source_order"]==start["source_order"]==base["source_order"]==original_order,
         "Original queue source order differs")
    qualified=[original_order[i] for i in (0,1,3,4)]
    need(queue["schema"]=="p196.root972.fixed-five-queue-result.v1" and
         queue["status"]==queue_done["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         queue["qualified_accepted_sources"]==queue_done["accepted"]==qualified and
         queue["native_processes"]==queue_done["native_processes"]==17 and
         queue["provider_builds"]==queue["provider_replays"]==
             queue_done["provider_builds"]==queue_done["provider_replays"]==0 and
         queue["final_shared_integrity_errors"]==queue_done["final_shared_integrity_errors"]==[] and
         queue["automatic_source_retry"] is False and queue["automatic_queue_retry"] is False and
         queue_done["automatic_retry"] is False and source in qualified and
         queue["targets"][original_order[2]]["status"]=="FAILED_CONSUMED" and
         queue["targets"][source]["status"]=="ACCEPTED_FOUR_GATES",
         "Original partial qualification or non-reentry accounting differs")
    bound("queue_result",queue_done["result"])
    for role in ("config","adapter","selection"):
        bound(role,queue[role]);bound(role,base[role])
    bound("queue_ready",queue["initial_ready"]);bound("queue_ready",start["ready"])
    bound("config",start["config"]);bound("selection",start["selection"])
    bound("guard",old_config["fresh_authority"]["pin"])
    bound("provider_plan",old_config["provider_plan"]["pin"])
    bound("selection",old_config["selection"]["pin"])
    bound("adapter",old_config["adapter_pin"])
    need(old_config["context"]==base["context"]==
         "/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five2_v1" and
         old_guard["targets"]==[{"source":s["source"]["git_blob"],"module":s["module"]}
                               for s in old_selection["targets"]] and
         len(old_providers["providers"])==85 and old_providers["pending_provider_count"]==0 and
         base["schema"]=="p196.root972.fixed-five-shared-preparation.v1" and
         base["status"]=="PASS_COPY_ONLY_FIXED_FIVE_PREPARATION_UNENTERED" and
         base["provider_count"]==base["initial_provider_count"]==85 and
         len(base["context_files"])==185 and base["promoted"]==[] and
         base["runtime_records"]==B["runtime_records"] and len(base["runtime_records"])==1497,
         "Original queue context or provider scope differs")
    need(set(old_providers["providers"])<=set(P["providers"]) and
         len(base["restored_accepted_objects"])==85,
         "Original queue dependency closure missing")
    for name,old in old_providers["providers"].items():
        queue2_original_row_identity(name,old,P["providers"][name])
        rows=[r for r in base["restored_accepted_objects"] if r["module"]==name]
        need(len(rows)==1,"Original queue provider pair not unique")
        item=rows[0]
        need(item["source_git_blob"]==old["source"]["git_blob"] and
             item["source_identity"]["bytes"]==old["source"]["bytes"] and
             item["source_identity"]["sha256"]==old["source"]["sha256"] and
             item["source_identity"]["permissions"]==0o444 and
             item["object_git_blob"]==old["object"]["git_blob"] and
             item["bytes"]==old["object"]["bytes"] and item["sha256"]==old["object"]["sha256"] and
             item["permissions"]==0o444 and item["provider_compilation_or_replay"] is False and
             old_config["provider_basis"]["providers"][name]=={"source":old["source"],"object":old["object"]},
             "Original queue provider source/object identity differs")
    fixed=old_selection["targets"][index]
    need(fixed["module"]==module and fixed["source"]==descriptor["source"] and
         fixed["events"]==events and fixed["queue_dependencies"]==[],
         "Original queued source contract differs")
    spec=doc("target")
    need(fixed["spec"]==spec and spec["module"]==module and spec["source_git_sha1"]==source and
         [len(spec[k+"_queries"]) for k in ("source","imported_axiom","audit")]==[events[0],events[2],events[3]] and
         spec["literal_declarations"]==declarations and spec["required_leaf_stage_count"]==4 and
         spec["required_leaf_stage_order"]==list(POLICY.STAGES),
         "Original queued query/literal contract differs")
    for role in ("source","audit","imported_axiom","plan"):
        got=bound(role,fixed["files"][role]["pin"])
        if role!="plan":
            need(got["git_blob"]==spec[role+"_git_sha1"] and
                 [got["bytes"],got["sha256"]]==spec[role+"_pin"],
                 "Original queued source or full audit changed")
        else:need(got["git_blob"]==spec["source_plan_git_sha1"],"Original mathematical plan changed")
    bound("target",fixed["files"]["spec"]["pin"])
    original_targets=[r for r in doc("plan")["targets"] if r["module"]==module]
    need(len(original_targets)==1 and original_targets[0]["source"]==descriptor["source"] and
         original_targets[0]["audit"]==fixed["full"] and
         original_targets[0]["imported_audit"]==fixed["imported"],
         "Original mathematical target tuple differs")
    report=doc("report");done=doc("completion");marker=doc("source_consumption")
    ready=doc("ready");promotion=doc("promotion")
    POLICY.verify_completed_gate_rows(report,done,source,module)
    bound("report",done["result"]);bound("source_consumption",done["source_consumption"])
    bound("source_consumption",report["source_consumption"]["pin"])
    bound("source_consumption",queue["targets"][source]["consumption"])
    bound("completion",queue["targets"][source]["completion"])
    need(marker["schema"]=="p196.root972.local-source-entry.v1" and
         marker["source"]==source and marker["module"]==module and
         marker["automatic_reentry_allowed"] is False and marker["context"]==base["context"],
         "Original durable queue source entry differs")
    for role in ("config","adapter"):
        bound(role,marker[role]);bound(role,ready[role])
    for field in ("fresh_authority","reservation","current_consumption"):bound("guard",marker[field])
    bound("ready",marker["ready"]);bound("ready",marker["fixed_queue_ready"])
    bound("queue_started",marker["queue_started"])
    bound("ready",report["fixed_queue_context"]["ready"])
    bound("queue_ready",report["fixed_queue_context"]["initial_ready"])
    prior=[p for p in queue["promotions"] if original_order.index(p["source"]["git_blob"])<index]
    need([p["source"]["git_blob"] for p in prior]==[s for s in qualified if original_order.index(s)<index] and
         ready["promoted"]==prior==report["fixed_queue_context"]["prior_promotions"] and
         ready["schema"]=="p196.root972.fixed-queue-leaf-ready.v1" and
         ready["status"]=="PASS_SAME_SHARED_CONTEXT_LEAF_UNENTERED" and
         ready["source"]==source and ready["module"]==module and ready["context"]==base["context"] and
         ready["selected_target"]==spec and ready["runtime_records"]==base["runtime_records"] and
         ready["provider_count"]==len(ready["restored_accepted_objects"])==85+len(prior) and
         len(ready["context_files"])==185+len(prior) and
         report["fixed_queue_context"]["initial_provider_count"]==85 and
         report["fixed_queue_context"]["effective_provider_count"]==85+len(prior),
         "Original per-leaf queued preparation differs")
    expected_pairs={r["module"]:r for r in base["restored_accepted_objects"]}
    for pr in prior:
        old_target=next(r for r in old_selection["targets"] if r["source"]==pr["source"])
        need(pr["module"]==old_target["module"] and pr["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
             pr["native_provider_calls"]==0 and pr["protected_shared_object"]["permissions"]==0o444,
             "Historical same-queue prior promotion differs")
        expected_pairs[pr["module"]]={"source_git_blob":pr["source"]["git_blob"],
            "source_identity":{"bytes":pr["source"]["bytes"],"sha256":pr["source"]["sha256"],"permissions":0o444},
            "object_git_blob":pr["protected_shared_object"]["git_blob"],
            "bytes":pr["protected_shared_object"]["bytes"],"sha256":pr["protected_shared_object"]["sha256"]}
    need({r["module"] for r in ready["restored_accepted_objects"]}==set(expected_pairs),
         "Original per-leaf provider modules differ")
    for item in ready["restored_accepted_objects"]:
        want=expected_pairs[item["module"]]
        need(all(item[k]==want[k] for k in ("source_git_blob","source_identity","object_git_blob","bytes","sha256")) and
             item["provider_compilation_or_replay"] is False and item["permissions"]==0o444,
             "Original per-leaf provider pair changed")
    for role in ("source","audit","imported_axiom"):
        records=[r for r in ready["context_files"] if r["path"]=="work/source/"+spec[role+"_path"]]
        need(len(records)==1 and records[0]["bytes"]==pin(raw[role])["bytes"] and
             records[0]["sha256"]==pin(raw[role])["sha256"] and records[0]["permissions"]==0o444,
             "Original per-leaf source/audit preparation differs")
    for i,stage in enumerate(report["stages"]):
        kind=stage["kind"];label="01_"+module+("_default_same_object_replay" if kind=="default_replay" else "_"+kind)
        need(stage["label"]==label and stage["log"]["path"]=="logs/"+label+".log" and stage["started"] is True and
             stage.get("query_outputs",0)==events[i] and stage["effective_limits"]["cpu_count"]==1 and
             stage["effective_limits"]["cpu_seconds"]==600 and
             stage["effective_limits"]["memory_bytes"]==8589934592 and
             0<float(stage["effective_limits"]["wall_seconds"])<=600,
             "Original queued stage event or resource contract differs")
        bound("stage_"+kind,stage["log"])
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==module]
    modules=[r for r in report["modules"] if r["module"]==module]
    need(len(objects)==len(modules)==1 and objects[0]["component_accepted"] is True and
         objects[0]["path"]=="objects/"+spec["object_relative_path"] and modules[0]["accepted"] is True and
         [modules[0]["source_query_count"],modules[0]["imported_axiom_query_count"],
          modules[0]["full_audit_query_count"]]==[events[0],events[2],events[3]],
         "Original queued object was not accepted")
    object_pin=bound("accepted_object",objects[0])
    bound("accepted_object",modules[0]["compiled_object"])
    need(object_pin==descriptor["object"] and objects[0]["logical_git_blob"]==object_pin["git_blob"] and
         promotion in queue["promotions"] and promotion["source"]==descriptor["source"] and
         promotion["module"]==module and promotion["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
         promotion["native_provider_calls"]==0 and promotion["protected_shared_object"]["permissions"]==0o444 and
         all(all(promotion[field][k]==object_pin[k] for k in object_pin)
             for field in ("original_object","protected_shared_object","archive")),
         "Original queued object promotion/aliases differ")
    for role,field in (("report","report"),("completion","completion"),("source_consumption","source_consumption")):
        bound(role,promotion["authority"][field])
    need(promotion["authority"]["source"]==descriptor["source"] and
         promotion["authority"]["object"]==object_pin and
         promotion["authority"]["provider_replay_allowed"] is False and
         promotion["authority"]["canonical_registry_admission"] is False,
         "Original queued promotion authority differs")
    provider=P["providers"][module];custody=doc("custody_adoption")
    need(provider==doc("qualified_row") and
         provider["status"]=="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY" and
         provider["source"]==descriptor["source"] and provider["object"]==object_pin and
         provider["authority"]["kind"]=="ORIGINAL_ROOT972_NATIVE_ALL_FOUR_GATES" and
         provider["authority"]["run_id"]==53031160724 and provider["authority"]["job_id"]==164207650509 and
         provider["authority"]["native_report"]==pin(raw["report"]) and
         provider["authority"]["completion"]==pin(raw["completion"]) and
         provider["authority"]["source_consumption"]==pin(raw["source_consumption"]) and
         provider["authority"]["original_promotion"]==pin(raw["promotion"]) and
         provider["authority"]["publication_manifest"]==pin(raw["publication_manifest"]) and
         provider["authority"]["custody_adoption"]==pin(raw["custody_adoption"]) and
         provider["authority"]["provider_replay_allowed"] is False and
         custody["schema"]=="P196_QUEUE2_ORIGINAL_CUSTODY_ADOPTION_V1" and
         custody["status"]=="ORIGINAL_FOUR_ACCEPTED_OBJECTS_CUSTODY_VERIFIED_NO_REPLAY" and
         custody["original_run"]==53031160724 and custody["original_job"]==164207650509 and
         custody["publication_run"]==descriptor["publication_run"]["run_id"] and
         custody["publication_job"]==descriptor["publication_run"]["job_id"] and
         custody["manifest"]==pin(raw["publication_manifest"]) and
         custody["qualified_sources"]==qualified and custody["failed_consumed_source"]==original_order[2] and
         custody["native_calls"]==custody["provider_replays"]==0 and
         {"source":source,"module":module,"object":object_pin} in custody["objects"],
         "Selected literal Root copied-provider row or custody authority differs")
    return {"module":module,"source_git_blob":source,"object_git_blob":object_pin["git_blob"],
        "bytes":object_pin["bytes"],"sha256":object_pin["sha256"],"permissions":0o444,
        "source_identity":{"bytes":descriptor["source"]["bytes"],"sha256":descriptor["source"]["sha256"],"permissions":0o444},
        "provider_compilation_or_replay":False,"copied_from_prepared_ready":pin(raw["ready"])}
# Disabled queue5 component. Original queue3 metadata only; no network or execution.
# Insertion uses the existing runner's need, pin, D and POLICY bindings.
QUEUE3_ORIGINAL_CONTEXT_PINS = {
    "queue_ready": {
        "bytes": 770528,
        "sha256": "55e9c7f70cff0c4630cb1d09cde8490da091c5f68c2d4a5c3ef25989879adb98",
        "git_blob": "859603418e0de9dc87bb0061928be031672174e9"
    },
    "provider_plan": {
        "bytes": 236847,
        "sha256": "6c8bf27b7b3080c2a9bef4aa37deb485051a1bbca774136681c67506666b7ad8",
        "git_blob": "5110a478ff89d3b211ddb70fa2e241c9845dd900"
    },
    "config": {
        "bytes": 222443,
        "sha256": "8e2d42f5722ef0183520e0e5d1775177cfff3c02ebb2cbf0e3de5f7f3032aaf7",
        "git_blob": "5fb0745959bf6e60b83804b97db27aefe8a32a41"
    },
    "selection": {
        "bytes": 49275,
        "sha256": "4c9dd923f8d44896d352cba2c18c769da4d09f658b2c07e46af09fcd18451154",
        "git_blob": "e37fb108d73d8b1917297610882ff5c9640eb2b8"
    },
    "guard": {
        "bytes": 178837,
        "sha256": "17c3cc365e80cf62d9ae933a0999c0bbf01baf7f1a854b9f70dfd33e3c81fb4e",
        "git_blob": "75ca5508ba9195e873dc92092c4629e40166e8be"
    },
    "adapter": {
        "bytes": 56979,
        "sha256": "a4936dccc6bf8eeebbba9200aa6ccac4de2bdb67f355254b02ae3921252d6e1c",
        "git_blob": "2d854e1744523d4f42a79e3b35bee79a1023aedb"
    },
    "queue_result": {
        "bytes": 14925,
        "sha256": "8ff70ddc02e98bd37dbf1dea9b2f072d3e0136c18dbcc4d6b10587287d2d26a1",
        "git_blob": "2dbc88fb3009e1ea54ad5a161717907c9df8f3b3"
    },
    "queue_completion": {
        "bytes": 850,
        "sha256": "9f85d7a5790abaac92882c918828a70b79abdd9d962f71a9cf6ea22977988125",
        "git_blob": "29b51cc69ee2838cd5355661b405f608b7dac4d8"
    },
    "queue_started": {
        "bytes": 988,
        "sha256": "bcb4f661874759d745f89f28fb00081b2ece13ecdc305b186f1108112ac0db18",
        "git_blob": "a5c245201b6332102d830dfe424616af88622b9e"
    },
    "publication_manifest": {
        "bytes": 651312,
        "sha256": "9358e4f92ab9dc5aba595cbaefe90a7fec949fca473c49d16e839f31dec3e9b5",
        "git_blob": "258bd4a92def83f3e83361c725c19494a8a49bdc"
    },
    "custody_adoption": {
        "bytes": 4077,
        "sha256": "22831740be6eeac1fb4e06cb4283b76cc8211b3ae389f3704c1253fa34c57b12",
        "git_blob": "b96d073ec2ada55743f9c2f685e9754ddacd3eec"
    }
}
QUEUE3_METADATA_ONLY = {
    "P196.Direct196Overflow.COneAOneFiveParentFinite": {
        "source": {
            "bytes": 2672,
            "sha256": "948e810edb659adc066b348aa7581c66373e499a36d2b26f1710c5b692fca0bc",
            "git_blob": "46a77e061a42c14181f8bfd274cd1867e0cb42eb"
        },
        "object": {
            "bytes": 83952,
            "sha256": "a603fa6f32cc1a9d882d6bffd36e59b521a2a8300ffc110ee98a92d79fd809a1",
            "git_blob": "0f4de2093545ab48634878e988382a1843d3a66a"
        }
    },
    "P196.Direct196Overflow.COneAOneFiveParentActual": {
        "source": {
            "bytes": 7953,
            "git_blob": "d763f5fc1b6482235e14553f21e68b75fb62ddab",
            "sha256": "a31e28c6d08d4cb8d0fdcd3eeeb9ad500ee91da319ec69f888334f05d85dcd9a"
        },
        "object": {
            "bytes": 1165856,
            "git_blob": "e98ebf15de1cd66915b470c9b71858311848bd31",
            "sha256": "16713d4b1a6ee95295eec7feec1af717bdf5262fdd77e7c7ceea5dfe31105596"
        }
    }
}

def queue3_same_pin(left,right):
    return all(left.get(k)==right.get(k) for k in ("bytes","sha256","git_blob"))

def queue3_original_shared_intersection(old_providers,base,old_config,P):
    """Verify all original88 pairs independently; copy only the required intersection."""
    old=old_providers["providers"]
    selected=P["providers"]
    excluded={"P196.Direct196Overflow.COneAOneFiveParentFinite"}
    need(len(old)==88 and old_providers["pending_provider_count"]==0 and
         set(old_config["provider_basis"]["providers"])==set(old) and
         base["provider_count"]==base["initial_provider_count"]==88 and
         len(base["context_files"])==191 and
         len({r["path"] for r in base["context_files"]})==191 and
         len(base["restored_accepted_objects"])==88 and
         {r["module"] for r in base["restored_accepted_objects"]}==set(old),
         "Exact original88 metadata/context differs")
    need(set(old)-set(selected)==excluded and len(set(old)&set(selected))==87 and
         not (set(QUEUE3_METADATA_ONLY)&set(selected)),
         "Original queue3 metadata-only rows leaked into the selected provider union")
    for name,provider in old.items():
        rows=[r for r in base["restored_accepted_objects"] if r["module"]==name]
        need(len(rows)==1,"Original queue3 provider pair not unique")
        item=rows[0]
        need(item["source_git_blob"]==provider["source"]["git_blob"] and
             item["source_identity"]["bytes"]==provider["source"]["bytes"] and
             item["source_identity"]["sha256"]==provider["source"]["sha256"] and
             item["source_identity"]["permissions"]==0o444 and
             item["object_git_blob"]==provider["object"]["git_blob"] and
             item["bytes"]==provider["object"]["bytes"] and
             item["sha256"]==provider["object"]["sha256"] and
             item["permissions"]==0o444 and item["provider_compilation_or_replay"] is False and
             old_config["provider_basis"]["providers"][name]==
                 {"source":provider["source"],"object":provider["object"]},
             "Original queue3 source/object metadata differs")
        if name in excluded:
            expected=QUEUE3_METADATA_ONLY[name]
            need(queue3_same_pin(provider["source"],expected["source"]) and
                 queue3_same_pin(provider["object"],expected["object"]),
                 "Unselected original finite metadata identity differs")
        else:
            current=selected[name]
            need(queue3_same_pin(current["source"],provider["source"]) and
                 queue3_same_pin(current["object"],provider["object"]) and
                 current["imports"]==provider["imports"],
                 "Shared queue3 source/object/import identity differs")
            for field in ("audit","imported_audit","contracts",
                          "theorem_endpoints","definition_endpoints"):
                need(current.get(field)==provider.get(field),
                     "Shared queue3 public metadata differs: "+field)
    return sorted(set(old)&set(selected))

def queue3_original_leaf_intersection(ready,old_providers,old_selection,P):
    """Keep the two original nonimport rows as metadata; acquire neither object."""
    rows=ready["restored_accepted_objects"]
    modules={r["module"] for r in rows}
    selected=P["providers"]
    need(len(modules)==len(rows) and modules-set(selected)==set(QUEUE3_METADATA_ONLY) and
         not (set(QUEUE3_METADATA_ONLY)&set(selected)),
         "Original queue3 leaf metadata-only scope differs")
    old_targets={r["module"]:r for r in old_selection["targets"]}
    for item in rows:
        name=item["module"]
        if name in QUEUE3_METADATA_ONLY:
            expected=QUEUE3_METADATA_ONLY[name]
            need(item["source_git_blob"]==expected["source"]["git_blob"] and
                 item["source_identity"]["bytes"]==expected["source"]["bytes"] and
                 item["source_identity"]["sha256"]==expected["source"]["sha256"] and
                 item["object_git_blob"]==expected["object"]["git_blob"] and
                 item["bytes"]==expected["object"]["bytes"] and
                 item["sha256"]==expected["object"]["sha256"] and
                 item["provider_compilation_or_replay"] is False,
                 "Original nonimport source/object identity differs")
            continue
        provider=selected[name]
        original_imports=(old_providers["providers"][name]["imports"]
            if name in old_providers["providers"] else old_targets[name]["spec"]["source_imports"])
        need(item["source_git_blob"]==provider["source"]["git_blob"] and
             item["source_identity"]["bytes"]==provider["source"]["bytes"] and
             item["source_identity"]["sha256"]==provider["source"]["sha256"] and
             item["object_git_blob"]==provider["object"]["git_blob"] and
             item["bytes"]==provider["object"]["bytes"] and
             item["sha256"]==provider["object"]["sha256"] and
             item["provider_compilation_or_replay"] is False and
             provider["imports"]==original_imports,
             "Selected queue3 leaf intersection identity differs")
    return sorted(modules&set(selected))

def verify_queue3_provider(descriptor,P,B,raw,module):
    """Validate one of three exact original queue3 results; no execution or network."""
    original_order=[
        "d763f5fc1b6482235e14553f21e68b75fb62ddab",
        "e2d2c53fad7ac81f1690fe213d918a6cb264dd76",
        "41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0",
        "c29fcf45f47990a4db0651b446ef437cec6319c7",
        "00210b496b9558d6cdaabf160ea7ea06b955fde5"]
    rules={
        "P196.Direct196Overflow.COneAOneG42PairedHistory":(1,[1,0,2,1],1),
        "P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite":(3,[3,0,6,3],3),
        "P196.Direct196Overflow.COneAOneG47ParentFinite":(4,[3,0,6,3],3)}
    need(module in rules,"Unselected original queue provider")
    index,events,declarations=rules[module];source=original_order[index]
    wanted_roles={"source","audit","imported_axiom","plan","target","report","completion",
        "source_consumption","ready","promotion","accepted_object","publication_manifest",
        "queue_result","queue_completion","queue_ready","queue_started","config","adapter","guard",
        "selection","provider_plan","stage_compile","stage_default_replay",
        "stage_imported_axiom_audit","stage_full_literal_audit","custody_adoption","qualified_row"}
    need(set(raw)==set(descriptor["files"])==wanted_roles and
         descriptor["schema"]=="p196.original-queue3-four-gate-copied-provider.v1" and
         descriptor["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY" and
         descriptor["module"]==module and descriptor["source"]["git_blob"]==source and
         descriptor["query_events"]==events and descriptor["provider_execution_permitted"] is False and
         descriptor["canonical_registry_promotion"] is False,
         "Original queue provider descriptor differs or remains pending")
    for role,data in raw.items():
        need(pin(data)==descriptor["files"][role]["pin"],"Original queue input identity differs: "+role)
    for role,expected in QUEUE3_ORIGINAL_CONTEXT_PINS.items():
        need(pin(raw[role])==expected,"Pinned original queue3 context differs: "+role)
    def doc(role):
        return D.unique(raw[role])
    def bound(role,want):
        got=pin(raw[role])
        need(got["bytes"]==want["bytes"] and got["sha256"]==want["sha256"] and
             ("git_blob" not in want or got["git_blob"]==want["git_blob"]),
             "Original queue evidence link differs: "+role)
        return got
    need(descriptor["original_run"]=={"run_id":53039924746,"job_id":164236622218,
        "head":"510bdb0092e7387f27442ab60dd7b4fe305544af"},
        "Wrong original queue run")
    publication=doc("publication_manifest")
    need(publication["schema"]=="P196_ROOT972_FIXED_FIVE_ORIGINAL_BLOB_MANIFEST_V1" and
         publication["repository"]=="taco-jpg/p196-algorithm" and
         publication["original_run"]==53039924746 and publication["original_job"]==164236622218 and
         publication["original_head"]==descriptor["original_run"]["head"] and
         publication["publication_run"]==descriptor["publication_run"]["run_id"] and
         publication["fixed_source_order"]==original_order and
         publication["original_artifact"]["artifact"]==18360551858 and
         publication["original_archive"]["bytes"]==18122872 and
         publication["original_archive"]["sha256"]=="d6773da30a72cf25d95cc378b2a12320b7aa028c28327f164bc1eebf375f787b",
         "Original queue publication custody differs")
    for role in ("report","completion","source_consumption","ready","promotion","accepted_object",
                 "stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit",
                 "queue_result","queue_completion","queue_ready","queue_started"):
        published_role=role if role.startswith("queue_") else source+"/"+role
        matches=[r for r in publication["selected"] if r["role"]==published_role]
        need(len(matches)==1 and matches[0]["original"]==descriptor["files"][role]["pin"],
             "Original queue publication member differs: "+role)
    work=[r for r in publication["selected"] if r["role"]==source+"/work_object"]
    need(len(work)==1 and work[0]["original"]==descriptor["object"]==
         descriptor["files"]["accepted_object"]["pin"],"Original queued object aliases differ")
    queue=doc("queue_result");queue_done=doc("queue_completion");base=doc("queue_ready")
    start=doc("queue_started");old_config=doc("config");old_guard=doc("guard")
    old_selection=doc("selection");old_providers=doc("provider_plan")
    need([r["source"]["git_blob"] for r in old_selection["targets"]]==original_order and
         queue_done["source_order"]==start["source_order"]==base["source_order"]==original_order,
         "Original queue source order differs")
    qualified=[original_order[i] for i in (0,1,3,4)]
    need(queue["schema"]=="p196.root972.fixed-five-queue-result.v1" and
         queue["status"]==queue_done["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         queue["qualified_accepted_sources"]==queue_done["accepted"]==qualified and
         queue["native_processes"]==queue_done["native_processes"]==17 and
         queue["provider_builds"]==queue["provider_replays"]==
             queue_done["provider_builds"]==queue_done["provider_replays"]==0 and
         queue["final_shared_integrity_errors"]==queue_done["final_shared_integrity_errors"]==[] and
         queue["automatic_source_retry"] is False and queue["automatic_queue_retry"] is False and
         queue_done["automatic_retry"] is False and source in qualified and
         queue["targets"][original_order[2]]["status"]=="FAILED_CONSUMED" and
         queue["targets"][source]["status"]=="ACCEPTED_FOUR_GATES",
         "Original partial qualification or non-reentry accounting differs")
    bound("queue_result",queue_done["result"])
    for role in ("config","adapter","selection"):
        bound(role,queue[role]);bound(role,base[role])
    bound("queue_ready",queue["initial_ready"]);bound("queue_ready",start["ready"])
    bound("config",start["config"]);bound("selection",start["selection"])
    bound("guard",old_config["fresh_authority"]["pin"])
    bound("provider_plan",old_config["provider_plan"]["pin"])
    bound("selection",old_config["selection"]["pin"])
    bound("adapter",old_config["adapter_pin"])
    need(old_config["context"]==base["context"]==
         "/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five3_v1" and
         old_guard["targets"]==[{"source":s["source"]["git_blob"],"module":s["module"]}
                               for s in old_selection["targets"]] and
         len(old_providers["providers"])==88 and old_providers["pending_provider_count"]==0 and
         base["schema"]=="p196.root972.fixed-five-shared-preparation.v1" and
         base["status"]=="PASS_COPY_ONLY_FIXED_FIVE_PREPARATION_UNENTERED" and
         base["provider_count"]==base["initial_provider_count"]==88 and
         len(base["context_files"])==191 and base["promoted"]==[] and
         base["runtime_records"]==B["runtime_records"] and len(base["runtime_records"])==1497,
         "Original queue context or provider scope differs")
    queue3_original_shared_intersection(old_providers,base,old_config,P)
    fixed=old_selection["targets"][index]
    need(fixed["module"]==module and fixed["source"]==descriptor["source"] and
         fixed["events"]==events and fixed["queue_dependencies"]==[],
         "Original queued source contract differs")
    spec=doc("target")
    need(fixed["spec"]==spec and spec["module"]==module and spec["source_git_sha1"]==source and
         [len(spec[k+"_queries"]) for k in ("source","imported_axiom","audit")]==[events[0],events[2],events[3]] and
         spec["literal_declarations"]==declarations and spec["required_leaf_stage_count"]==4 and
         spec["required_leaf_stage_order"]==list(POLICY.STAGES),
         "Original queued query/literal contract differs")
    for role in ("source","audit","imported_axiom","plan"):
        got=bound(role,fixed["files"][role]["pin"])
        if role!="plan":
            need(got["git_blob"]==spec[role+"_git_sha1"] and
                 [got["bytes"],got["sha256"]]==spec[role+"_pin"],
                 "Original queued source or full audit changed")
        else:need(got["git_blob"]==spec["source_plan_git_sha1"],"Original mathematical plan changed")
    bound("target",fixed["files"]["spec"]["pin"])
    original_targets=[r for r in doc("plan")["targets"] if r["module"]==module]
    need(len(original_targets)==1 and original_targets[0]["source"]==descriptor["source"] and
         original_targets[0]["audit"]==fixed["full"] and
         original_targets[0]["imported_audit"]==fixed["imported"],
         "Original mathematical target tuple differs")
    report=doc("report");done=doc("completion");marker=doc("source_consumption")
    ready=doc("ready");promotion=doc("promotion")
    POLICY.verify_completed_gate_rows(report,done,source,module)
    bound("report",done["result"]);bound("source_consumption",done["source_consumption"])
    bound("source_consumption",report["source_consumption"]["pin"])
    bound("source_consumption",queue["targets"][source]["consumption"])
    bound("completion",queue["targets"][source]["completion"])
    need(marker["schema"]=="p196.root972.local-source-entry.v1" and
         marker["source"]==source and marker["module"]==module and
         marker["automatic_reentry_allowed"] is False and marker["context"]==base["context"],
         "Original durable queue source entry differs")
    for role in ("config","adapter"):
        bound(role,marker[role]);bound(role,ready[role])
    for field in ("fresh_authority","reservation","current_consumption"):bound("guard",marker[field])
    bound("ready",marker["ready"]);bound("ready",marker["fixed_queue_ready"])
    bound("queue_started",marker["queue_started"])
    bound("ready",report["fixed_queue_context"]["ready"])
    bound("queue_ready",report["fixed_queue_context"]["initial_ready"])
    prior=[p for p in queue["promotions"] if original_order.index(p["source"]["git_blob"])<index]
    need([p["source"]["git_blob"] for p in prior]==[s for s in qualified if original_order.index(s)<index] and
         ready["promoted"]==prior==report["fixed_queue_context"]["prior_promotions"] and
         ready["schema"]=="p196.root972.fixed-queue-leaf-ready.v1" and
         ready["status"]=="PASS_SAME_SHARED_CONTEXT_LEAF_UNENTERED" and
         ready["source"]==source and ready["module"]==module and ready["context"]==base["context"] and
         ready["selected_target"]==spec and ready["runtime_records"]==base["runtime_records"] and
         ready["provider_count"]==len(ready["restored_accepted_objects"])==88+len(prior) and
         len(ready["context_files"])==191+len(prior) and
         report["fixed_queue_context"]["initial_provider_count"]==88 and
         report["fixed_queue_context"]["effective_provider_count"]==88+len(prior),
         "Original per-leaf queued preparation differs")
    expected_pairs={r["module"]:r for r in base["restored_accepted_objects"]}
    for pr in prior:
        old_target=next(r for r in old_selection["targets"] if r["source"]==pr["source"])
        need(pr["module"]==old_target["module"] and pr["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
             pr["native_provider_calls"]==0 and pr["protected_shared_object"]["permissions"]==0o444,
             "Historical same-queue prior promotion differs")
        expected_pairs[pr["module"]]={"source_git_blob":pr["source"]["git_blob"],
            "source_identity":{"bytes":pr["source"]["bytes"],"sha256":pr["source"]["sha256"],"permissions":0o444},
            "object_git_blob":pr["protected_shared_object"]["git_blob"],
            "bytes":pr["protected_shared_object"]["bytes"],"sha256":pr["protected_shared_object"]["sha256"]}
    need({r["module"] for r in ready["restored_accepted_objects"]}==set(expected_pairs),
         "Original per-leaf provider modules differ")
    for item in ready["restored_accepted_objects"]:
        want=expected_pairs[item["module"]]
        need(all(item[k]==want[k] for k in ("source_git_blob","source_identity","object_git_blob","bytes","sha256")) and
             item["provider_compilation_or_replay"] is False and item["permissions"]==0o444,
             "Original per-leaf provider pair changed")
    queue3_original_leaf_intersection(ready,old_providers,old_selection,P)
    for role in ("source","audit","imported_axiom"):
        records=[r for r in ready["context_files"] if r["path"]=="work/source/"+spec[role+"_path"]]
        need(len(records)==1 and records[0]["bytes"]==pin(raw[role])["bytes"] and
             records[0]["sha256"]==pin(raw[role])["sha256"] and records[0]["permissions"]==0o444,
             "Original per-leaf source/audit preparation differs")
    for i,stage in enumerate(report["stages"]):
        kind=stage["kind"];label="01_"+module+("_default_same_object_replay" if kind=="default_replay" else "_"+kind)
        need(stage["label"]==label and stage["log"]["path"]=="logs/"+label+".log" and stage["started"] is True and
             stage.get("query_outputs",0)==events[i] and stage["effective_limits"]["cpu_count"]==1 and
             stage["effective_limits"]["cpu_seconds"]==600 and
             stage["effective_limits"]["memory_bytes"]==8589934592 and
             0<float(stage["effective_limits"]["wall_seconds"])<=600,
             "Original queued stage event or resource contract differs")
        bound("stage_"+kind,stage["log"])
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==module]
    modules=[r for r in report["modules"] if r["module"]==module]
    need(len(objects)==len(modules)==1 and objects[0]["component_accepted"] is True and
         objects[0]["path"]=="objects/"+spec["object_relative_path"] and modules[0]["accepted"] is True and
         [modules[0]["source_query_count"],modules[0]["imported_axiom_query_count"],
          modules[0]["full_audit_query_count"]]==[events[0],events[2],events[3]],
         "Original queued object was not accepted")
    object_pin=bound("accepted_object",objects[0])
    bound("accepted_object",modules[0]["compiled_object"])
    need(object_pin==descriptor["object"] and objects[0]["logical_git_blob"]==object_pin["git_blob"] and
         promotion in queue["promotions"] and promotion["source"]==descriptor["source"] and
         promotion["module"]==module and promotion["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
         promotion["native_provider_calls"]==0 and promotion["protected_shared_object"]["permissions"]==0o444 and
         all(all(promotion[field][k]==object_pin[k] for k in object_pin)
             for field in ("original_object","protected_shared_object","archive")),
         "Original queued object promotion/aliases differ")
    for role,field in (("report","report"),("completion","completion"),("source_consumption","source_consumption")):
        bound(role,promotion["authority"][field])
    need(promotion["authority"]["source"]==descriptor["source"] and
         promotion["authority"]["object"]==object_pin and
         promotion["authority"]["provider_replay_allowed"] is False and
         promotion["authority"]["canonical_registry_admission"] is False,
         "Original queued promotion authority differs")
    provider=P["providers"][module];custody=doc("custody_adoption")
    need(provider==doc("qualified_row") and
         provider["status"]=="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY" and
         provider["source"]==descriptor["source"] and provider["object"]==object_pin and
         provider["authority"]["kind"]=="ORIGINAL_ROOT972_NATIVE_ALL_FOUR_GATES" and
         provider["authority"]["run_id"]==53039924746 and provider["authority"]["job_id"]==164236622218 and
         provider["authority"]["native_report"]==pin(raw["report"]) and
         provider["authority"]["completion"]==pin(raw["completion"]) and
         provider["authority"]["source_consumption"]==pin(raw["source_consumption"]) and
         provider["authority"]["original_promotion"]==pin(raw["promotion"]) and
         provider["authority"]["publication_manifest"]==pin(raw["publication_manifest"]) and
         provider["authority"]["custody_adoption"]==pin(raw["custody_adoption"]) and
         provider["authority"]["provider_replay_allowed"] is False and
         custody["schema"]=="P196_QUEUE3_ORIGINAL_CUSTODY_ADOPTION_V1" and
         custody["status"]=="ORIGINAL_FOUR_ACCEPTED_OBJECTS_CUSTODY_VERIFIED_NO_REPLAY" and
         custody["original_run"]==53039924746 and custody["original_job"]==164236622218 and
         custody["publication_run"]==descriptor["publication_run"]["run_id"] and
         custody["publication_job"]==descriptor["publication_run"]["job_id"] and
         custody["manifest"]==pin(raw["publication_manifest"]) and
         custody["qualified_sources"]==qualified and custody["failed_consumed_source"]==original_order[2] and
         custody["native_calls"]==custody["provider_replays"]==0 and
         {"source":source,"module":module,"object":object_pin} in custody["objects"],
         "Selected literal Root copied-provider row or custody authority differs")
    return {"module":module,"source_git_blob":source,"object_git_blob":object_pin["git_blob"],
        "bytes":object_pin["bytes"],"sha256":object_pin["sha256"],"permissions":0o444,
        "source_identity":{"bytes":descriptor["source"]["bytes"],"sha256":descriptor["source"]["sha256"],"permissions":0o444},
        "provider_compilation_or_replay":False,"copied_from_prepared_ready":pin(raw["ready"])}

def verify_queue4_provider(descriptor,P,B,raw,module):
    """Validate the three reported original queue4 passes only after exact custody is selected."""
    original_order=[
        "58c3e67027b8d8d69b2b145c344c428b8ad236c1",
        "f9f5620e824293c164cfd44d2a981e62059ddefd",
        "aaa7ab06133679fb256099f5fc4a21eb1324c5bd",
        "16422e69f0822a7499c2984e4151aedc07a31d27",
        "e4d955538e00b1e4865aab7ea369b4d3a8fc05b7"]
    rules={
        "P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps":(0,[5,0,10,5],5),
        "P196.Direct196Overflow.BTwoCompleteEighthCaps":(1,[6,0,12,6],6),
        "P196.Direct196Overflow.COneAOneG42LowKBound":(4,[2,0,4,2],2)}
    need(module in rules,"Unselected original queue provider")
    index,events,declarations=rules[module];source=original_order[index]
    wanted_roles={"source","audit","imported_axiom","plan","target","report","completion",
        "source_consumption","ready","promotion","accepted_object","publication_manifest",
        "queue_result","queue_completion","queue_ready","queue_started","config","adapter","guard",
        "selection","provider_plan","stage_compile","stage_default_replay",
        "stage_imported_axiom_audit","stage_full_literal_audit","custody_adoption","qualified_row"}
    need(set(raw)==set(descriptor["files"])==wanted_roles and
         descriptor["schema"]=="p196.original-queue4-four-gate-copied-provider.v1" and
         descriptor["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY" and
         descriptor["module"]==module and descriptor["source"]["git_blob"]==source and
         descriptor["query_events"]==events and descriptor["provider_execution_permitted"] is False and
         descriptor["canonical_registry_promotion"] is False,
         "Original queue provider descriptor differs or remains pending")
    for role,data in raw.items():
        need(pin(data)==descriptor["files"][role]["pin"],"Original queue input identity differs: "+role)
    def doc(role):
        return D.unique(raw[role])
    def bound(role,want):
        got=pin(raw[role])
        need(got["bytes"]==want["bytes"] and got["sha256"]==want["sha256"] and
             ("git_blob" not in want or got["git_blob"]==want["git_blob"]),
             "Original queue evidence link differs: "+role)
        return got
    need(descriptor["original_run"]=={"run_id":53045501257,"job_id":164255015286,
        "head":"e4d515e3025b956bf1b2d60311b1c75580bb76bd"},
        "Wrong original queue run")
    publication=doc("publication_manifest")
    need(publication["schema"]=="P196_ROOT972_FIXED_FIVE_ORIGINAL_BLOB_MANIFEST_V1" and
         publication["repository"]=="taco-jpg/p196-algorithm" and
         publication["original_run"]==53045501257 and publication["original_job"]==164255015286 and
         publication["original_head"]==descriptor["original_run"]["head"] and
         publication["publication_run"]==descriptor["publication_run"]["run_id"] and
         publication["fixed_source_order"]==original_order and
         publication["original_artifact"]["artifact"]==18361888923 and
         publication["original_archive"]["bytes"]==16149417 and
         publication["original_archive"]["sha256"]=="f98bf69bc9962520f3ae38466aa100b6755a96213276a45a0fc3e5c763ccfc74",
         "Original queue publication custody differs")
    for role in ("report","completion","source_consumption","ready","promotion","accepted_object",
                 "stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit",
                 "queue_result","queue_completion","queue_ready","queue_started"):
        published_role=role if role.startswith("queue_") else source+"/"+role
        matches=[r for r in publication["selected"] if r["role"]==published_role]
        need(len(matches)==1 and matches[0]["original"]==descriptor["files"][role]["pin"],
             "Original queue publication member differs: "+role)
    work=[r for r in publication["selected"] if r["role"]==source+"/work_object"]
    need(len(work)==1 and work[0]["original"]==descriptor["object"]==
         descriptor["files"]["accepted_object"]["pin"],"Original queued object aliases differ")
    queue=doc("queue_result");queue_done=doc("queue_completion");base=doc("queue_ready")
    start=doc("queue_started");old_config=doc("config");old_guard=doc("guard")
    old_selection=doc("selection");old_providers=doc("provider_plan")
    need([r["source"]["git_blob"] for r in old_selection["targets"]]==original_order and
         queue_done["source_order"]==start["source_order"]==base["source_order"]==original_order,
         "Original queue source order differs")
    qualified=[original_order[i] for i in (0,1,4)]
    need(queue["schema"]=="p196.root972.fixed-five-queue-result.v1" and
         queue["status"]==queue_done["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         queue["qualified_accepted_sources"]==queue_done["accepted"]==qualified and
         queue["native_processes"]==queue_done["native_processes"]==13 and
         queue["provider_builds"]==queue["provider_replays"]==
             queue_done["provider_builds"]==queue_done["provider_replays"]==0 and
         queue["final_shared_integrity_errors"]==queue_done["final_shared_integrity_errors"]==[] and
         queue["automatic_source_retry"] is False and queue["automatic_queue_retry"] is False and
         queue_done["automatic_retry"] is False and source in qualified and
         queue["targets"][original_order[2]]["status"]=="FAILED_CONSUMED" and
         queue["targets"][original_order[3]]["status"]=="SKIPPED_DEPENDENCY" and
         queue["targets"][original_order[3]]["consumption"] is None and
         queue["targets"][original_order[3]]["completion"] is None and
         queue["targets"][original_order[3]]["native_processes"]==0 and
         queue["targets"][original_order[3]]["blocked_by"]==[original_order[2]] and
         queue["targets"][source]["status"]=="ACCEPTED_FOUR_GATES",
         "Original partial qualification or non-reentry accounting differs")
    bound("queue_result",queue_done["result"])
    for role in ("config","adapter","selection"):
        bound(role,queue[role]);bound(role,base[role])
    bound("queue_ready",queue["initial_ready"]);bound("queue_ready",start["ready"])
    bound("config",start["config"]);bound("selection",start["selection"])
    bound("guard",old_config["fresh_authority"]["pin"])
    bound("provider_plan",old_config["provider_plan"]["pin"])
    bound("selection",old_config["selection"]["pin"])
    bound("adapter",old_config["adapter_pin"])
    need(old_config["context"]==base["context"]==
         "/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five4_v1" and
         old_guard["targets"]==[{"source":s["source"]["git_blob"],"module":s["module"]}
                               for s in old_selection["targets"]] and
         len(old_providers["providers"])==89 and old_providers["pending_provider_count"]==0 and
         base["schema"]=="p196.root972.fixed-five-shared-preparation.v1" and
         base["status"]=="PASS_COPY_ONLY_FIXED_FIVE_PREPARATION_UNENTERED" and
         base["provider_count"]==base["initial_provider_count"]==89 and
         len(base["context_files"])==193 and base["promoted"]==[] and
         base["runtime_records"]==B["runtime_records"] and len(base["runtime_records"])==1497,
         "Original queue context or provider scope differs")
    need(set(old_providers["providers"])<=set(P["providers"]) and
         len(base["restored_accepted_objects"])==89,
         "Original queue dependency closure missing")
    for name,old in old_providers["providers"].items():
        need(P["providers"][name]==old,"Original89 provider row changed")
        rows=[r for r in base["restored_accepted_objects"] if r["module"]==name]
        need(len(rows)==1,"Original queue provider pair not unique")
        item=rows[0]
        need(item["source_git_blob"]==old["source"]["git_blob"] and
             item["source_identity"]["bytes"]==old["source"]["bytes"] and
             item["source_identity"]["sha256"]==old["source"]["sha256"] and
             item["source_identity"]["permissions"]==0o444 and
             item["object_git_blob"]==old["object"]["git_blob"] and
             item["bytes"]==old["object"]["bytes"] and item["sha256"]==old["object"]["sha256"] and
             item["permissions"]==0o444 and item["provider_compilation_or_replay"] is False and
             old_config["provider_basis"]["providers"][name]=={"source":old["source"],"object":old["object"]},
             "Original queue provider source/object identity differs")
    fixed=old_selection["targets"][index]
    need(fixed["module"]==module and fixed["source"]==descriptor["source"] and
         fixed["events"]==events and fixed["queue_dependencies"]==[],
         "Original queued source contract differs")
    spec=doc("target")
    need(fixed["spec"]==spec and spec["module"]==module and spec["source_git_sha1"]==source and
         [len(spec[k+"_queries"]) for k in ("source","imported_axiom","audit")]==[events[0],events[2],events[3]] and
         spec["literal_declarations"]==declarations and spec["required_leaf_stage_count"]==4 and
         spec["required_leaf_stage_order"]==list(POLICY.STAGES),
         "Original queued query/literal contract differs")
    for role in ("source","audit","imported_axiom","plan"):
        got=bound(role,fixed["files"][role]["pin"])
        if role!="plan":
            need(got["git_blob"]==spec[role+"_git_sha1"] and
                 [got["bytes"],got["sha256"]]==spec[role+"_pin"],
                 "Original queued source or full audit changed")
        else:need(got["git_blob"]==spec["source_plan_git_sha1"],"Original mathematical plan changed")
    bound("target",fixed["files"]["spec"]["pin"])
    original_targets=[r for r in doc("plan")["targets"] if r["module"]==module]
    need(len(original_targets)==1 and original_targets[0]["source"]==descriptor["source"] and
         original_targets[0]["audit"]==fixed["full"] and
         original_targets[0]["imported_audit"]==fixed["imported"],
         "Original mathematical target tuple differs")
    report=doc("report");done=doc("completion");marker=doc("source_consumption")
    ready=doc("ready");promotion=doc("promotion")
    POLICY.verify_completed_gate_rows(report,done,source,module)
    bound("report",done["result"]);bound("source_consumption",done["source_consumption"])
    bound("source_consumption",report["source_consumption"]["pin"])
    bound("source_consumption",queue["targets"][source]["consumption"])
    bound("completion",queue["targets"][source]["completion"])
    need(marker["schema"]=="p196.root972.local-source-entry.v1" and
         marker["source"]==source and marker["module"]==module and
         marker["automatic_reentry_allowed"] is False and marker["context"]==base["context"],
         "Original durable queue source entry differs")
    for role in ("config","adapter"):
        bound(role,marker[role]);bound(role,ready[role])
    for field in ("fresh_authority","reservation","current_consumption"):bound("guard",marker[field])
    bound("ready",marker["ready"]);bound("ready",marker["fixed_queue_ready"])
    bound("queue_started",marker["queue_started"])
    bound("ready",report["fixed_queue_context"]["ready"])
    bound("queue_ready",report["fixed_queue_context"]["initial_ready"])
    prior=[p for p in queue["promotions"] if original_order.index(p["source"]["git_blob"])<index]
    need([p["source"]["git_blob"] for p in prior]==[s for s in qualified if original_order.index(s)<index] and
         ready["promoted"]==prior==report["fixed_queue_context"]["prior_promotions"] and
         ready["schema"]=="p196.root972.fixed-queue-leaf-ready.v1" and
         ready["status"]=="PASS_SAME_SHARED_CONTEXT_LEAF_UNENTERED" and
         ready["source"]==source and ready["module"]==module and ready["context"]==base["context"] and
         ready["selected_target"]==spec and ready["runtime_records"]==base["runtime_records"] and
         ready["provider_count"]==len(ready["restored_accepted_objects"])==89+len(prior) and
         len(ready["context_files"])==193+len(prior) and
         report["fixed_queue_context"]["initial_provider_count"]==89 and
         report["fixed_queue_context"]["effective_provider_count"]==89+len(prior),
         "Original per-leaf queued preparation differs")
    expected_pairs={r["module"]:r for r in base["restored_accepted_objects"]}
    for pr in prior:
        old_target=next(r for r in old_selection["targets"] if r["source"]==pr["source"])
        need(pr["module"]==old_target["module"] and pr["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
             pr["native_provider_calls"]==0 and pr["protected_shared_object"]["permissions"]==0o444,
             "Historical same-queue prior promotion differs")
        expected_pairs[pr["module"]]={"source_git_blob":pr["source"]["git_blob"],
            "source_identity":{"bytes":pr["source"]["bytes"],"sha256":pr["source"]["sha256"],"permissions":0o444},
            "object_git_blob":pr["protected_shared_object"]["git_blob"],
            "bytes":pr["protected_shared_object"]["bytes"],"sha256":pr["protected_shared_object"]["sha256"]}
    need({r["module"] for r in ready["restored_accepted_objects"]}==set(expected_pairs),
         "Original per-leaf provider modules differ")
    for item in ready["restored_accepted_objects"]:
        want=expected_pairs[item["module"]]
        need(all(item[k]==want[k] for k in ("source_git_blob","source_identity","object_git_blob","bytes","sha256")) and
             item["provider_compilation_or_replay"] is False and item["permissions"]==0o444,
             "Original per-leaf provider pair changed")
    for role in ("source","audit","imported_axiom"):
        records=[r for r in ready["context_files"] if r["path"]=="work/source/"+spec[role+"_path"]]
        need(len(records)==1 and records[0]["bytes"]==pin(raw[role])["bytes"] and
             records[0]["sha256"]==pin(raw[role])["sha256"] and records[0]["permissions"]==0o444,
             "Original per-leaf source/audit preparation differs")
    for i,stage in enumerate(report["stages"]):
        kind=stage["kind"];label="01_"+module+("_default_same_object_replay" if kind=="default_replay" else "_"+kind)
        need(stage["label"]==label and stage["log"]["path"]=="logs/"+label+".log" and stage["started"] is True and
             stage.get("query_outputs",0)==events[i] and stage["effective_limits"]["cpu_count"]==1 and
             stage["effective_limits"]["cpu_seconds"]==600 and
             stage["effective_limits"]["memory_bytes"]==8589934592 and
             0<float(stage["effective_limits"]["wall_seconds"])<=600,
             "Original queued stage event or resource contract differs")
        bound("stage_"+kind,stage["log"])
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==module]
    modules=[r for r in report["modules"] if r["module"]==module]
    need(len(objects)==len(modules)==1 and objects[0]["component_accepted"] is True and
         objects[0]["path"]=="objects/"+spec["object_relative_path"] and modules[0]["accepted"] is True and
         [modules[0]["source_query_count"],modules[0]["imported_axiom_query_count"],
          modules[0]["full_audit_query_count"]]==[events[0],events[2],events[3]],
         "Original queued object was not accepted")
    object_pin=bound("accepted_object",objects[0])
    bound("accepted_object",modules[0]["compiled_object"])
    need(object_pin==descriptor["object"] and objects[0]["logical_git_blob"]==object_pin["git_blob"] and
         promotion in queue["promotions"] and promotion["source"]==descriptor["source"] and
         promotion["module"]==module and promotion["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
         promotion["native_provider_calls"]==0 and promotion["protected_shared_object"]["permissions"]==0o444 and
         all(all(promotion[field][k]==object_pin[k] for k in object_pin)
             for field in ("original_object","protected_shared_object","archive")),
         "Original queued object promotion/aliases differ")
    for role,field in (("report","report"),("completion","completion"),("source_consumption","source_consumption")):
        bound(role,promotion["authority"][field])
    need(promotion["authority"]["source"]==descriptor["source"] and
         promotion["authority"]["object"]==object_pin and
         promotion["authority"]["provider_replay_allowed"] is False and
         promotion["authority"]["canonical_registry_admission"] is False,
         "Original queued promotion authority differs")
    provider=P["providers"][module];custody=doc("custody_adoption")
    need(provider==doc("qualified_row") and
         provider["status"]=="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY" and
         provider["source"]==descriptor["source"] and provider["object"]==object_pin and
         provider["authority"]["kind"]=="ORIGINAL_ROOT972_NATIVE_ALL_FOUR_GATES" and
         provider["authority"]["run_id"]==53045501257 and provider["authority"]["job_id"]==164255015286 and
         provider["authority"]["native_report"]==pin(raw["report"]) and
         provider["authority"]["completion"]==pin(raw["completion"]) and
         provider["authority"]["source_consumption"]==pin(raw["source_consumption"]) and
         provider["authority"]["original_promotion"]==pin(raw["promotion"]) and
         provider["authority"]["publication_manifest"]==pin(raw["publication_manifest"]) and
         provider["authority"]["custody_adoption"]==pin(raw["custody_adoption"]) and
         provider["authority"]["provider_replay_allowed"] is False and
         custody["schema"]=="P196_QUEUE4_ORIGINAL_CUSTODY_ADOPTION_V1" and
         custody["status"]=="ORIGINAL_THREE_ACCEPTED_OBJECTS_CUSTODY_VERIFIED_NO_REPLAY" and
         custody["original_run"]==53045501257 and custody["original_job"]==164255015286 and
         custody["publication_run"]==descriptor["publication_run"]["run_id"] and
         custody["publication_job"]==descriptor["publication_run"]["job_id"] and
         custody["manifest"]==pin(raw["publication_manifest"]) and
         custody["qualified_sources"]==qualified and custody["failed_consumed_source"]==original_order[2] and
         custody["native_calls"]==custody["provider_replays"]==0 and
         {"source":source,"module":module,"object":object_pin} in custody["objects"],
         "Selected literal Root copied-provider row or custody authority differs")
    return {"module":module,"source_git_blob":source,"object_git_blob":object_pin["git_blob"],
        "bytes":object_pin["bytes"],"sha256":object_pin["sha256"],"permissions":0o444,
        "source_identity":{"bytes":descriptor["source"]["bytes"],"sha256":descriptor["source"]["sha256"],"permissions":0o444},
        "provider_compilation_or_replay":False,"copied_from_prepared_ready":pin(raw["ready"])}

def verified_queue_provider_inputs(C,P,B,module):
    """Read exact published selected queue bytes; never reconstruct or execute an object."""
    descriptor=C["local_verified_providers"][module];raw={}
    for role,item in descriptor["files"].items():
        path=D.safe(ROOT,item["path"]);D.exact(path,item["pin"]);raw[role]=path.read_bytes()
    if module in {"P196.Direct196Overflow.COneAOneG42PairedHistory",
                  "P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite"}:
        result=verify_queue3_provider(descriptor,P,B,raw,module)
    elif module in {"P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps",
                    "P196.Direct196Overflow.BTwoCompleteEighthCaps",
                    "P196.Direct196Overflow.COneAOneG42LowKBound"}:
        result=verify_queue4_provider(descriptor,P,B,raw,module)
    else:
        result=verify_queue_provider(descriptor,P,B,raw,module)
    result["source_path"]=str(D.safe(ROOT,descriptor["files"]["source"]["path"]))
    result["object_path"]=str(D.safe(ROOT,descriptor["files"]["accepted_object"]["path"]))
    return result

def provider_inputs(C,S):
    P=D.read(D.safe(ROOT,C["provider_plan"]["path"]))
    B=D.read(C["basis_ready"]["path"])
    D.exact(C["basis_ready"]["path"],D.BASIS_READY)
    need(B["status"]=="PASS_PURE_PREPARATION_UNENTERED" and B["provider_count"]==125 and
         len(B["runtime_records"])==1497,"Original preparation basis differs")
    originals=D.read(D.safe(ROOT,C["original_provider_plan"]["path"]))
    need(set(originals["providers"])==set(D.ORIGINAL_PROVIDER_MODULES) and
         len(D.ORIGINAL_PROVIDER_MODULES)==83,"Original provider-only projection differs")
    locals=C["local_verified_providers"]
    need(set(P["providers"])==set(D.ORIGINAL_PROVIDER_MODULES)|set(locals) and
         len(P["providers"])==96 and P["pending_provider_count"]==0,
         "Initial queue provider closure is not complete")
    basis={};providers={}
    for module in D.ORIGINAL_PROVIDER_MODULES:
        provider=P["providers"][module]
        need(provider==originals["providers"][module],"Original provider row changed")
        rows=[r for r in B["restored_accepted_objects"] if r["module"]==module]
        need(len(rows)==1,"Missing unique original source/object pair")
        row=rows[0]
        need(row["provider_compilation_or_replay"] is False and
             row["source_git_blob"]==provider["source"]["git_blob"] and
             row["source_identity"]["bytes"]==provider["source"]["bytes"] and
             row["source_identity"]["sha256"]==provider["source"]["sha256"] and
             row["object_git_blob"]==provider["object"]["git_blob"] and
             row["bytes"]==provider["object"]["bytes"] and row["sha256"]==provider["object"]["sha256"],
             "Original accepted pair identity differs")
        expected=D.BASIS_ROOT/"contexts/646137/work"
        need(row["source_path"]==str(expected/"source"/(module.replace(".","/")+".lean")) and
             row["object_path"]==str(expected/"objects"/(module.replace(".","/")+".olean")),
             "Original provider path differs")
        D.exact(row["source_path"],{**provider["source"],"permissions":0o444})
        D.exact(row["object_path"],{**provider["object"],"permissions":0o444})
        basis[module]=row
    for module in locals:
        if module in D.LOCAL_PROVIDER_RULES:
            basis[module]=D.verified_local_provider_inputs(C,P,B,module)
        else:
            basis[module]=verified_queue_provider_inputs(C,P,B,module)
    for module,row in P["providers"].items():
        need(C["provider_basis"]["providers"][module]=={"source":row["source"],"object":row["object"]},
             "Initial provider pin matrix differs")
        providers[module]={"module":module,"raw_source":row["source"],"raw_object":row["object"],
                           "original_authority":row["authority"]}
    need(len(basis)==len(providers)==96,"Initial shared union differs")
    return P,B,basis,providers
def snapshot_files(paths):
    records=[]
    for path in sorted({str(Path(p)) for p in paths}):
        q=Path(path)
        records.append({"path":str(q.relative_to(CONTEXT)),**D.exact(q)})
    return records
def verify_shared(R,providers,extra_target=None):
    need(R["provider_count"]==len(R["restored_accepted_objects"])==len(providers) and
         96<=len(providers)<=101,"Wrong shared provider cardinality")
    need(len(R["context_files"])==207+len(providers)-96,"Wrong shared context cardinality")
    for row in R["runtime_records"]:D.exact(row["path"],row)
    for row in R["context_files"]:D.exact(D.safe(CONTEXT,row["path"]),row)
    need({r["module"] for r in R["restored_accepted_objects"]}==set(providers),
         "Shared provider records differ")
    expected={m.replace(".","/")+".olean" for m in providers}
    found={str(p.relative_to(CONTEXT/"work/objects")) for p in (CONTEXT/"work/objects").rglob("*.olean")}
    allowed=expected|({extra_target.replace(".","/")+".olean"} if extra_target else set())
    need(expected<=found<=allowed,"Unexpected project object in shared context")
    repair_files(CACHED_CONFIG)
def prepare(C,CP,S,O):
    records=validate_targets(C,S)
    P,B,basis,providers=provider_inputs(C,S)
    need(not CONTEXT.exists() and not (ROOT/"QUEUE_STARTED.json").exists(),
         "Queue context or attempt already exists")
    for row,_,_ in records:
        need(not (CONSUMPTION/(row["source"]["git_blob"]+".json")).exists(),
             "A fixed source was already consumed")
        D.authority(C,selected(row["source"]["git_blob"]),providers)
    for row in B["runtime_records"]:D.exact(row["path"],row)
    CONTEXT.mkdir(parents=True,exist_ok=False)
    source_root=CONTEXT/"work/source";objects=CONTEXT/"work/objects"
    source_root.mkdir(parents=True);objects.mkdir()
    (ROOT/"evidence").mkdir(exist_ok=False)
    source_paths=[]
    for row,spec,raw in records:
        E=ROOT/"evidence"/row["source"]["git_blob"];E.mkdir()
        for kind in ("source","imported_axiom","audit"):
            dest=D.safe(source_root,spec[kind+"_path"]);D.new(dest,raw[kind],0o444)
            D.new(D.safe(E/"source",spec[kind+"_path"]),raw[kind],0o444)
            source_paths.append(str(dest))
    copied=[];provider_paths=[]
    for module in P["providers"]:
        provider=P["providers"][module];row=basis[module]
        sd=source_root/(module.replace(".","/")+".lean")
        od=objects/(module.replace(".","/")+".olean")
        D.new(sd,Path(row["source_path"]).read_bytes(),0o444)
        D.new(od,Path(row["object_path"]).read_bytes(),0o444)
        si=D.exact(sd,{**provider["source"],"permissions":0o444})
        oi=D.exact(od,{**provider["object"],"permissions":0o444})
        copied.append({"module":module,"source_path":str(sd),"object_path":str(od),
            "bytes":oi["bytes"],"sha256":oi["sha256"],"permissions":0o444,
            "source_identity":{k:si[k] for k in ("bytes","sha256","permissions")},
            "source_git_blob":provider["source"]["git_blob"],"object_git_blob":provider["object"]["git_blob"],
            "provider_compilation_or_replay":False,"original_authority":provider["authority"],
            "copied_from_prepared_ready":row.get("copied_from_prepared_ready",D.BASIS_READY)})
        provider_paths.extend([sd,od])
    R={"schema":"p196.root972.fixed-five-shared-preparation.v1",
       "status":"PASS_COPY_ONLY_FIXED_FIVE_PREPARATION_UNENTERED","context":str(CONTEXT),
       "config":CP,"adapter":C["adapter_pin"],"selection":C["selection"]["pin"],
       "source_order":[r["source"]["git_blob"] for r,_,_ in records],
       "provider_count":96,"initial_provider_count":96,"provider_basis":C["provider_basis"],
       "basis_ready":D.BASIS_READY,"restored_accepted_objects":copied,
       "runtime_records":B["runtime_records"],"context_files":snapshot_files(source_paths+provider_paths),
       "source_paths":source_paths,"promoted":[],"native_actions":0,"provider_builds":0,"provider_replays":0,
       "original_pure_tests":{"status":"HISTORICAL_BASIS_ONLY_NOT_RERUN",
           "basis_ready":D.BASIS_READY,"historical_records":B["original_pure_tests"],
           "target_test_or_proof_credit":False}}
    verify_shared(R,providers)
    raw=D.encoded(R);D.new(CONTEXT/"QUEUE_READY.json",raw,0o444)
    return {"status":R["status"],"ready":pin(raw),"ready_path":str(CONTEXT/"QUEUE_READY.json"),
            "provider_count":96,"context_files":207,"targets":5,"native_actions":0}
def promotion(row,spec,obj,R,providers):
    E=obj.evidence
    done=D.read(E/"COMPLETION.json");report=D.read(E/"LEAN_VERIFICATION.json")
    POLICY.verify_completed_gate_rows(report,done,row["source"]["git_blob"],row["module"])
    need(done["result"]==pin((E/"LEAN_VERIFICATION.json").read_bytes()) and
         done["source_consumption"]==obj.consumption_pin,"Final original receipts differ")
    source=CONTEXT/"work/source"/spec["source_path"]
    target=CONTEXT/"work/objects"/spec["object_relative_path"]
    archive=E/"objects"/spec["object_relative_path"]
    before=D.exact(target);archived=D.exact(archive)
    need(before==archived,"Accepted original object/archive identity differs")
    objects=[x for x in report["generated_objects_preserved"] if x["module"]==row["module"]]
    need(len(objects)==1 and objects[0]["component_accepted"] is True and
         objects[0]["logical_git_blob"]==before["git_blob"],"Object was not accepted by original finalizer")
    target.chmod(0o444)
    after=D.exact(target,{**{k:before[k] for k in ("bytes","sha256","git_blob")},"permissions":0o444})
    authority_record={"kind":"SAME_QUEUE_ORIGINAL_FOUR_GATE_RESULT",
        "report":pin((E/"LEAN_VERIFICATION.json").read_bytes()),
        "completion":pin((E/"COMPLETION.json").read_bytes()),"source_consumption":obj.consumption_pin,
        "source":row["source"],"object":{k:after[k] for k in ("bytes","sha256","git_blob")},
        "provider_replay_allowed":False,"canonical_registry_admission":False}
    item={"module":row["module"],"source_path":str(source),"object_path":str(target),
        "bytes":after["bytes"],"sha256":after["sha256"],"permissions":0o444,
        "source_identity":{k:D.exact(source)[k] for k in ("bytes","sha256","permissions")},
        "source_git_blob":row["source"]["git_blob"],"object_git_blob":after["git_blob"],
        "provider_compilation_or_replay":False,"original_authority":authority_record}
    receipt={"schema":"p196.fixed-queue-accepted-object-reuse.v1","status":"FOUR_GATE_OBJECT_REUSED_NO_REPLAY",
        "source":row["source"],"module":row["module"],"original_object":before,
        "protected_shared_object":after,"archive":archived,"authority":authority_record,
        "mode_change_only":[before["permissions"],after["permissions"]],"native_provider_calls":0}
    D.new(E/"PROMOTION.json",D.encoded(receipt),0o444)
    for path in (E/"COMPLETION.json",E/"LEAN_VERIFICATION.json",archive,E/"PROMOTION.json",obj.consumption_path):
        DURABLE_BINDINGS.append({"path":str(path),"pin":D.exact(path)})
    R["restored_accepted_objects"].append(item);R["provider_count"]+=1
    R["promoted"].append(receipt)
    R["context_files"].append({"path":str(target.relative_to(CONTEXT)),**after})
    providers[row["module"]]={"module":row["module"],"raw_source":row["source"],
        "raw_object":authority_record["object"],"original_authority":authority_record}
    verify_shared(R,providers)
def discard_rejected_object(row,obj,R,providers):
    target=CONTEXT/"work/objects"/obj.ready["selected_target"]["object_relative_path"]
    if target.exists():
        archive=obj.evidence/"objects"/obj.ready["selected_target"]["object_relative_path"]
        before=D.exact(target);saved=D.exact(archive)
        need(before==saved,"Rejected object lacks exact original preservation")
        D.new(obj.evidence/"REJECTED_OBJECT_REMOVAL.json",D.encoded({
            "status":"ORIGINAL_REJECTED_OBJECT_PRESERVED_SHARED_COPY_REMOVED",
            "source":row["source"],"path":str(target),"archive":str(archive),"identity":before}),0o444)
        target.unlink()
    for path in (obj.evidence/"COMPLETION.json",obj.evidence/"LEAN_VERIFICATION.json",obj.consumption_path):
        DURABLE_BINDINGS.append({"path":str(path),"pin":D.exact(path)})
    verify_shared(R,providers)
def run(C,CP,S,O,expected_ready_sha):
    global CURRENT_READY_PATH,CURRENT_READY_PIN,QUEUE_STARTED_PIN
    queue_start=time.monotonic_ns()
    records=validate_targets(C,S)
    P,B,basis,providers=provider_inputs(C,S)
    ready_raw=(CONTEXT/"QUEUE_READY.json").read_bytes()
    base_ready=pin(ready_raw)
    need(base_ready["sha256"]==expected_ready_sha,"Shared preparation digest differs")
    D.exact(CONTEXT/"QUEUE_READY.json",{**base_ready,"permissions":0o444})
    R=D.unique(ready_raw)
    need(R["config"]==CP and R["adapter"]==C["adapter_pin"] and
         R["selection"]==C["selection"]["pin"] and R["provider_count"]==96 and R["promoted"]==[],
         "Shared preparation control tuple differs")
    verify_shared(R,providers)
    CONSUMPTION.mkdir(parents=True,exist_ok=True)
    states=POLICY.initial_state(S);abort=False;fatal=None
    Q={"schema":"p196.root972.fixed-five-queue-result.v1","status":"STARTING",
       "selection":C["selection"]["pin"],"config":CP,"adapter":C["adapter_pin"],
       "initial_ready":base_ready,"targets":states,"provider_builds":0,"provider_replays":0,
       "automatic_source_retry":False,"automatic_queue_retry":False,"canonical_registry_admission":False,
       "per_source_stage_contract":list(POLICY.STAGES),"queue_limits":S["limits"],
       "cleanup_scope":"Original stage cleanup plus direct adapter-group outer cleanup; SIGKILL cannot promise Python finalization."}
    def save_queue():
        Q["elapsed_seconds"]=(time.monotonic_ns()-queue_start)/10**9
        Q["native_processes"]=sum(x["native_processes"] for x in states.values())
        need(Q["native_processes"]<=20,"Native process budget exceeded")
        O.atomic_json(ROOT/"evidence/QUEUE_RESULT.json",Q)
    def interrupted(signum,frame):
        raise QueueError("Observed queue signal "+str(signum))
    previous={}
    with (CONSUMPTION/"native_lane.lock").open("a+b") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        need(not (ROOT/"QUEUE_STARTED.json").exists(),"Queue attempt cannot be retried")
        for row,_,_ in records:
            need(not (CONSUMPTION/(row["source"]["git_blob"]+".json")).exists(),"Source already consumed")
        start_record={"schema":"p196.root972.fixed-five-attempt.v1","status":"STARTED_NO_AUTOMATIC_RETRY",
            "source_order":[r["source"]["git_blob"] for r,_,_ in records],"config":CP,
            "selection":C["selection"]["pin"],"ready":base_ready,"pid":os.getpid(),
            "started_unix_ns":time.time_ns(),"automatic_retry":False}
        D.new(ROOT/"QUEUE_STARTED.json",D.encoded(start_record),0o444)
        QUEUE_STARTED_PIN=pin(D.encoded(start_record))
        for sig in (signal.SIGTERM,signal.SIGINT):previous[sig]=signal.signal(sig,interrupted)
        try:
            Q["status"]="RUNNING";save_queue()
            for row,spec,raws in records:
                source=row["source"]["git_blob"]
                remaining=POLICY.QUEUE_SECONDS-(time.monotonic_ns()-queue_start)/10**9
                decision,blockers=POLICY.decide(source,states,remaining,abort)
                if decision!="ENTER_ONCE":
                    POLICY.record_skip(states,source,decision,blockers)
                    D.new(ROOT/"evidence"/source/"SKIPPED.json",D.encoded(states[source]),0o444)
                    save_queue()
                    continue
                obj=None
                try:
                    verify_shared(R,providers)
                    need(not (CONSUMPTION/(source+".json")).exists(),"Source already consumed before leaf")
                    A=D.authority(C,selected(source),providers)
                    leaf=json.loads(json.dumps(R))
                    leaf.update(schema="p196.root972.fixed-queue-leaf-ready.v1",
                        status="PASS_SAME_SHARED_CONTEXT_LEAF_UNENTERED",source=source,module=row["module"],
                        selected_target=spec,public_authority=A,
                        prior_accounting={"scope":"FIXED_QUEUE_PRIOR_ENTRIES_RETAINED",
                            "states":json.loads(json.dumps(states)),"prior_consumed_seconds":None,
                            "all_research_seconds":None,"historical_remainder":"UNQUANTIFIED"})
                    E=ROOT/"evidence"/source
                    leaf_raw=D.encoded(leaf);D.new(E/"READY.json",leaf_raw,0o444)
                    CURRENT_READY_PATH=E/"READY.json";CURRENT_READY_PIN=pin(leaf_raw)
                    DURABLE_BINDINGS.append({"path":str(CURRENT_READY_PATH),
                                             "pin":{**CURRENT_READY_PIN,"permissions":0o444}})
                    D.ENTRY_READY_PATH=CURRENT_READY_PATH;D.ENTRY_READY_PIN=CURRENT_READY_PIN
                    O.TARGETS=[spec]
                    source_start=time.monotonic_ns()
                    obj=D.LocalRun(C,CP,source,leaf,O,providers,source_start)
                    obj.evidence=E
                    obj.report["execution_route"]="EXPLICIT_FIXED_FIVE_QUEUE_ONE_SOURCE_FOUR_GATES"
                    obj.report["fixed_queue_context"]={"initial_provider_count":96,
                        "effective_provider_count":len(providers),"ready":CURRENT_READY_PIN,
                        "initial_ready":base_ready,"selection":C["selection"]["pin"],
                        "prior_promotions":list(R["promoted"]),"queue_dependencies":row["queue_dependencies"]}
                    entry={"schema":"p196.root972.local-source-entry.v1","status":"ENTERED_RESULT_NOT_YET_KNOWN",
                        "source":source,"module":row["module"],"reservation":C["fresh_authority"]["pin"],
                        "current_consumption":A["consumption"],"ready":CURRENT_READY_PIN,
                        "fresh_authority":C["fresh_authority"]["pin"],"fixed_queue_ready":CURRENT_READY_PIN,
                        "adapter":C["adapter_pin"],"config":CP,"queue_started":QUEUE_STARTED_PIN,
                        "entered_unix_ns":time.time_ns(),"entered_monotonic_ns":time.monotonic_ns(),
                        "pid":os.getpid(),"context":str(CONTEXT),"automatic_reentry_allowed":False,
                        "qualification":"One fixed queued source; accepted providers copied or reused from earlier four-gate queue results, never replayed."}
                    remaining=POLICY.QUEUE_SECONDS-(time.monotonic_ns()-queue_start)/10**9
                    if remaining<POLICY.PER_SOURCE_SECONDS+POLICY.QUEUE_FINAL_RESERVE_SECONDS:
                        POLICY.record_skip(states,source,"SKIPPED_QUEUE_BUDGET",[])
                        D.new(E/"SKIPPED.json",D.encoded(states[source]),0o444)
                        continue
                    obj.consumption_path,obj.consumption_pin=D.consume_once(CONSUMPTION,selected(source),entry)
                    POLICY.record_entered(states,source,obj.consumption_pin)
                    obj.report["source_consumption"]={"path":str(obj.consumption_path),"pin":obj.consumption_pin}
                    obj.save();save_queue()
                    try:
                        obj.execute()
                    except BaseException as error:
                        obj.report["exception_type"],obj.report["exception"]=type(error).__name__,str(error)
                        D.new(E/"LOCAL_EXCEPTION.txt",traceback.format_exc().encode())
                        obj.save()
                        if isinstance(error,QueueError):abort=True
                    finally:
                        ok=obj.finalize()
                    completion_pin=pin((E/"COMPLETION.json").read_bytes())
                    count=sum(bool(x.get("started")) for x in obj.report["stages"])
                    POLICY.record_terminal(states,source,completion_pin,ok,count)
                    if ok:
                        promotion(row,spec,obj,R,providers)
                    else:
                        need(obj.report["local_final_integrity_errors"]==[] and
                             obj.report["final_input_integrity_errors"]==[],
                             "Shared integrity failure forbids independent continuation")
                        discard_rejected_object(row,obj,R,providers)
                except BaseException as error:
                    abort=True;fatal=type(error).__name__+": "+str(error)
                    states[source]["control_failure"]=fatal
                    if obj is not None:
                        states[source]["native_processes"]=sum(bool(x.get("started"))
                            for x in obj.report["stages"])
                    marker_path=CONSUMPTION/(source+".json")
                    if states[source]["status"]=="NOT_ENTERED":
                        states[source]["status"]=("CONTROL_FAILURE_REQUIRES_REVIEW" if marker_path.exists()
                                                  else "FAILED_BEFORE_CONSUMPTION")
                        if marker_path.exists():
                            states[source]["observed_marker"]=D.exact(marker_path)
                    states[source]["automatic_retry"]=False
                    Q["control_failures"]=Q.get("control_failures",[])+[{"source":source,"error":fatal}]
                    path=ROOT/"evidence"/source/"QUEUE_CONTROL_FAILURE.txt"
                    if not path.exists():D.new(path,traceback.format_exc().encode())
                finally:
                    CURRENT_READY_PATH=None;CURRENT_READY_PIN=None
                    D.ENTRY_READY_PATH=None;D.ENTRY_READY_PIN=None
                    save_queue()
        finally:
            integrity=[]
            try:
                verify_shared(R,providers)
                D.exact(CONTEXT/"QUEUE_READY.json",{**base_ready,"permissions":0o444})
            except BaseException as error:integrity.append(type(error).__name__+": "+str(error))
            for source,state in states.items():
                if state["status"]=="NOT_ENTERED":
                    POLICY.record_skip(states,source,"SKIPPED_QUEUE_ABORT",[])
            if (time.monotonic_ns()-queue_start)/10**9>POLICY.QUEUE_SECONDS:
                integrity.append("Declared queue wall budget exceeded")
            Q["final_shared_integrity_errors"]=integrity
            Q["qualified_accepted_sources"]=[s for s,v in states.items()
                if v["status"]=="ACCEPTED_FOUR_GATES"] if not integrity else []
            Q["source_results_remain_preserved_if_queue_rejected"]=True
            Q["queue_aborted"]=abort
            Q["status"]="PASS_ALL_FIVE_FOUR_GATES" if not abort and not Q.get("control_failures") and not integrity and len(Q["qualified_accepted_sources"])==5 else "PARTIAL_OR_FAILED_QUEUE_PRESERVED"
            Q["promotions"]=R["promoted"];Q["final_provider_count"]=len(providers)
            save_queue()
            D.new(ROOT/"evidence/QUEUE_COMPLETION.json",D.encoded({
                "status":Q["status"],"result":pin((ROOT/"evidence/QUEUE_RESULT.json").read_bytes()),
                "source_order":[r["source"]["git_blob"] for r,_,_ in records],
                "accepted":Q["qualified_accepted_sources"],"native_processes":Q["native_processes"],
                "provider_builds":0,"provider_replays":0,"automatic_retry":False,
                "final_shared_integrity_errors":integrity}),0o444)
            for sig,handler in previous.items():signal.signal(sig,handler)
    return {"status":Q["status"],"accepted":Q["qualified_accepted_sources"],
            "result":str(ROOT/"evidence/QUEUE_RESULT.json")}
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("command",choices=("prepare","run"))
    parser.add_argument("--config-sha256",required=True)
    parser.add_argument("--ready-sha256")
    args=parser.parse_args()
    need("GITHUB_TOKEN" not in os.environ and "GH_TOKEN" not in os.environ,
         "Hosted API token must not enter the native queue process")
    C,CP,S,O=configuration(args.config_sha256)
    if args.command=="prepare":
        need(args.ready_sha256 is None,"Preparation cannot accept a prior READY")
        result=prepare(C,CP,S,O)
    else:
        need(isinstance(args.ready_sha256,str) and re.fullmatch(r"[0-9a-f]{64}",args.ready_sha256),
             "Exact prepared READY digest required")
        result=run(C,CP,S,O,args.ready_sha256)
    print(json.dumps(result,sort_keys=True),flush=True)
    return 0 if result["status"].startswith("PASS_") else 1
if __name__=="__main__":
    raise SystemExit(main())
