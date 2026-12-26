"""Native631 static preparation only; no subject import or execution."""
from pathlib import Path
import copy
import hashlib
import json
import re
BASE=Path(__file__).resolve().parents[2]
ROOT=BASE/"native631"
OLD=BASE/"native630"
INTAKE=BASE/"native630_original_intake"
ROOT_INPUTS=BASE/"native631_root_scope"
PREFIX="research/checkpoints/ffba-left-tail-verified52/"
OLD_PROVIDER_PREFIX="original629-selected294-byte-provider-20261223"
OLD_CONTROL_PREFIX="native630-prefix-ports-runtime-controls-20261223"
PROVIDER_PREFIX="original630-selected300-byte-provider-20261223"
CONTROL_PREFIX="native631-two-zero-following-runtime-controls-20261223"
PREP_PREFIX="native631-author-preparation-20261223"
BRANCH="ci/ffba-two-zero-following-repair631-20261223"
WORKFLOW_PATH=".github/workflows/ffba-two-zero-following-native631.yml"
ARTIFACT_ID=17939186893
ARTIFACT_BYTES=961084896
ARTIFACT_SHA="7c538ec8bd05716ab8c8faf3ea788df0c944fb5f88a4df486502f33877ce1547"
ORIGINAL_RUN=52016707711
ORIGINAL_JOB=160831334931
ORIGINAL_HEAD="1c4af2851b48a854915ecfd8cf47d2435cf45940"
MAIN_ROOT="p196_native630_prefix_ports_remaining/lean"
RUNTIME_SUFFIX="p196_native630_original629_copy294/runtime/P196_Completion36_Runtime_51818078399.zip"
NEW_PROVIDER_WORK="p196_native631_original630_copy300"
NEW_TARGET_WORK="p196_native631_two_zero_following_remaining"
DOWNLOAD_NAME="P196_Original630_52016707711.zip"
PAIR_BYTES=202850250
RUNTIME_BYTES=560416578
TOTAL_BYTES=763266828
MINIMUM_FREE=1791460588
CORE_SHA="dc603d29c1ffbc1ed6b1b58c506c2407211d5c5fd5deff440df7693785d7fff2"
AUTHORITY_COMMIT="4f63fe36f617404d5f5a03d9a2604026bf37861e"
AUTHORITY_TREE="db51878efb81482b5544b06739df218d621a880d"
REPAIR_DIR=BASE/"two_zero_following_repairfb88"

def require(okay, message):
    if not okay:
        raise AssertionError(message)

def identity(value):
    raw = value.encode() if isinstance(value, str) else value
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(), "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def text(path):
    return path.read_text(encoding="utf-8")

def js(value):
    return json.dumps(value, indent=2, ensure_ascii=False) + "\n"

def put(relative, value):
    path = ROOT / relative
    require(ROOT in path.parents, "Preparation destination")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(value if isinstance(value,str) else js(value), encoding="utf-8")
    return path

def read_json(path):
    return json.loads(text(path))

def literal_map(value, mapping):
    pattern = "|".join(re.escape(k) for k in sorted(mapping, key=len, reverse=True))
    return re.sub(pattern, lambda m:mapping[m.group(0)], value)

def integer_map(value, mapping):
    return re.sub(r"\b[0-9]+\b", lambda m:str(mapping[int(m.group())]) if int(m.group()) in mapping else m.group(), value)

def line_inverse(before, after):
    a, b = before.splitlines(keepends=True), after.splitlines(keepends=True)
    require(len(a)==len(b), "Line counts")
    edits = [{"line":i+1,"before":x,"after":y} for i,(x,y) in enumerate(zip(a,b)) if x!=y]
    forward, reverse = a[:], b[:]
    for edit in edits:
        i = edit["line"]-1
        require(forward[i]==edit["before"] and reverse[i]==edit["after"], "Line identity")
        forward[i], reverse[i] = edit["after"], edit["before"]
    require("".join(forward)==after and "".join(reverse)==before, "Whole inverse")
    return {"before":identity(before),"after":identity(after),"edits":edits,"forward_exact":True,"inverse_exact":True}

CORE_TEXT=text(INTAKE/"core635.json")
CORE=json.loads(CORE_TEXT)
require(identity(CORE_TEXT)["sha256"]==CORE_SHA and CORE["accepted_count"]==635,"Current635 core")
ACCEPTANCE_TEXT=text(INTAKE/"acceptance635.json")
ACCEPTANCE=json.loads(ACCEPTANCE_TEXT)
require(identity(ACCEPTANCE_TEXT)["sha256"]=="1d9119fcd8343983bc4786502e8c47214fc96b5cef16f6dffa62d416546c009b","Current635 acceptance")
OLD_PLAN_TEXT=text(OLD/"controls/target_plan.json")
OLD_PLAN=json.loads(OLD_PLAN_TEXT)
OLD_SELECTED_TEXT=text(OLD/"provider/selected294_pairs.json")
OLD_SELECTED=json.loads(OLD_SELECTED_TEXT)
SCOPE_TEXT=text(ROOT_INPUTS/"ROOT_SCOPE.json")
SCOPE=json.loads(SCOPE_TEXT)
require(identity(SCOPE_TEXT)["sha256"]=="d24d389b3ea5ec5f19926750e162f607aa8922e93f9b09f704ed646e965d2159","Exact Root18/88/300 scope")
require(SCOPE["accepted_count"]==635 and len(SCOPE["targets"])==18 and SCOPE["expected_audits"]==88 and SCOPE["accepted_closure_count"]==300,"Root scope counts")
require(SCOPE["targets"]==OLD_PLAN["targets"][6:],"Root original18 target records exact")
PAIRS=SCOPE["accepted_closure"]
CLOSURE={"schema":"p196-native631-accepted300-closure/v1","accepted_count":635,"core_sha256":CORE_SHA,"targets":[t["module"] for t in SCOPE["targets"]],"pairs":PAIRS,"root_scope_sha256":identity(SCOPE_TEXT)["sha256"],"serialization":"Pairs copied literally from Root's exact scope.accepted_closure; standalone JSON formatting is author-generated."}
CLOSURE_TEXT=js(CLOSURE)
CANDIDATE_TEXT=text(ROOT_INPUTS/"executed630_candidate_binding.json")
CANDIDATE=json.loads(CANDIDATE_TEXT)
require(identity(CANDIDATE_TEXT)["sha256"]=="17ce25d0f14e6bb2ff289f22601b7adb3f63c849b378edcccc9ed9cf4a1ce291" and CANDIDATE["status"]=="PASS" and CANDIDATE["candidate"]==ORIGINAL_HEAD,"Exact executed630 candidate")
require(CANDIDATE["original_commit"]["sha"]==ORIGINAL_HEAD and CANDIDATE["original_commit"]["tree"]["sha"]==CANDIDATE["tree"],"Actual executed commit/tree")
OLD_BINDING_TEXT=text(OLD/"LOCAL_BINDING.json")
OLD_BINDING=json.loads(OLD_BINDING_TEXT)
for row in OLD_BINDING["files"]:
 p=OLD/row["section"]/row["path"]
 require(identity(p.read_bytes())=={"bytes":row["bytes"],"sha256":row["sha256"],"git_blob":row["computed_git_blob"]},"Exact executed baseline author bytes:"+row["path"])
for key,path in [("author_map",OLD/"COMPLETE_RECOVERY_MAP.json"),("author_binding",OLD/"LOCAL_BINDING.json")]:
 pin=CANDIDATE["root_gate"][key]
 require(identity(path.read_bytes())["sha256"]==pin["sha256"] and path.stat().st_size==pin["bytes"],"Root adopted exact baseline "+key)
intake_inputs=read_json(INTAKE/"intake_inputs.json")
require(intake_inputs["plan_text"]==OLD_PLAN_TEXT and intake_inputs["batch"]["plan_sha256"]==identity(OLD_PLAN_TEXT)["sha256"],"Actual original630 plan")
REPAIR=text(REPAIR_DIR/"RootEightPhaseFortyThreeTwoZeroFollowing.lean")
require(identity(REPAIR)=={"bytes":8419,"sha256":"10c46555cb0e037735b9ae74be09dddc336908dd00d76d0043874bb9a22bfb4a","git_blob":"767b08cb6ad08233a5ec6a018985ef61af763ec0"},"Final10c4 repair")
TARGETS=copy.deepcopy(OLD_PLAN["targets"][6:])
TARGETS[0].update(source_sha256=identity(REPAIR)["sha256"],source_git_blob=identity(REPAIR)["git_blob"],source_bytes=identity(REPAIR)["bytes"])
peer_config=ROOT/"preparation/repair_peer_binding.json"
REPAIR_PEER=read_json(peer_config) if peer_config.exists() else None
TARGETS[0]["source_review"]={"status":"COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED" if REPAIR_PEER else "PENDING_INDEPENDENT_ROOT_REPAIR_REVIEW_BEFORE_SEAL","path":"adopted_peers/target_01_repair_root_peer.json","new_gate_native_status":"PENDING_FIRST_EXECUTION_OF_REPAIRED_10C4","source_only_author_packet":identity((REPAIR_DIR/"COMPLETE_AUTHOR_MAP.json").read_bytes()),"prior_full_source_review":copy.deepcopy(OLD_PLAN["targets"][6]["source_review"]),"prior_failed_source":{"source_sha256":OLD_PLAN["targets"][6]["source_sha256"],"source_git_blob":OLD_PLAN["targets"][6]["source_git_blob"],"original_run":ORIGINAL_RUN,"position":7,"compile_status":"EXIT_1_THREE_DETERMINISTIC_4M_HEARTBEAT_TIMEOUTS_AND_CASCADE","checker_status":"UNSTARTED","accepted":False,"original_log":"PERMANENTLY_CLOSED_NO_REACQUISITION"}}
if REPAIR_PEER:
 report=text(BASE/REPAIR_PEER["report_relative"])
 require(identity(report)==REPAIR_PEER["report"],"Exact independent repair peer")
 TARGETS[0]["source_review"].update(REPAIR_PEER["report"],checks=REPAIR_PEER["checks"],complete_report_read=True)
AUTHORITY={r["module"]:{"ordinal":i+1,**r} for i,r in enumerate(CORE["pairs"])}
needed,prior=set(),set()
def visit(module):
 if not module.startswith("P196.") or module in needed:return
 require(module in AUTHORITY,"Missing accepted dependency:"+module)
 needed.add(module)
 for child in AUTHORITY[module]["imports"]:visit(child)
for target in TARGETS:
 require(target["module"] not in AUTHORITY and target["module"] not in prior,"Accepted/duplicate target")
 for dep in target["direct_imports"]:
  if dep not in prior:visit(dep)
 prior.add(target["module"])
derived=[r for r in AUTHORITY.values() if r["module"] in needed]
require(derived==PAIRS,"Independent exact300 closure")
require(len(TARGETS)==18 and len(PAIRS)==300 and sum(len(t["expected_audits"]) for t in TARGETS)==88,"Fixed18/88/300")
require(TARGETS[1:]==OLD_PLAN["targets"][7:],"Literal old630 target8-24 records")
require(PAIRS[:-6]==read_json(OLD/"controls/accepted294_closure.json")["pairs"] and [r["ordinal"] for r in PAIRS[-6:]]==list(range(630,636)),"Only six accepted prefix inputs added")
SELECTED=copy.deepcopy(OLD_SELECTED)
for row in SELECTED:
 row["original_location"],row["provenance"]=MAIN_ROOT,"ORIGINAL630_SELECTED294_INPUT"
 for kind in ["source","object"]:
  row[kind]["archive_suffix"]=MAIN_ROOT+"/"+row[kind]["relative"]
  row[kind]["original_absolute_path"]="/home/runner/work/_temp/"+row[kind]["archive_suffix"]
  row[kind]["full_archive_member"]=None
successes=ACCEPTANCE["successful_targets"]
require(len(successes)==6 and ACCEPTANCE["accepted_ordinals"]==list(range(630,636)),"Exact six original successes")
for pair,success,old_target in zip(PAIRS[-6:],successes,OLD_PLAN["targets"][:6]):
 new_pair={**pair,"original_location":MAIN_ROOT,"provenance":"ORIGINAL630_ACCEPTED_PREFIX_TARGET"}
 require(new_pair["module"]==success["module"]==old_target["module"],"Exact accepted prefix module")
 for kind,extension,size in [("source",".lean",old_target["source_bytes"]),("object",".olean",success["object_bytes"])]:
  relative=new_pair["module"].replace(".","/")+extension;suffix=MAIN_ROOT+"/"+relative
  new_pair[kind]={"relative":relative,"original_absolute_path":"/home/runner/work/_temp/"+suffix,"archive_suffix":suffix,"full_archive_member":None,"bytes":size,"sha256":new_pair[kind+"_sha256"],"mode":"0444"}
 require(new_pair["source"]["original_absolute_path"]==success["original_builder_result"]["source"] and new_pair["object"]["original_absolute_path"]==success["object_path"],"Exact original630 byte paths")
 SELECTED.append(new_pair)
require(sum(r["source"]["bytes"]+r["object"]["bytes"] for r in SELECTED)==PAIR_BYTES,"Exact selected proof bytes")
require(PAIR_BYTES+RUNTIME_BYTES==TOTAL_BYTES and ARTIFACT_BYTES+TOTAL_BYTES+64*1024*1024==MINIMUM_FREE,"Exact transport bounds")
