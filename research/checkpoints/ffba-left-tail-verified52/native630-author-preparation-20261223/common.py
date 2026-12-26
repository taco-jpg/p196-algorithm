"""Native630 static preparation; no provider or proof process is imported."""
from pathlib import Path
import copy
import hashlib
import json
import re

BASE = Path(__file__).resolve().parents[2]
ROOT = BASE / "native630"
OLD = BASE / "native629_ancestry61"
INTAKE = BASE / "native629_original_intake"
PREFIX = "research/checkpoints/ffba-left-tail-verified52/"
OLD_PROVIDER_PREFIX = "original628-selected293-byte-provider-20261223"
OLD_CONTROL_PREFIX = "native629-triple-sources-runtime-controls-20261223"
PROVIDER_PREFIX = "original629-selected294-byte-provider-20261223"
CONTROL_PREFIX = "native630-prefix-ports-runtime-controls-20261223"
PREP_PREFIX = "native630-author-preparation-20261223"
BRANCH = "ci/ffba-prefix-ports-repair630-20261223"
WORKFLOW_PATH = ".github/workflows/ffba-prefix-ports-native630.yml"
ARTIFACT_ID = 17937296310
ARTIFACT_BYTES = 943418171
ARTIFACT_SHA = "ae5daa7a8e88e44187d0f7e7c87b386d9a7cce2425123ef1d89b95425d7d0dbd"
ORIGINAL_RUN = 52011750824
ORIGINAL_JOB = 160815511487
ORIGINAL_HEAD = "43028733d78a2984ec762bda19ddce06db800c3c"
MAIN_ROOT = "p196_native629_triple_sources_remaining/lean"
RUNTIME_SUFFIX = "p196_native629_original628_copy293/runtime/P196_Completion36_Runtime_51818078399.zip"
NEW_PROVIDER_WORK = "p196_native630_original629_copy294"
NEW_TARGET_WORK = "p196_native630_prefix_ports_remaining"
DOWNLOAD_NAME = "P196_Original629_52011750824.zip"
PAIR_BYTES = 189866654
RUNTIME_BYTES = 560416578
TOTAL_BYTES = 750283232
MINIMUM_FREE = 1760810267
CORE_SHA = "dbc909ad0df2efbc1059d4d2913b7ce024f9a28577a306bca75aa0582b5e37b9"
AUTHORITY_COMMIT = "9f4df081973112834df014ea3e84cd6cff86c93b"
AUTHORITY_TREE = "cfd7e14fd520c5c6e2ef6130d00487568172e91c"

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

CORE_TEXT = text(INTAKE / "core629.json")
CORE = json.loads(CORE_TEXT)
require(identity(CORE_TEXT)["sha256"]==CORE_SHA and CORE["accepted_count"]==629, "Current629 core")
ACCEPTANCE_TEXT = text(INTAKE / "acceptance629.json")
ACCEPTANCE = json.loads(ACCEPTANCE_TEXT)
require(identity(ACCEPTANCE_TEXT)["sha256"]=="6b0db08771c398b93cbb6e9e5b6a40c525b5875bedcb74802182cf1c0cfb9216", "Current629 acceptance")
OLD_PLAN_TEXT = text(OLD / "controls/target_plan.json")
OLD_PLAN = json.loads(OLD_PLAN_TEXT)
OLD_SELECTED_TEXT = text(OLD / "provider/selected293_pairs.json")
OLD_SELECTED = json.loads(OLD_SELECTED_TEXT)
SCOPE_TEXT = text(BASE / "native630_root_inputs/ROOT_SCOPE.json")
SCOPE = json.loads(SCOPE_TEXT)
CLOSURE_TEXT = text(BASE / "native630_root_inputs/accepted294_closure.json")
CLOSURE = json.loads(CLOSURE_TEXT)
require(identity(CLOSURE_TEXT)["sha256"]=="91d2a1f68049463014a682a6fa43449315b45418f2113864eaed3d4be271c948", "Exact Root294 closure")
require(SCOPE["base_commit"]==AUTHORITY_COMMIT and SCOPE["base_tree"]==AUTHORITY_TREE and SCOPE["targets"]==24 and SCOPE["audits"]==103 and SCOPE["accepted_inputs"]==294, "Root fixed scope")
require(SCOPE["branch"]==BRANCH and SCOPE["workflow"]==WORKFLOW_PATH and SCOPE["actual_inherited_workflow_count"]==62, "Root branch/workflow/base62")
PAIRS = CLOSURE["pairs"]
CANDIDATE = read_json(INTAKE / "root_candidate_binding.json")
require(CANDIDATE["candidate_verified"] and CANDIDATE["commit"]==ORIGINAL_HEAD, "Executed629 candidate")
actual = {r["path"]:r for r in CANDIDATE["files"]}
for section, prefix in [("provider",OLD_PROVIDER_PREFIX),("controls",OLD_CONTROL_PREFIX)]:
    for p in sorted((OLD/section).rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        relative = p.relative_to(OLD/section).as_posix()
        entry = actual.get(PREFIX+prefix+"/"+relative)
        require(entry is not None and identity(p.read_bytes())=={k:entry[k] for k in ["bytes","sha256","git_blob"]}, "Actual executed629 binding:"+relative)

REPAIR = text(BASE / "prefix_ports_repair54d/RootEightPhaseFortyThreeThreePrefixPorts.lean")
require(identity(REPAIR)["sha256"]=="f72e0e830b675e129673ab4361d2d6c4de749b1a7f0e60c31b268c46e9bb4769", "Currentf72e repair")
require(identity(REPAIR)["bytes"]==SCOPE["first_repair"]["source_bytes"] and identity(REPAIR)["git_blob"]==SCOPE["first_repair"]["source_git_blob"], "Root fixed first source")
TARGETS = copy.deepcopy(OLD_PLAN["targets"][1:])
TARGETS[0].update(source_sha256=identity(REPAIR)["sha256"], source_git_blob=identity(REPAIR)["git_blob"], source_bytes=identity(REPAIR)["bytes"])
peer_config = ROOT / "preparation/repair_peer_binding.json"
REPAIR_PEER = read_json(peer_config) if peer_config.exists() else None
TARGETS[0]["source_review"] = {
    "status":"COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED" if REPAIR_PEER else "PENDING_INDEPENDENT_CAP_REPAIR_REVIEW_BEFORE_SEAL",
    "path":"adopted_peers/target_01_repair_cap_peer.json",
    "new_gate_native_status":"PENDING_FIRST_EXECUTION_OF_REPAIRED_F72E",
    "source_only_author_packet":identity((BASE/"prefix_ports_repair54d/COMPLETE_AUTHOR_MAP.json").read_bytes()),
    "prior_full_source_review":copy.deepcopy(OLD_PLAN["targets"][1]["source_review"]),
    "prior_failed_source":{"source_sha256":OLD_PLAN["targets"][1]["source_sha256"],"source_git_blob":OLD_PLAN["targets"][1]["source_git_blob"],"original_run":ORIGINAL_RUN,"position":2,"compile_status":"EXIT_1_INTERNAL_PANIC_OUT_OF_MEMORY","checker_status":"UNSTARTED","accepted":False,"original_log":"PERMANENTLY_CLOSED_NO_REACQUISITION"},
}
if REPAIR_PEER:
    report = text(BASE/REPAIR_PEER["report_relative"])
    require(identity(report)==REPAIR_PEER["report"], "Exact independent source peer")
    TARGETS[0]["source_review"].update(REPAIR_PEER["report"],checks=REPAIR_PEER["checks"],complete_report_read=True)
AUTHORITY = {r["module"]:{"ordinal":i+1,**r} for i,r in enumerate(CORE["pairs"])}
needed, prior = set(), set()
def visit(module):
    if not module.startswith("P196.") or module in needed:
        return
    require(module in AUTHORITY, "Missing accepted dependency:"+module)
    needed.add(module)
    for child in AUTHORITY[module]["imports"]:
        visit(child)
for target in TARGETS:
    require(target["module"] not in AUTHORITY and target["module"] not in prior, "Accepted/duplicate target")
    for dep in target["direct_imports"]:
        if dep not in prior:
            visit(dep)
    prior.add(target["module"])
derived = [r for r in AUTHORITY.values() if r["module"] in needed]
require(derived==PAIRS and CLOSURE["targets"]==[t["module"] for t in TARGETS], "Exact independent294 closure")
require(len(TARGETS)==24 and len(PAIRS)==294 and sum(len(t["expected_audits"]) for t in TARGETS)==103, "Fixed24/103/294")
require(TARGETS[1:]==OLD_PLAN["targets"][2:], "Literal old629 targets3-25 records")
require(PAIRS[:-1]==read_json(OLD/"controls/accepted293_closure.json")["pairs"] and PAIRS[-1]["ordinal"]==629, "Only accepted629 added")
SELECTED = copy.deepcopy(OLD_SELECTED)
for row in SELECTED:
    row["original_location"], row["provenance"] = MAIN_ROOT, "ORIGINAL629_SELECTED293_INPUT"
    for kind in ["source","object"]:
        row[kind]["archive_suffix"] = MAIN_ROOT+"/"+row[kind]["relative"]
        row[kind]["original_absolute_path"] = "/home/runner/work/_temp/"+row[kind]["archive_suffix"]
        row[kind]["full_archive_member"] = None
success = ACCEPTANCE["successful_targets"][0]
new_pair = {**PAIRS[-1],"original_location":MAIN_ROOT,"provenance":"ORIGINAL629_ACCEPTED_PREFIX_TARGET"}
for kind,extension,size in [("source",".lean",OLD_PLAN["targets"][0]["source_bytes"]),("object",".olean",success["object_bytes"])]:
    relative = new_pair["module"].replace(".","/")+extension
    suffix = MAIN_ROOT+"/"+relative
    new_pair[kind] = {"relative":relative,"original_absolute_path":"/home/runner/work/_temp/"+suffix,"archive_suffix":suffix,"full_archive_member":None,"bytes":size,"sha256":new_pair[kind+"_sha256"],"mode":"0444"}
require(new_pair["source"]["original_absolute_path"]==success["original_builder_result"]["source"] and new_pair["object"]["original_absolute_path"]==success["object_path"], "Exact original629 byte paths")
SELECTED.append(new_pair)
require(sum(r["source"]["bytes"]+r["object"]["bytes"] for r in SELECTED)==PAIR_BYTES, "Exact selected proof bytes")
require(PAIR_BYTES+RUNTIME_BYTES==TOTAL_BYTES and ARTIFACT_BYTES+TOTAL_BYTES+64*1024*1024==MINIMUM_FREE, "Exact transport bounds")
