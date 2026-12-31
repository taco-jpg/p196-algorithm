#!/usr/bin/env python3
"""Disabled second fixed-five queue. Copy accepted providers once; preserve four gates per leaf."""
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
CONTEXT=BASE/"local_firstentry_646137_v2/contexts/fixed_five2_v1"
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
    three=D.LOCAL_PROVIDER_RULES["P196.Direct196Overflow.BSavedSevenPathEighthObstructions"]["dependency_modules"]
    rules={"P196.Direct196Overflow.EighthBoundaryLift":{
        "dependency_modules":three,"ready_key":"three_provider_ready",
        "report_context_key":"three_provider_context",
        "ready_schema":"p196.root972.three-provider-preparation.v1",
        "ready_status":"PASS_COPY_ONLY_THREE_PROVIDER_PREPARATION_UNENTERED",
        "provider_count":3,"context_files":9,"query_counts":[7,14,7],"literal_declarations":7},
        "P196.Direct196Overflow.ActualPrefixFromTwo":json.loads("{\"dependency_modules\":[\"P196.Agent104P620Witness.PrefixCertificate\",\"P196.Agent104P620Witness.PrefixInverse\",\"P196.Agent104P620Witness.LongRowsBase\",\"P196.Agent104P620Witness.FastInverse\",\"P196.Agent104P620Witness.FastRowsBase\",\"P196.Agent117P2641.Agent124FastPred\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Agent104P620Witness.PalindromeBridge\",\"P196.Agent104P620Witness.ShortBoundary\",\"P196.Agent104P620Witness.Agent124PrefixK\",\"P196.Agent117P2641.Agent124PrefixR\",\"P196.Agent117P2641.Agent124CodeCert\",\"P196.Agent124ForwardInvariant.A124W3Data000\",\"P196.Agent124ForwardInvariant.A124W3Data001\",\"P196.Agent124ForwardInvariant.A124W3Tree\",\"P196.Agent117P2641.Agent124LeadOne\",\"P196.Agent117P2641.Agent124PrefixL\",\"P196.Agent124ForwardInvariant.Agent124Forward\",\"P196.Agent124ForwardInvariant.A124W3Fwd000\",\"P196.Agent124ForwardInvariant.A124W3Fwd001\",\"P196.Agent124ForwardInvariant.A124W3Fwd002\",\"P196.Agent124ForwardInvariant.A124W3Fwd003\",\"P196.Agent124ForwardInvariant.A124W3Branch\",\"P196.Agent124ForwardInvariant.A124W3Final\",\"P196.Direct196Overflow.ForwardPrefix\"],\"ready_key\":\"clock_two_ready\",\"report_context_key\":\"clock_two_context\",\"ready_schema\":\"p196.root972.clock-two-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_CLOCK_TWO_PREPARATION_UNENTERED\",\"provider_count\":26,\"context_files\":55,\"query_counts\":[2,4,2],\"literal_declarations\":2}")}
    D.LOCAL_PROVIDER_RULES=rules
    need(set(D.LOCAL_VERIFIED_SPECS)==set(rules),"Wrong two local provider descriptors")
    return import_exact("original_four_gate_support",C["original_runner"]["path"],ORIGINAL_RUNNER_PIN)
def configuration(expected_sha):
    global D,CACHED_CONFIG,CACHED_CONFIG_PIN,CACHED_SELECTION
    need(ROOT==BASE/"fixed_five_native_queue2_v1","Wrong fixed queue root")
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
         C["base_root_reserved_sources"]==historical_guard["root_reserved_sources"],
         "Original owner reservation prefix differs")
    F=import_exact("fixed_five_count_finalizer",D.safe(ROOT,C["controls"]["finalizer"]["path"]),
                   C["controls"]["finalizer"]["pin"])
    need(F.finalize_three.__code__.co_freevars==(),"Unexpected finalizer closure")
    O.LOCAL_FINALIZE_125=types.FunctionType(F.finalize_three.__code__,O.__dict__,"finalize_three")
    return C,CP,S,O
def source_peer_binding(peer,row,files):
    """Read one of three exact, pinned existing independent-review schemas."""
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
         len(P["providers"])==85 and P["pending_provider_count"]==0,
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
        basis[module]=D.verified_local_provider_inputs(C,P,B,module)
    for module,row in P["providers"].items():
        need(C["provider_basis"]["providers"][module]=={"source":row["source"],"object":row["object"]},
             "Initial provider pin matrix differs")
        providers[module]={"module":module,"raw_source":row["source"],"raw_object":row["object"],
                           "original_authority":row["authority"]}
    need(len(basis)==len(providers)==85,"Initial shared union differs")
    return P,B,basis,providers
def snapshot_files(paths):
    records=[]
    for path in sorted({str(Path(p)) for p in paths}):
        q=Path(path)
        records.append({"path":str(q.relative_to(CONTEXT)),**D.exact(q)})
    return records
def verify_shared(R,providers,extra_target=None):
    need(R["provider_count"]==len(R["restored_accepted_objects"])==len(providers) and
         85<=len(providers)<=90,"Wrong shared provider cardinality")
    need(len(R["context_files"])==185+len(providers)-85,"Wrong shared context cardinality")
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
       "provider_count":85,"initial_provider_count":85,"provider_basis":C["provider_basis"],
       "basis_ready":D.BASIS_READY,"restored_accepted_objects":copied,
       "runtime_records":B["runtime_records"],"context_files":snapshot_files(source_paths+provider_paths),
       "source_paths":source_paths,"promoted":[],"native_actions":0,"provider_builds":0,"provider_replays":0,
       "original_pure_tests":{"status":"HISTORICAL_BASIS_ONLY_NOT_RERUN",
           "basis_ready":D.BASIS_READY,"historical_records":B["original_pure_tests"],
           "target_test_or_proof_credit":False}}
    verify_shared(R,providers)
    raw=D.encoded(R);D.new(CONTEXT/"QUEUE_READY.json",raw,0o444)
    return {"status":R["status"],"ready":pin(raw),"ready_path":str(CONTEXT/"QUEUE_READY.json"),
            "provider_count":85,"context_files":185,"targets":5,"native_actions":0}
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
         R["selection"]==C["selection"]["pin"] and R["provider_count"]==85 and R["promoted"]==[],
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
                    obj.report["fixed_queue_context"]={"initial_provider_count":85,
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
