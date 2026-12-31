#!/usr/bin/env python3
"""Disabled exact clock2 context:26 copied original providers and unchanged four native gates."""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import subprocess
import sys
import time
import traceback
import types
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
BASIS_ROOT = Path("/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2")
SELECTED = {"9187de":{"module":"P196.Direct196Overflow.ActualPrefixFromTwo","source":"9187de358d85e89f094769be886f58a236f07169","plan":"d10be6b501b9db0cca6b39ad00774753a3fc41cb","context":"/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/9187de"}}
PROVIDER_IMPORTS = {"P196.Agent104P620Witness.PrefixCertificate":["Std"],"P196.Agent104P620Witness.PrefixInverse":["Std"],"P196.Agent104P620Witness.LongRowsBase":["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse"],"P196.Agent104P620Witness.FastInverse":["P196.Agent104P620Witness.PrefixInverse"],"P196.Agent104P620Witness.FastRowsBase":["P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.FastInverse"],"P196.Agent117P2641.Agent124FastPred":["P196.Agent104P620Witness.FastRowsBase"],"P196.Foundations.LychrelDigitSums":["Std"],"P196.Agent104P620Witness.ActualPrefix":["P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.PrefixInverse"],"P196.Agent104P620Witness.PalindromeBridge":["P196.Foundations.LychrelDigitSums"],"P196.Agent104P620Witness.ShortBoundary":["P196.Foundations.LychrelDigitSums"],"P196.Agent104P620Witness.Agent124PrefixK":["P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.FastRowsBase","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ShortBoundary"],"P196.Agent117P2641.Agent124PrefixR":["P196.Agent104P620Witness.Agent124PrefixK"],"P196.Agent117P2641.Agent124CodeCert":["P196.Agent117P2641.Agent124FastPred","P196.Agent117P2641.Agent124PrefixR"],"P196.Agent124ForwardInvariant.A124W3Data000":["P196.Agent117P2641.Agent124CodeCert"],"P196.Agent124ForwardInvariant.A124W3Data001":["P196.Agent117P2641.Agent124CodeCert"],"P196.Agent124ForwardInvariant.A124W3Tree":["P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001"],"P196.Agent117P2641.Agent124LeadOne":["P196.Agent117P2641.Agent124PrefixR"],"P196.Agent117P2641.Agent124PrefixL":["P196.Agent117P2641.Agent124LeadOne"],"P196.Agent124ForwardInvariant.Agent124Forward":["P196.Agent117P2641.Agent124PrefixL","P196.Agent117P2641.Agent124CodeCert"],"P196.Agent124ForwardInvariant.A124W3Fwd000":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Fwd001":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Fwd002":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Fwd003":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Branch":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Final":["P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Branch"],"P196.Direct196Overflow.ForwardPrefix":["P196.Agent124ForwardInvariant.A124W3Final"]}
PROVIDER_MODULES = tuple(PROVIDER_IMPORTS)
PROVIDER_COUNT = 26
CONTEXT_FILE_COUNT = 55
NODE_COUNT = 27
PROJECT_IMPORT_EDGES = 42
QUERY_NAMES = ["Direct196Overflow.ActualPrefixFromTwo.second_prefix_member","Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two"]
QUERY_EVENT_COUNTS = [2,4,2]
PUBLIC_THEOREM_COUNT = 2
PREDICATE_COUNT = 0
LITERAL_COUNT = 2
TARGET_IMPORTS = ["P196.Direct196Overflow.ForwardPrefix"]
PRECEDING6E41_SOURCE = "6e41de9087d5230af6a14d3e708322ef6a578664"
PRECEDING6E41_MODULE = "P196.Direct196Overflow.BSavedSevenPathEighthObstructions"
STAGES = ["compile","default_replay","imported_axiom_audit","full_literal_audit"]
CONSUMPTION = Path("/workspace/scratch/5c8c105226cc/local_first_entry_consumption")
CURRENT = {"consumed":"55042b614aa8fa91eb1ebc89669c9fefc7cfdc19"}
BASIS_READY = {"bytes":703246,"sha256":"e45dffa0eefd3334af9c0e9622fb968dfb1ec7d6e36929d17a6b7607581dfc7c","git_blob":"ef8a38a5923cbdf99f0c6e28132d925fdfc2c760"}
ORIGINAL_RUNNER = {"bytes":105930,"sha256":"cf24dd0889a37525c73a1be5b8bb2daa48a96549eeadbc571b4cccd49c27a190","git_blob":"a0c243df19181b5181d8979930b752c1b494b375"}
PRECEDING_CONSUMPTION_PIN = {"bytes":1851,"sha256":"7618eb2c2f114bfc23d9dafd1dbe7b0e1deea54579cf969a8a5a04d6e2fd81e8","git_blob":"fc5fde69f58af06009d2f50bc2abb95c32cdd3ff"}
PRECEDING_COMPLETION_PIN = {"bytes":666,"sha256":"c42ac6203a0f0a7c442db5e46106869945185edf84a29f76e26dafa509f7cfad","git_blob":"a62cb04d6d58f03c110671ac625b60f1da06e8cd"}
PRECEDING6F47_SOURCE = "6f47e9ca23a8d82a120f1a34b7ededd04edccbae"
FAILED6E_CONSUMPTION_PIN = {"bytes":1914,"sha256":"177c18e4fac500f3d4bb8b863d18c1ef4776caa37b5097876573613dd58d4e7d","git_blob":"c79056ec9e7c98592ac908d3dcb88ea54fc73345"}
FAILED6E_COMPLETION_PIN = {"bytes":744,"sha256":"e4a008e956b8fcf55af6563cb1096c171103b9e31bc04b1a01e135b0081e3740","git_blob":"83e064846ca8756edf4f6aa0c9ba577f301ebb15"}
PRECEDING156_SOURCE = "156b1b1eca8879964c9964a6e921490b6cd66a2a"
PRECEDING156_MODULE = "P196.Direct196Overflow.ActualPrefixFromTwo"
FAILED156_CONSUMPTION_PIN = {"bytes":1886,"sha256":"b1070cd5ece121a847e201ca58239b1fe2a7263adefe564d28c36e315a7b1f20","git_blob":"3cdf6ee176c6e217b18daadde6b87895da20593d"}
FAILED156_COMPLETION_PIN = {"bytes":731,"sha256":"a857526f035c7845ff01ea792aeb64fc245249b1e5a86345aeb670407f4d980b","git_blob":"daed8c1e75266b0e64981fc70f0d639ed4e30603"}
PRECEDING24C_SOURCE = "24c2d96d2f94ab7010a120ce8f84b99c00ba695d"
PRECEDING24C_MODULE = "P196.Direct196Overflow.EighthBoundaryLift"
PRECEDING24C_CONSUMPTION_PIN = {"bytes":1900,"sha256":"56658eef60c74d802922eaad25a27980411f70f0da73af01b99467563982972f","git_blob":"8e6df6c9bf5e656ed4f4447bfc8ffffc67ba9110"}
PRECEDING24C_COMPLETION_PIN = {"bytes":646,"sha256":"38fa038f3bf2c3598f15fd30183cd8c32e35e757a7564b31391b6f4c95382a21","git_blob":"c0807c7e844f385a7bc72b70d31f0230dd4893d3"}
ENTRY_READY_PIN = None
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":600,"wall_seconds":600,"stack_bytes":67108864,
          "output_file_bytes":67108864,"tooling_file_bytes":536870912,"cpu_count":1}


class LocalError(RuntimeError):
    pass
def need(ok,message):
    if not ok: raise LocalError(message)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def exact(path,expected=None):
    path=Path(path); before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and not path.is_symlink(),"Missing regular input: "+str(path))
    h=hashlib.sha256(); g=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0"); n=0
    with path.open("rb") as stream:
        for b in iter(lambda:stream.read(1048576),b""): n+=len(b);h.update(b);g.update(b)
    after=path.lstat()
    need((before.st_size,before.st_mtime_ns,before.st_ino)==(after.st_size,after.st_mtime_ns,after.st_ino),
         "Input changed during read")
    got={"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    if expected is not None:
        need(got=={k:expected[k] for k in got},"Exact input differs: "+str(path))
        if "permissions" in expected:
            need(stat.S_IMODE(after.st_mode)==expected["permissions"],"Input mode differs")
    return {**got,"permissions":stat.S_IMODE(after.st_mode)}
def safe(root,relative):
    p=PurePosixPath(relative)
    need(not p.is_absolute() and p.parts and all(x not in ("",".","..") for x in p.parts),"Unsafe path")
    q=Path(root)
    for part in p.parts:
        q=q/part;need(not q.is_symlink(),"Symlink path")
    return q
def unique(raw):
    def hook(items):
        out={}
        for k,v in items:
            need(k not in out,"Duplicate JSON key");out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=hook)
def read(path): return unique(Path(path).read_bytes())
def encoded(value): return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
def new(path,raw,mode=0o644):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream: stream.write(raw);stream.flush();os.fsync(stream.fileno())
    path.chmod(mode)
def selection(name):
    need(name in SELECTED,"Unselected target");return SELECTED[name]
def unconsumed(target,ids,registry):
    need(target["source"] not in ids,"Selected source is consumed")
    for r in registry:
        need(r.get("module")!=target["module"] and r.get("source",{}).get("git_blob")!=target["source"],
             "Selected module/source is accepted")
def consume_once(directory,target,record):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    need(directory.resolve()==directory.absolute(),"Symlink consumption directory")
    destination=directory/(target["source"]+".json");raw=encoded(record)
    new(destination,raw,0o444)
    fd=os.open(directory,os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)
    return destination,pin(raw)

def configuration(name,expected_sha):
    T=selection(name);path=ROOT/"CONFIG.local.json";raw=path.read_bytes()
    need(hashlib.sha256(raw).hexdigest()==expected_sha,"Unreviewed clock-two configuration")
    C=unique(raw)
    need(C["schema"]=="p196.root972.clock-two-singleton.v1" and C["target"]==name and
         C["owner"]=="Root972" and C["status"]=="ROOT_FROZEN_CLOCK_TWO_SINGLETON" and
         C["execution_authorized"] is True and C["context"]==T["context"] and
         C["control_root"]==str(ROOT),"Wrong exact clock-two context")
    need(ROOT==Path("/workspace/scratch/5c8c105226cc/clock_two_firstentry_"+name+"_v1") and
         C["consumption_root"]==str(CONSUMPTION),"Wrong clock-two control or consumption root")
    need(C["limits"]==LIMITS and C["runner_budget_seconds"]==750 and
         C["finalization_reserve_seconds"]==30 and C["automatic_target_iteration"] is False,
         "Changed clock-two resource/selection policy")
    exact(__file__,C["adapter_pin"])
    need(C["basis_ready"]["path"]==str(BASIS_ROOT/"contexts/646137/READY.json") and
         C["basis_ready"]["pin"]==BASIS_READY,"Wrong original prepared basis")
    exact(C["basis_ready"]["path"],BASIS_READY)
    need(C["original_runner"]["path"]==str(BASIS_ROOT/"original/a0/HOSTED_RUNNER.py") and
         C["original_runner"]["pin"]==ORIGINAL_RUNNER,"Wrong original execution support")
    need(C["toolchain"]=="/workspace/scratch/5c8c105226cc/fresh_restore/runtime/lean-4.19.0-linux" and
         C["checker_root"]=="/workspace/scratch/5c8c105226cc/fresh_restore/runtime/checker_git",
         "Runtime locations changed")
    repair_files(C)
    return C,pin(raw)

def repair_files(C):
    need(set(C["inputs"])=={"source","imported_axiom","audit","plan","target","source_peer"},
         "Incomplete exact clock-two inputs")
    for d in C["inputs"].values():exact(safe(ROOT,d["path"]),d["pin"])
    exact(C["original_runner"]["path"],ORIGINAL_RUNNER)
    d=C["provider_finalizer"]
    need(d["path"]=="controls/finalize_twenty_six.py" and
         d["pin"]["git_blob"]=="015d3f75eb3299c789fad44802961b0dae3c783c",
         "Unreviewed count26 finalizer")
    exact(safe(ROOT,d["path"]),d["pin"])
    exact(safe(ROOT,C["fresh_authority"]["path"]),C["fresh_authority"]["pin"])

def clock_two_inputs(C,name):
    T=selection(name);ds=C["inputs"]
    P=read(safe(ROOT,ds["plan"]["path"]));spec=read(safe(ROOT,ds["target"]["path"]))
    peer=read(safe(ROOT,ds["source_peer"]["path"]))
    need(ds["plan"]["pin"]["git_blob"]==T["plan"] and P["provider_count"]==PROVIDER_COUNT and
         P["pending_provider_count"]==0 and P["target_count"]==1 and
         P["node_count"]==NODE_COUNT and P["project_import_edges"]==PROJECT_IMPORT_EDGES and
         set(P["providers"])==set(PROVIDER_MODULES),
         "Wrong minimal clock-two closure")
    p=P["targets"][0]
    need(p["module"]==T["module"] and p["source"]["git_blob"]==T["source"] and
         p["source"]==ds["source"]["pin"] and p["audit"]==ds["audit"]["pin"] and
         p["imported_audit"]==ds["imported_axiom"]["pin"] and
         spec["module"]==T["module"] and spec["source_git_sha1"]==T["source"] and
         spec["source_plan_git_sha1"]==T["plan"],"Scalar source tuple changed")
    need(peer["source"]==p["source"] and peer["plan"]==ds["plan"]["pin"] and
         peer["review"]=="INDEPENDENT_SOURCE_API_REVIEW_CLOSED" and peer["failures"]==0 and
         spec["source_review_packet"]==ds["source_peer"]["pin"]["git_blob"],
         "Wrong existing distinct source peer")
    need(spec["required_leaf_stage_order"]==STAGES and spec["required_leaf_stage_count"]==4 and
         spec["enabled"] is False and spec["public_theorem_declarations"]==PUBLIC_THEOREM_COUNT and
         spec["predicate_declarations"]==PREDICATE_COUNT and spec["literal_declarations"]==LITERAL_COUNT,
         "Changed public clock-two surface")
    need(p["theorem_endpoints"]==QUERY_NAMES and p["definition_endpoints"]==[] and
         p["full_theorem_count"]==PUBLIC_THEOREM_COUNT and p["predicate_bodies"]==PREDICATE_COUNT,
         "Wrong exact clock2 public endpoints")
    namespace=QUERY_NAMES[0].rsplit(".",1)[0]
    source_raw={}
    for kind in ("source","imported_axiom","audit"):
        raw=safe(ROOT,ds[kind]["path"]).read_bytes();text=raw.decode("utf-8")
        source_raw[kind]=raw
        need(pin(raw)==ds[kind]["pin"] and
             spec[kind+"_git_sha1"]==ds[kind]["pin"]["git_blob"] and
             spec[kind+"_pin"]==[len(raw),hashlib.sha256(raw).hexdigest()],
             "Scalar source/audit pin mismatch")
        commands=[line for line in text.splitlines() if line.lstrip().startswith("#")]
        need(commands==spec[kind+"_commands"] and
             re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",text)==spec[kind+"_imports"],
             "Changed literal clock-two commands/imports")
        expected=[]
        for line in commands:
            match=re.fullmatch(r"#(check|print axioms) ([A-Za-z0-9_.]+)",line)
            need(match is not None,"Unsupported clock-two query command")
            short=match.group(2);full=short if "." in short else namespace+"."+short
            need(full in QUERY_NAMES,"Query outside literal reviewed public interface")
            expected.append(["check" if match.group(1)=="check" else "axioms",full])
        need(expected==spec[kind+"_queries"],"Ordered clock-two query events differ")
        if kind=="audit":
            need(len(re.findall(r"(?m)^example\b",text))==LITERAL_COUNT,"Wrong full literal declaration count")
    need([len(spec[k+"_queries"]) for k in ("source","imported_axiom","audit")]==QUERY_EVENT_COUNTS,
         "Scalar imported #check events omitted")
    need(spec["source_imports"]==TARGET_IMPORTS and
         spec["audit_imports"]==spec["imported_axiom_imports"]==[T["module"]],
         "Wrong clock-two project imports")
    B=read(C["basis_ready"]["path"])
    need(B["status"]=="PASS_PURE_PREPARATION_UNENTERED" and B["provider_count"]==125 and
         len(B["runtime_records"])==1497,"Wrong original preparation metadata")
    basis={};providers={}
    for module in PROVIDER_MODULES:
        found=[r for r in B["restored_accepted_objects"] if r["module"]==module]
        need(len(found)==1,"Missing unique original provider")
        row=found[0];provider=P["providers"][module]
        need(provider["module"]==module and provider["imports"]==PROVIDER_IMPORTS[module] and
             provider["source"]["git_blob"]==row["source_git_blob"] and
             provider["source"]["bytes"]==row["source_identity"]["bytes"] and
             provider["source"]["sha256"]==row["source_identity"]["sha256"] and
             provider["object"]["git_blob"]==row["object_git_blob"] and
             provider["object"]["bytes"]==row["bytes"] and
             provider["object"]["sha256"]==row["sha256"] and
             row["provider_compilation_or_replay"] is False,
             "Wrong original clock-two authority")
        expected_source=BASIS_ROOT/"contexts/646137/work/source"/(module.replace(".","/")+".lean")
        expected_object=BASIS_ROOT/"contexts/646137/work/objects"/(module.replace(".","/")+".olean")
        need(row["source_path"]==str(expected_source) and row["object_path"]==str(expected_object),
             "Original provider locations differ")
        exact(row["source_path"],{**provider["source"],"permissions":0o444})
        exact(row["object_path"],{**provider["object"],"permissions":0o444})
        basis[module]=row
        providers[module]={"module":module,"raw_source":provider["source"],
                           "raw_object":provider["object"],"original_authority":provider["authority"]}
    expected_basis={"schema":"p196.clock-two-copied-provider-basis.v1",
                    "ready":BASIS_READY,"runtime_records":1497,
                    "providers":{m:{kind:{k:P["providers"][m][kind][k]
                        for k in ("bytes","sha256","git_blob")} for kind in ("source","object")}
                        for m in PROVIDER_MODULES}}
    need(C["provider_basis"]==expected_basis,"Wrong exact copied clock-two basis")
    S=importlib.util.spec_from_file_location("original_clock_two_support_"+name,C["original_runner"]["path"])
    O=importlib.util.module_from_spec(S);S.loader.exec_module(O)
    need(O.LIMITS==LIMITS and O.RUNNER_BUDGET_NS==750*10**9 and O.FINAL_RESERVE_NS==30*10**9,
         "Original execution policy differs")
    O.TARGETS=[spec]
    FS=importlib.util.spec_from_file_location("clock_two_count_twenty_six_finalizer",safe(ROOT,C["provider_finalizer"]["path"]))
    Q=importlib.util.module_from_spec(FS);FS.loader.exec_module(Q)
    need(Q.finalize_twenty_six.__code__.co_freevars==(),"Unexpected finalizer closure")
    # Compatibility hook name stays literal so the original LocalRun class is unchanged.
    O.LOCAL_FINALIZE_125=types.FunctionType(Q.finalize_twenty_six.__code__,O.__dict__,"finalize_twenty_six")
    return T,P,spec,source_raw,B,basis,providers,O

def consumed_receipt_source(record,expected):
    need(isinstance(record,dict),"Malformed original guard receipt")
    carriers=[]
    if "source" in record: carriers.append(record["source"])
    if "target" in record:
        need(isinstance(record["target"],dict),"Malformed original guard target")
        if "source" in record["target"]: carriers.append(record["target"]["source"])
    need(bool(carriers),"Missing original guard source carrier")
    ids=[value.get("git_blob") if isinstance(value,dict) else value for value in carriers]
    need(all(isinstance(value,str) and re.fullmatch(r"[0-9a-f]{40}",value) for value in ids),
         "Malformed original guard source identity")
    need(all(value==expected for value in ids),"Conflicting original guard source identity")
    return ids[0]
def authority(C,target,providers):
    descriptor=C["fresh_authority"];path=safe(ROOT,descriptor["path"])
    exact(path,descriptor["pin"]);F=read(path)
    need(F["schema"]=="p196.root972.current-native-source-guard.v2" and
         F["status"]=="ROOT_FROZEN_ONE_NATIVE_ENTRY" and F["execution_authorized"] is True,
         "Fresh authority is unselected or incomplete")
    need(F["owner"]=="Root972" and F["target"]==target["source"] and
         F["module"]==target["module"] and F["automatic_reentry_allowed"] is False and
         F["canonical_registry_writes"]==0 and F["provider_executions"]==0,
         "Wrong fresh singleton authority")
    need(F["root_reserved_sources"]==["646137d668645465989a23a11863737669216e09",
                                      "41e3348add1a9bfc76ee81b444dab6dc41980c83",
                                      "e3b1eaa675271054d8ec5cc2267959442d1d729c",
                                      "07fe175e1c23c31e462bb0ce0f2957c6e919525c",
                                      "6e41de9087d5230af6a14d3e708322ef6a578664",
                                      "6f47e9ca23a8d82a120f1a34b7ededd04edccbae",
                                      "156b1b1eca8879964c9964a6e921490b6cd66a2a",
                                      "24c2d96d2f94ab7010a120ce8f84b99c00ba695d",
                                      "9187de358d85e89f094769be886f58a236f07169"] and
         F["target"] in F["root_reserved_sources"],"Root972 ownership differs")
    need(F["provider_basis"]==C["provider_basis"],"Fresh guard uses another original provider basis")
    def document(d):
        q=safe(ROOT,d["path"]);exact(q,d["pin"]);return read(q)
    inputs=F["inputs"]
    need(set(inputs)=={"registry","global_consumption","local_overlay","reservation","owner_snapshot","historical_selection"},
         "Incomplete current authority inputs")
    reservation_path=safe(ROOT,inputs["reservation"]["path"])
    exact(reservation_path,inputs["reservation"]["pin"])
    need(inputs["reservation"]["pin"]["git_blob"]=="ec7522f63009a4a92189063cea8c507259baabe8",
         "Historical two-target reservation changed")
    need(F["context_allocation"]=={"owner":"Root972","source":target["source"],
                                  "module":target["module"],"context":C["context"]},
         "Missing fresh exact repaired saved-seven allocation")
    registry=document(inputs["registry"]);global_consumed=document(inputs["global_consumption"])
    local=document(inputs["local_overlay"]);owner=document(inputs["owner_snapshot"])
    global_ids=global_consumed["consumed_source_ids"]
    need(len(registry)==F["registry_count"] and len({r["module"] for r in registry})==len(registry) and
         len(global_ids)==len(set(global_ids))==global_consumed["count"]==F["global_consumed_count"] and
         global_consumed["automatic_reentry_allowed"] is False,"Wrong current canonical snapshot")
    need(inputs["local_overlay"]["pin"]["git_blob"]==CURRENT["consumed"],
         "Original local outcomes changed")
    local_ids={r["source"] for r in local["local_actual_entries"]}
    need(local_ids=={"bef9e986b1492d774274e3febf196b1e97e9e4a7",
                    "3c9a58a9b06971dcd8228fa4a5c798704f44dbde",
                    "5a810e0f284330b9b08299990785dd83349735ea",
                    "e1b0000cbe677da2b3cf47d6563ce20d5a7b899b",
                    "d7906c60f590e3eb9247b76359cfa139627065ed",
                    "f894740007f227d4f45507d8b9ca9620a8dc8d90",
                    "c72dc4a1317d498e92f56ef2c9d38afb3dba59ae",
                    "825cab035cbdd7334df26f53b1114b67c90806dc"} and
         len(local["local_actual_entries"])==8 and local["automatic_reentry_allowed"] is False,
         "Wrong eight authentic local outcomes")
    need(owner["id"]==8252230896 and owner["updated_at"]==F["owner_snapshot_updated_at"] and
         "ef8a38a5923cbdf99f0c6e28132d925fdfc2c760" in owner["body"] and
         "Root972" in owner["body"] and "did not enter646137 or41e334" in owner["body"],
         "Missing actual owner preparation handoff")
    legacy=document(inputs["historical_selection"])
    need(legacy["schema"]=="P196_NATIVE62_EXACT_SOURCE_SELECTION_V1" and
         len(legacy["subjects"])==71 and
         local["active_native62_selection"]==inputs["historical_selection"]["pin"],
         "Original historical selection identity differs")
    additions=set(local["external_native64_additions"])
    need(additions=={"55c1c4ec26ac5132f59f92802de7f4d65ae7df4a",
                     "22aa7f13f75f2542a229fad7c89746ea63ddc647"},
         "Original historical two-source additions differ")
    legacy_ids={r["source"]["git_blob"] for r in legacy["subjects"]}|additions
    need(len(legacy_ids)==73 and F["historical_excluded_source_ids"]==sorted(legacy_ids),
         "Historical nonduplication exclusions differ")
    guards=F["guards"]
    need([g["label"] for g in guards]==["Guard"+str(i) for i in range(1,10)],
         "Incomplete Guard1-9 scope")
    guard_consumed=set();guard_reserved=set(legacy_ids);scope_records=[]
    for g in guards:
        need(g["status"]=="SEALED_EXACT_SOURCE_SCOPE","Unsealed native guard scope")
        A=document(g["authority"]);S=document(g["selection"])
        selected=set(A["source_ids"])|set(A.get("dependency_cache_source_ids",[]))
        need(selected==set(g["source_ids"]) and len(g["source_ids"])==len(selected),
             "Guard source IDs differ")
        need(all(isinstance(s,str) and re.fullmatch(r"[0-9a-f]{40}",s) for s in selected),
             "Malformed guard source identity")
        selection_text=json.dumps(S,sort_keys=True)
        need(all(s in selection_text for s in selected),"Guard source missing from exact selection")
        taken=set()
        for receipt in g["consumed_receipts"]:
            R=document(receipt)
            source_id=consumed_receipt_source(R,receipt["source"])
            need(source_id==receipt["source"] and source_id in selected and
                 R["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                 R.get("reentry_allowed",R.get("automatic_reentry_allowed")) is False,
                 "Wrong original guard consumption receipt")
            taken.add(source_id)
        need(taken==set(g["consumed_source_ids"]),"Guard consumed extraction differs")
        need(set(g["reserved_source_ids"])==selected-taken,
             "Guard conservative reservation extraction differs")
        guard_consumed|=taken;guard_reserved|=selected
        scope_records.append({"label":g["label"],"authority":g["authority"]["pin"],
                              "selection":g["selection"]["pin"],
                              "consumed":sorted(taken),"selected":sorted(selected)})
    extra_ids=set()
    need(len(F["post_basis_entries"])==5 and
         F["post_basis_entries"][0]["pin"]==PRECEDING_CONSUMPTION_PIN and
         F["post_basis_entries"][1]["source"]==PRECEDING6E41_SOURCE and
         F["post_basis_entries"][2]["source"]==PRECEDING6F47_SOURCE and
         F["post_basis_entries"][3]["source"]==PRECEDING156_SOURCE and
         F["post_basis_entries"][4]["source"]==PRECEDING24C_SOURCE,
         "Missing exact original646, failed6e41, repaired6f47, failed156b1b and accepted24c2 consumptions")
    for d in F["post_basis_entries"]:
        E=document(d);sid=E["source"]
        need(E["schema"]=="p196.root972.local-source-entry.v1" and
             E["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             E["automatic_reentry_allowed"] is False and sid in F["root_reserved_sources"] and
             sid==d["source"] and E["module"]==d["module"],
             "Wrong additional original local source-consumption receipt")
        extra_ids.add(sid)
    need(len(extra_ids)==len(F["post_basis_entries"]),"Duplicate additional consumed source")
    ids=set(global_ids)|local_ids|guard_consumed|extra_ids
    reserved=guard_reserved-ids
    need(F["consumed_source_ids"]==sorted(ids) and F["consumed_count"]==len(ids) and
         F["reserved_source_ids"]==sorted(reserved),"Fresh consumption/reservation union differs")
    unconsumed(target,ids,registry)
    need(target["source"] not in guard_reserved,"Selected source is externally reserved")
    modules={r["module"] for r in registry}
    source_ids={r["source"].get("git_blob") for r in registry};source_sha={r["source"].get("sha256") for r in registry}
    object_ids={r["object"].get("git_blob") for r in registry};object_sha={r["object"].get("sha256") for r in registry}
    for r in providers.values():
        need(r["module"] not in modules and r["raw_source"]["git_blob"] not in source_ids and
             r["raw_source"]["sha256"] not in source_sha and r["raw_object"]["git_blob"] not in object_ids and
             r["raw_object"]["sha256"] not in object_sha,"Unexpected current provider overlap")
    exact(C["basis_ready"]["path"],BASIS_READY)
    need(C["preceding_run"]["run_id"]==52973677783 and
         C["preceding_run"]["job_id"]==164015545146 and
         C["preceding_run"]["source"]=="646137d668645465989a23a11863737669216e09" and
         C["preceding_run"]["terminal_status"]=="SUCCESS" and
         C["preceding_run"]["source_entry_status"]=="ENTERED",
         "Missing truthful repaired646 terminal observation")
    evidence=C["preceding_run_evidence"]
    need(len(evidence)==2 and {d["role"] for d in evidence}==
         {"SOURCE_CONSUMPTION","COMPLETION"},"Incomplete exact preceding terminal receipts")
    prior={d["role"]:(d,document(d)) for d in evidence}
    ed,entry=prior["SOURCE_CONSUMPTION"];cd,completion=prior["COMPLETION"]
    need(ed["pin"]==PRECEDING_CONSUMPTION_PIN and cd["pin"]==PRECEDING_COMPLETION_PIN and
         ed["pin"]==F["post_basis_entries"][0]["pin"] and
         entry["source"]==completion["source"]==C["preceding_run"]["source"] and
         entry["module"]==completion["module"] and
         completion["source_consumption"]==PRECEDING_CONSUMPTION_PIN and
         completion["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and completion["accepted"] is True and
         completion["actual_stages"]==completion["started_stages"]==4 and
         completion["not_run_stages"]==[] and completion["provider_executions"]==0 and
         entry["source"] in ids,
         "Preceding native outcome or source consumption differs")
    next_prior=C["preceding6e41"]
    need(next_prior["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         next_prior["source"]==PRECEDING6E41_SOURCE and next_prior["module"]==PRECEDING6E41_MODULE and
         next_prior["run_id"]==52980839489 and next_prior["job_id"]==164039334239 and
         next_prior["consumption"]["pin"]==FAILED6E_CONSUMPTION_PIN and
         next_prior["completion"]["pin"]==FAILED6E_COMPLETION_PIN,
         "Root-owned6e41 outcome is not yet bound")
    prior_entry=document(next_prior["consumption"]);prior_done=document(next_prior["completion"])
    need(next_prior["consumption"]["pin"]==F["post_basis_entries"][1]["pin"] and
         prior_entry["source"]==prior_done["source"]==PRECEDING6E41_SOURCE and
         prior_entry["module"]==prior_done["module"]==PRECEDING6E41_MODULE and
         prior_entry["schema"]=="p196.root972.local-source-entry.v1" and
         prior_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         prior_entry["automatic_reentry_allowed"] is False and
         prior_done["source_consumption"]==next_prior["consumption"]["pin"] and
         prior_done["status"] in {"PASS_LOCAL_ALL_FOUR_GATES","FAILED_OR_INCOMPLETE_PRESERVED"} and
         isinstance(prior_done["accepted"],bool) and prior_done["provider_executions"]==0 and
         PRECEDING6E41_SOURCE in ids,
         "Measured6e41 source accounting differs")
    if prior_done["accepted"]:
        need(prior_done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
             prior_done["actual_stages"]==prior_done["started_stages"]==4 and
             prior_done["not_run_stages"]==[],"Incomplete claimed6e41 four-gate outcome")
    repaired_prior=C["preceding6f47"]
    need(repaired_prior["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         repaired_prior["source"]==PRECEDING6F47_SOURCE and repaired_prior["module"]==PRECEDING6E41_MODULE and
         isinstance(repaired_prior["run_id"],int) and repaired_prior["run_id"]>0 and
         isinstance(repaired_prior["job_id"],int) and repaired_prior["job_id"]>0,
         "Root-owned repaired6f47 outcome is not yet bound")
    repaired_entry=document(repaired_prior["consumption"]);repaired_done=document(repaired_prior["completion"])
    need(repaired_prior["consumption"]["pin"]==F["post_basis_entries"][2]["pin"] and
         repaired_entry["source"]==repaired_done["source"]==PRECEDING6F47_SOURCE and
         repaired_entry["module"]==repaired_done["module"]==PRECEDING6E41_MODULE and
         repaired_entry["schema"]=="p196.root972.local-source-entry.v1" and
         repaired_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         repaired_entry["automatic_reentry_allowed"] is False and
         repaired_done["source_consumption"]==repaired_prior["consumption"]["pin"] and
         repaired_done["status"] in {"PASS_LOCAL_ALL_FOUR_GATES","FAILED_OR_INCOMPLETE_PRESERVED"} and
         isinstance(repaired_done["accepted"],bool) and repaired_done["provider_executions"]==0 and
         PRECEDING6F47_SOURCE in ids,
         "Measured repaired6f47 source accounting differs")
    if repaired_done["accepted"]:
        need(repaired_done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
             repaired_done["actual_stages"]==repaired_done["started_stages"]==4 and
             repaired_done["not_run_stages"]==[],"Incomplete claimed repaired6f47 four-gate outcome")
    failed_clock=C["preceding156b1b"]
    need(failed_clock["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         failed_clock["source"]==PRECEDING156_SOURCE and failed_clock["module"]==PRECEDING156_MODULE and
         failed_clock["run_id"]==52989749420 and failed_clock["job_id"]==164069069045 and
         failed_clock["consumption"]["pin"]==FAILED156_CONSUMPTION_PIN and
         failed_clock["completion"]["pin"]==FAILED156_COMPLETION_PIN,
         "Exact failed156b1b outcome is not bound")
    failed_entry=document(failed_clock["consumption"]);failed_done=document(failed_clock["completion"])
    need(F["post_basis_entries"][3]["pin"]==FAILED156_CONSUMPTION_PIN and
         failed_entry["source"]==failed_done["source"]==PRECEDING156_SOURCE and
         failed_entry["module"]==failed_done["module"]==PRECEDING156_MODULE and
         failed_entry["schema"]=="p196.root972.local-source-entry.v1" and
         failed_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         failed_entry["automatic_reentry_allowed"] is False and
         failed_done["source_consumption"]==FAILED156_CONSUMPTION_PIN and
         failed_done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
         failed_done["accepted"] is False and
         failed_done["actual_stages"]==failed_done["started_stages"]==1 and
         failed_done["not_run_stages"]==STAGES[1:] and
         failed_done["provider_executions"]==0 and PRECEDING156_SOURCE in ids,
         "Measured failed156b1b source accounting differs")
    lift_prior=C["preceding24c2"]
    need(lift_prior["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         lift_prior["source"]==PRECEDING24C_SOURCE and lift_prior["module"]==PRECEDING24C_MODULE and
         lift_prior["run_id"]==52990395298 and lift_prior["job_id"]==164071227975 and
         lift_prior["consumption"]["pin"]==PRECEDING24C_CONSUMPTION_PIN and
         lift_prior["completion"]["pin"]==PRECEDING24C_COMPLETION_PIN,
         "Exact accepted24c2 outcome is not bound")
    lift_entry=document(lift_prior["consumption"]);lift_done=document(lift_prior["completion"])
    need(F["post_basis_entries"][4]["pin"]==PRECEDING24C_CONSUMPTION_PIN and
         lift_entry["source"]==lift_done["source"]==PRECEDING24C_SOURCE and
         lift_entry["module"]==lift_done["module"]==PRECEDING24C_MODULE and
         lift_entry["schema"]=="p196.root972.local-source-entry.v1" and
         lift_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         lift_entry["automatic_reentry_allowed"] is False and
         lift_done["source_consumption"]==PRECEDING24C_CONSUMPTION_PIN and
         lift_done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and lift_done["accepted"] is True and
         lift_done["actual_stages"]==lift_done["started_stages"]==4 and
         lift_done["not_run_stages"]==[] and lift_done["provider_executions"]==0 and
         PRECEDING24C_SOURCE in ids,"Measured accepted24c2 source accounting differs")
    if ENTRY_READY_PIN is not None:
        exact(Path(C["context"])/"READY.json",{**ENTRY_READY_PIN,"permissions":0o444})
    return {"reservation":inputs["reservation"]["pin"],"registry":inputs["registry"]["pin"],
            "consumption":descriptor["pin"],"global_consumption":inputs["global_consumption"]["pin"],
            "active_selection":descriptor["pin"],"owner_snapshot":inputs["owner_snapshot"]["pin"],
            "join":descriptor["pin"],"target_unconsumed":True,
            "scope":"PINNED_PREENTRY_SNAPSHOT_LOCAL_DURABLE_ENTRY_REVALIDATED_SEPARATELY","provider_overlap":0,
            "observed_global_counts":[len(registry),len(global_ids)],"local_consumption_union":len(ids),
            "canonical_registry_adoption_by_this_run":False,"private_task_or_ci_identity_claimed":False,
            "external_original_outcomes":"EXACT_ORIGINAL_GUARD1_TO9_RECORDS_BOUND",
            "active_selection_record_role":"PINNED_GUARD1_TO9_AND_ROOT972_CLOCK_TWO_ALLOCATION",
            "externally_reserved_count":len(reserved),"canonical_global_snapshot_mutated":False,
            "guard_scopes":scope_records,"known_consumed_source_ids":sorted(ids),
            "reserved_source_ids":sorted(reserved),"original_local_overlay":inputs["local_overlay"]["pin"],
            "retained_historical_exclusions":inputs["historical_selection"]["pin"],
            "post_basis_consumed_source_ids":sorted(extra_ids),
            "preceding_run_observation":C["preceding_run"],
            "consumption_scope":"KNOWN_ACTUAL_CONSUMPTION_PLUS_CONSERVATIVE_SELECTED_EXCLUSIONS"}

def prepare(C,CP,name):
    T,P,spec,raws,B,basis,providers,O=clock_two_inputs(C,name)
    A=authority(C,T,providers);W=Path(C["context"])
    need(W==Path(T["context"]) and not W.exists(),"Clock-two context already exists")
    need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Clock-two source already entered")
    for r in B["runtime_records"]:exact(r["path"],r)
    W.mkdir(parents=True,exist_ok=False);work=W/"work";evidence=W/"evidence"
    evidence.mkdir();source_root=work/"source";objects=work/"objects"
    source_root.mkdir(parents=True);objects.mkdir(parents=True)
    source_paths=[]
    for kind in ("source","imported_axiom","audit"):
        dest=safe(source_root,spec[kind+"_path"]);new(dest,raws[kind],0o444)
        new(safe(evidence/"source",spec[kind+"_path"]),raws[kind],0o444)
        source_paths.append(str(dest))
    copied=[];provider_paths=[]
    for module in PROVIDER_MODULES:
        provider=P["providers"][module];row=basis[module]
        source_dest=source_root/(module.replace(".","/")+".lean")
        object_dest=objects/(module.replace(".","/")+".olean")
        new(source_dest,Path(row["source_path"]).read_bytes(),0o444)
        new(object_dest,Path(row["object_path"]).read_bytes(),0o444)
        source_identity=exact(source_dest,{**provider["source"],"permissions":0o444})
        object_identity=exact(object_dest,{**provider["object"],"permissions":0o444})
        copied.append({"module":module,"source_path":str(source_dest),"object_path":str(object_dest),
            "bytes":object_identity["bytes"],"sha256":object_identity["sha256"],"permissions":0o444,
            "source_identity":{k:source_identity[k] for k in ("bytes","sha256","permissions")},
            "source_git_blob":provider["source"]["git_blob"],
            "object_git_blob":provider["object"]["git_blob"],"provider_compilation_or_replay":False,
            "original_authority":provider["authority"],"copied_from_prepared_ready":BASIS_READY})
        provider_paths.extend([source_dest,object_dest])
    context_files=[]
    for path in sorted([Path(p) for p in source_paths]+provider_paths):
        context_files.append({"path":str(path.relative_to(W)),**exact(path)})
    need(len(context_files)==CONTEXT_FILE_COUNT,"Wrong clock-two 55-file context")
    R={"schema":"p196.root972.clock-two-preparation.v1","status":"PASS_COPY_ONLY_CLOCK_TWO_PREPARATION_UNENTERED",
       "target":name,"source":T["source"],"module":T["module"],"context":str(W),
       "config":CP,"adapter":C["adapter_pin"],"selected_target":spec,
       "provider_count":PROVIDER_COUNT,"provider_basis":C["provider_basis"],"basis_ready":BASIS_READY,
       "restored_accepted_objects":copied,"runtime_records":B["runtime_records"],
       "context_files":context_files,"source_paths":source_paths,"public_authority":A,
       "prior_accounting":{"scope":"THIS_EXACT_CLOCK_TWO_SOURCE_UNENTERED_AT_PINNED_GUARD",
           "source":T["source"],"prior_consumed_seconds":None,"all_research_seconds":None,
           "historical_remainder":"UNQUANTIFIED","preceding_run":C["preceding_run"]},
       "original_pure_tests":{"status":"HISTORICAL_BASIS_ONLY_NOT_RERUN",
           "basis_ready":BASIS_READY,"historical_records":B["original_pure_tests"],
           "target_test_or_proof_credit":False},
       "native_actions":0,"provider_builds":0,"provider_replays":0,"restoration_actions":0,
       "qualification":"Copied the 26 exact original provider source/object pairs and staged three unchanged reviewed target files; no original prepare/restore function or native process was invoked."}
    ready=encoded(R);new(W/"READY.json",ready,0o444)
    return {"target":name,"ready":pin(ready),"ready_path":str(W/"READY.json"),
            "provider_count":PROVIDER_COUNT,"context_files":CONTEXT_FILE_COUNT,"native_actions":0}

def prepared_context(C,CP,name,ready_sha):
    T,P,spec,raws,B,basis,providers,O=clock_two_inputs(C,name);W=Path(C["context"])
    raw=(W/"READY.json").read_bytes()
    need(hashlib.sha256(raw).hexdigest()==ready_sha,"Unreviewed clock-two readiness")
    R=unique(raw)
    need(R["schema"]=="p196.root972.clock-two-preparation.v1" and
         R["status"]=="PASS_COPY_ONLY_CLOCK_TWO_PREPARATION_UNENTERED" and
         R["config"]==CP and R["adapter"]==C["adapter_pin"] and
         R["target"]==name and R["source"]==T["source"] and R["module"]==T["module"] and
         R["context"]==str(W) and R["selected_target"]==spec and
         R["provider_count"]==len(providers)==PROVIDER_COUNT and
         len(R["restored_accepted_objects"])==PROVIDER_COUNT and
         R["basis_ready"]==BASIS_READY and R["provider_basis"]==C["provider_basis"],
         "Prepared clock-two tuple differs")
    need(R["runtime_records"]==B["runtime_records"] and len(R["runtime_records"])==1497 and
         len(R["context_files"])==CONTEXT_FILE_COUNT,"Changed original runtime or clock-two context scope")
    A=authority(C,T,providers)
    need(R["public_authority"]==A,"Clock-two authority changed after preparation")
    expected_paths={str(Path("work/source")/spec[k+"_path"]) for k in ("source","imported_axiom","audit")}
    expected_paths|={str(Path("work/source")/(m.replace(".","/")+".lean")) for m in PROVIDER_MODULES}
    expected_paths|={str(Path("work/objects")/(m.replace(".","/")+".olean")) for m in PROVIDER_MODULES}
    need({r["path"] for r in R["context_files"]}==expected_paths and
         len({r["path"] for r in R["context_files"]})==CONTEXT_FILE_COUNT,"Clock-two context inventory differs")
    for r in R["context_files"]:exact(safe(W,r["path"]),r)
    for r in R["runtime_records"]:exact(r["path"],r)
    for kind in ("source","imported_axiom","audit"):
        exact(safe(W/"work/source",spec[kind+"_path"]),{**C["inputs"][kind]["pin"],"permissions":0o444})
    expected_sources=[str(safe(W/"work/source",spec[k+"_path"])) for k in ("source","imported_axiom","audit")]
    need(R["source_paths"]==expected_sources,"Wrong protected clock-two source paths")
    copied_rows=R["restored_accepted_objects"]
    need([r["module"] for r in copied_rows]==list(PROVIDER_MODULES),
         "Wrong copied clock-two order or scope")
    for copied in copied_rows:
        module=copied["module"];row=basis[module];provider=P["providers"][module]
        need(copied["source_path"]==str(W/"work/source"/(module.replace(".","/")+".lean")) and
             copied["object_path"]==str(W/"work/objects"/(module.replace(".","/")+".olean")) and
             copied["source_git_blob"]==row["source_git_blob"] and
             copied["object_git_blob"]==row["object_git_blob"] and
             copied["provider_compilation_or_replay"] is False and
             copied["bytes"]==row["bytes"] and copied["sha256"]==row["sha256"] and
             copied["permissions"]==0o444 and copied["source_identity"]==row["source_identity"] and
             copied["original_authority"]==provider["authority"] and
             copied["copied_from_prepared_ready"]==BASIS_READY,
             "Wrong copied original provider")
        exact(copied["source_path"],{**provider["source"],"permissions":0o444})
        exact(copied["object_path"],{**provider["object"],"permissions":0o444})
    target=W/"work/objects"/O.module_path(T["module"],".olean")
    need(not target.exists() and not (W/"evidence/LEAN_VERIFICATION.json").exists(),
         "Clock-two context already entered")
    need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Clock-two source already entered locally")
    return T,P,spec,providers,O,W,R,raw,A


class LocalRun:
    def __init__(self,C,CP,name,R,O,providers,start_ns):
        self.config,self.config_pin,self.name=C,CP,name
        self.target,self.ready,self.support,self.providers=selection(name),R,O,providers
        self.root=Path(R["context"]);self.work=self.root/"work";self.evidence=self.root/"evidence"
        self.start_ns,self.active_pid=start_ns,None
        self.source_paths=[Path(p) for p in R["source_paths"]]
        self.provider_paths=[Path(r[k]) for r in R["restored_accepted_objects"] for k in ("source_path","object_path")]
        self.runtime_records=[{k:r[k] for k in ("path","bytes","sha256","permissions")} for r in R["runtime_records"]]
        allowed=sorted(os.sched_getaffinity(0));need(allowed,"No allowed CPU");self.cpu=allowed[0]
        self.stage=types.MethodType(O.Run.stage,self)
        self.stop_group=types.MethodType(O.Run.stop_group,self)
        self.native_environment=types.MethodType(O.Run.native_environment,self)
        self.remaining=types.MethodType(O.Run.remaining,self)
        spec=R["selected_target"]
        self.report={"schema":"p196.root972.local-four-stage-result.v1","status":"RUNNING",
            "execution_route":"ACTUAL_LOCAL_PUBLIC_RESERVATION","private_task_or_github_actions_identity_claimed":False,
            "target_order":[self.target["module"]],
            "modules":[{"module":self.target["module"],"status":"UNRUN","accepted":False,
                        "source_query_count":len(spec["source_queries"]),
                        "full_audit_query_count":len(spec["audit_queries"]),
                        "imported_axiom_query_count":len(spec["imported_axiom_queries"]),
                        "full_literal_declarations":spec["literal_declarations"]}],
            "component_verified_prefix":[],"accepted_modules":[],"canonical_pool_admission":False,
            "stages":[],"restored_accepted_objects":R["restored_accepted_objects"],
            "runtime_inputs":len(self.runtime_records),"public_authority":R["public_authority"],
            "limits":O.LIMITS,"runner_budget_seconds":750,"finalization_reserve_seconds":30,
            "allowed_cpu_list_before":allowed,"selected_cpu":self.cpu,
            "provider_mode":"COPY_ONLY_EXISTING_ACCEPTED_EXACT_BYTES","provider_reconstruction_attempts":0,
            "provider_mathematical_credit":0,"prior_accounting":R["prior_accounting"],
            "prior_consumed_seconds":None,"all_research_seconds":None,"unknown_historical_remainder":"UNQUANTIFIED",
            "runner_started_unix_ns":time.time_ns(),"source_consumption":None,
            "original_pure_tests":R["original_pure_tests"],"required_stages":STAGES}
    def save(self):
        rows=self.report["stages"]
        self.report["controlled_subprocesses_started"]=sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"]=sum(bool(r.get("started")) for r in rows)
        self.report["accepted_provider_stage_reruns_started"]=0
        self.report["accepted_source_recompilations_started"]=0
        self.report["accepted_provider_replays_started"]=0
        elapsed=time.monotonic_ns()-self.start_ns
        self.report["current_runner_charge_ns"]=elapsed
        self.report["current_runner_charge_seconds"]=self.support.seconds(elapsed)
        self.report["charge_scope"]="This actual local run including revalidation; prior preparation reported separately"
        self.support.atomic_json(self.evidence/"LEAN_VERIFICATION.json",self.report)
    def check_lease(self):
        # The unchanged stage hook now checks actual local authority, not a private lease.
        authority(self.config,self.target,self.providers)
        need(self.report["source_consumption"] is not None,"No durable local entry")
        exact(self.consumption_path,self.consumption_pin)
        exact(ROOT/"CONFIG.local.json",self.config_pin)
        exact(__file__,self.config["adapter_pin"])
        repair_files(self.config)
    def execute(self):
        O=self.support
        require,fingerprint=O.require,O.fingerprint
        module_path,exact_write=O.module_path,O.exact_write
        TARGETS=O.TARGETS
        source_root,objects=self.work/"source",self.work/"objects"
        toolchain=Path(self.config["toolchain"]);lean=toolchain/"bin/lean"
        checker=Path(self.config["checker_root"])/".lake/build/bin/lean4checker"
        env=self.native_environment(toolchain,objects)
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        native_paths = [lean, checker, toolchain / "lib/lean/libleanshared.so",
                        toolchain / "lib/lean/libleanshared_1.so",
                        toolchain / "lib/lean/libInit_shared.so"]
        verified_paths = []
        for index, spec in enumerate(TARGETS):
            module = spec["module"]
            component = self.report["modules"][index]
            component["status"] = "RUNNING"
            component["stage_offset"] = len(self.report["stages"])
            target = objects / module_path(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            base = f"{index + 1:02d}_" + module
            protected = [*self.source_paths, *self.provider_paths, *native_paths, *verified_paths]
            self.save()
            try:
                self.stage(base + "_compile", "leaf", "compile",
                           [*strict, "-o", str(target), spec["source_path"]] ,
                           source_root, env, spec["source_queries"], protected)
                require(target.is_file() and not target.is_symlink(),
                        "New target compilation produced no regular object")
                pin = fingerprint(target)
                component["compiled_object"] = pin
                self.stage(base + "_default_same_object_replay", "leaf", "default_replay",
                           [str(checker), module], source_root, env,
                           protected=[*protected, target])
                require(fingerprint(target) == pin, "New object changed after default replay")
                self.stage(base + "_imported_axiom_audit", "leaf", "imported_axiom_audit",
                           [*strict, spec["imported_axiom_path"]], source_root, env,
                           spec["imported_axiom_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after imported axiom audit")
                self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit",
                           [*strict, spec["audit_path"]], source_root, env,
                           spec["audit_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after full literal audit")
                component["status"] = "FOURPASS_PENDING_FINAL_INPUT_BINDINGS"
                component["source_query_outputs"] = len(spec["source_queries"])
                component["audit_query_outputs"] = len(spec["audit_queries"])
                component["imported_axiom_query_outputs"] = len(spec["imported_axiom_queries"])
                self.report["component_verified_prefix"].append(module)
                verified_paths.append(target)
                exact_write(self.evidence / "objects" / module_path(module, ".olean"),
                            target.read_bytes(), pin["permissions"])
                self.save()
            except BaseException as error:
                component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"
                component["failure_type"], component["failure"] = type(error).__name__, str(error)
                self.save()
                raise
        self.report["status"] = "CORE_VERIFIED_PENDING_FINAL_BINDINGS"
        self.save()

    def finalize(self):
        errors=[]
        try:
            for r in self.ready["runtime_records"]:exact(r["path"],r)
            for r in self.ready["context_files"]:exact(safe(self.root,r["path"]),r)
            authority(self.config,self.target,self.providers)
            exact(__file__,self.config["adapter_pin"]);exact(ROOT/"CONFIG.local.json",self.config_pin)
            exact(self.consumption_path,self.consumption_pin)
            repair_files(self.config)
            expected={str(self.support.module_path(m,".olean")) for m in self.providers}
            t=str(self.support.module_path(self.target["module"],".olean"))
            found={str(p.relative_to(self.work/"objects")) for p in (self.work/"objects").rglob("*.olean")}
            need(expected<=found<=expected|{t},"Unexpected final project object scope")
        except BaseException as error:errors.append(type(error).__name__+": "+str(error))
        if errors:
            self.report["four_pass_prefix_before_local_integrity_rejection"]=list(self.report["component_verified_prefix"])
            self.report["component_verified_prefix"]=[]
        # Exact count-only successor preserves every original final integrity condition.
        original_ok=self.support.LOCAL_FINALIZE_125(self)
        rows=self.report["stages"]
        ordered=(len(rows)==4 and [r["kind"] for r in rows]==STAGES and
                 all(r["status"]=="PASS" and r["role"]=="leaf" for r in rows))
        ok=original_ok and not errors and ordered
        self.report["local_final_integrity_errors"]=errors
        if not ok:
            self.report["accepted_modules"]=[]
            for component in self.report["modules"]:component["accepted"]=False
        self.report["status"]="PASS_LOCAL_ALL_FOUR_GATES" if ok else "FAILED_OR_INCOMPLETE_PRESERVED"
        self.report["not_run_required_stages"]=[s for s in STAGES if s not in
            [r["kind"] for r in rows if r.get("started")]]
        for r in self.report.get("generated_objects_preserved",[]):
            r["logical_git_blob"]=exact(safe(self.evidence,r["path"]))["git_blob"];r["component_accepted"]=ok
        self.save()
        self.support.atomic_json(self.evidence/"COMPLETION.json",{
            "status":self.report["status"],"module":self.target["module"],"source":self.target["source"],
            "accepted":ok,"actual_stages":len(rows),"started_stages":sum(bool(r.get("started")) for r in rows),
            "not_run_stages":self.report["not_run_required_stages"],
            "result":pin((self.evidence/"LEAN_VERIFICATION.json").read_bytes()),
            "source_consumption":self.consumption_pin,"provider_executions":0})
        return ok

def run(C,CP,name,ready_sha,start_ns):
    global ENTRY_READY_PIN
    T,P,spec,providers,O,W,R,raw,A=prepared_context(C,CP,name,ready_sha)
    ENTRY_READY_PIN=pin(raw)
    exact(W/"READY.json",{**ENTRY_READY_PIN,"permissions":0o444})
    CONSUMPTION.mkdir(parents=True,exist_ok=True)
    with (CONSUMPTION/"native_lane.lock").open("a+b") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Source already entered locally")
        authority(C,T,providers)
        obj=LocalRun(C,CP,name,R,O,providers,start_ns)
        obj.report["clock_two_context"]={"effective_provider_count":PROVIDER_COUNT,"ready":ENTRY_READY_PIN,
                                     "basis_ready":BASIS_READY,"preceding_run":C["preceding_run"],
                                     "source_review_packet":spec["source_review_packet"]}
        entry={"schema":"p196.root972.local-source-entry.v1","status":"ENTERED_RESULT_NOT_YET_KNOWN",
               "source":T["source"],"module":T["module"],"reservation":C["fresh_authority"]["pin"],
               "current_consumption":A["consumption"],"ready":pin(raw),
               "fresh_authority":C["fresh_authority"]["pin"],"clock_two_ready":ENTRY_READY_PIN,
               "adapter":C["adapter_pin"],"config":CP,"entered_unix_ns":time.time_ns(),
               "entered_monotonic_ns":time.monotonic_ns(),"pid":os.getpid(),"context":str(W),
               "automatic_reentry_allowed":False,
               "qualification":"Actual exact clock2 source consumption;26 copied providers, no provider proof replay; no private task or GitHub identity inferred"}
        obj.consumption_path,obj.consumption_pin=consume_once(CONSUMPTION,T,entry)
        obj.report["source_consumption"]={"path":str(obj.consumption_path),"pin":obj.consumption_pin};obj.save()
        previous={}
        def interrupted(signum,frame):raise LocalError("Observed local signal "+str(signum))
        for sig in (signal.SIGTERM,signal.SIGINT):previous[sig]=signal.signal(sig,interrupted)
        try:obj.execute()
        except BaseException as error:
            obj.report["exception_type"],obj.report["exception"]=type(error).__name__,str(error)
            new(obj.evidence/"LOCAL_EXCEPTION.txt",traceback.format_exc().encode());obj.save()
        finally:
            for sig,handler in previous.items():signal.signal(sig,handler)
            ok=obj.finalize()
        return {"target":name,"status":obj.report["status"],"accepted":ok,
                "result":str(obj.evidence/"LEAN_VERIFICATION.json")}

def main():
    start=time.monotonic_ns();p=argparse.ArgumentParser()
    p.add_argument("action",choices=("prepare","run"))
    p.add_argument("--target",required=True,choices=tuple(SELECTED))
    p.add_argument("--config-sha256",required=True);p.add_argument("--ready-sha256")
    args=p.parse_args();C,CP=configuration(args.target,args.config_sha256)
    if args.action=="prepare":
        need(args.ready_sha256 is None,"Fresh clock-two preparation takes no prior READY")
        result=prepare(C,CP,args.target)
    else:
        need(args.ready_sha256 is not None,"Explicit clock-two READY pin required")
        result=run(C,CP,args.target,args.ready_sha256,start)
    print(json.dumps(result,sort_keys=True),flush=True)
    return 0 if args.action=="prepare" or result["accepted"] else 1
if __name__=="__main__":raise SystemExit(main())
