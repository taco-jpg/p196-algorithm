#!/usr/bin/env python3
"""prefix83 preflight: exact data guards, then Boolean-only active copy. No native call."""
import sys
sys.dont_write_bytecode = True
import argparse, hashlib, importlib.util, json, os, stat
from pathlib import Path
COMMON_SHA = "bd55ec974d1d37bf364bd3272c80da5cf0a2905a1d8f92ae8a649f17113d03ff"
def load_common():
    path = Path(__file__).resolve().with_name("prefix83_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("prefix83_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
common = load_common()

GUARD_NAMES = ["parse_gate.py","parse_prefix83_intake_adapter.py","parse_native_authority_adapter.py","parse_original_gate.py","parse_intake.py","parse_host_DATA_adapter","actual_closed_inactive_packet_reader","actual_original83_metadata_projection","exact83_one_module_two_endpoints","all28_explicit_audit_arguments","single000_target_excluded_from_original83","source_allocation_bound_live_authority_unbound","actual_source_allocation_reader","unbound_current_host_admission_rejected","unbound_final_binding_rejected","wrong83_count_rejected","dropped_original_input_rejected","changed_original_object_rejected","changed_original_source_rejected","wrong_target_module_rejected","second_native_target_rejected","wrong_endpoint_count_rejected","reduced_full_type_rejected","changed_audit_argument_count_rejected","changed_source_digest_rejected","changed_audit_digest_rejected","changed_cpu_cap_rejected","changed_memory_cap_rejected","changed_module_deadline_rejected","changed_cleanup_cap_rejected","custom_axiom_rejected","canonical_key_rejected","extra_canonical_key_rejected","scope_digest_change_rejected","scope_projection_change_rejected","changed_runtime_provenance_rejected","changed_native_task_rejected","changed_native_fence_rejected","changed_native_allocation_rejected","actual_inactive_authorize_rejected","actual_current_host83_admission","actual_transport_config_factory"]
import argparse,ast,copy,hashlib,json,pathlib,shutil,sys,tempfile,types
sys.dont_write_bytecode=True
def denied(event,args):
    if event.startswith(("subprocess.","socket.","urllib.")) or event in ("os.system","os.posix_spawn","os.fork"):
        raise RuntimeError("Native/network call forbidden in DATA guards: "+event)
sys.addaudithook(denied)
def main():
    ap=argparse.ArgumentParser()
    for name in ("preparation","output","config","host-admission","host-adapter"):
        ap.add_argument("--"+name,type=pathlib.Path,required=True)
    ap.add_argument("--expected-config",required=True)
    a=ap.parse_args();root=a.preparation.resolve();packet=root/"packet"
    H=lambda b:hashlib.sha256(b).hexdigest()
    canon=lambda v:(json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
    checks=[]
    def check(name,value):checks.append({"name":name,"passed":value is True})
    def reject(name,call):
        try:call()
        except (ValueError,KeyError,TypeError) as e:
            checks.append({"name":name,"passed":True,"rejection_type":type(e).__name__,"message":str(e)})
        else:checks.append({"name":name,"passed":False})
    for name in ("gate.py","prefix83_intake_adapter.py","native_authority_adapter.py","original_gate.py","intake.py"):
        ast.parse((packet/name).read_text());check("parse_"+name,True)
    ast.parse(a.host_adapter.read_text());check("parse_host_DATA_adapter",True)
    config=common.load_config(a.config,a.expected_config,True)
    g=common.import_gate(packet)
    ns=types.SimpleNamespace(packet=packet,expected_manifest=H((packet/"input-manifest.json").read_bytes()))
    c=g.packet(ns)
    check("actual_closed_inactive_packet_reader",c["activation_enabled"] is False)
    projected=g.host_admission.projected_rows(g.host_admission.file_json(packet,c["original83_metadata_record"]))
    check("actual_original83_metadata_projection",projected==c["accepted_imports"])
    check("exact83_one_module_two_endpoints",len(projected)==83 and len({r["module"] for r in projected})==83
          and [len(t["endpoints"]) for t in c["targets"]]==[2]
          and c["new_native_stage_count_max"]==3)
    check("all28_explicit_audit_arguments",c["targets"][0]["full_audit_argument_counts"]==[14,14]
          and c["full_audit_argument_count"]==28)
    check("single000_target_excluded_from_original83",c["targets"][0]["module"]=="P196Research82.BWideCThreeZeroZeroZeroHistoryCut"
          and c["targets"][0]["module"] not in {r["module"] for r in projected})
    akeys=("current_scope_event","priority_order_event","current_claim","fresh_census","serialized_handoff","final_grant")
    check("source_allocation_bound_live_authority_unbound",c["native_allocation_receipt"] is not None
          and all(c["execution_authority"][k] is None for k in akeys))
    check("actual_source_allocation_reader",g.native_authority.allocation(ns,c,require_bound=True)["authority"]==c["execution_authority"])
    reject("unbound_current_host_admission_rejected",lambda:g.host_admission.validate(None,c,require_bound=True))
    reject("unbound_final_binding_rejected",lambda:g.final_grant_binding(c,{}))
    variants=[
        ("wrong83_count_rejected",lambda d:d.update(accepted_input_count=84)),
        ("dropped_original_input_rejected",lambda d:d["accepted_imports"].pop()),
        ("changed_original_object_rejected",lambda d:d["accepted_imports"][0].update(object_sha256="0"*64)),
        ("changed_original_source_rejected",lambda d:d["accepted_imports"][0].update(source_sha256="0"*64)),
        ("wrong_target_module_rejected",lambda d:d["targets"][0].update(module=d["accepted_imports"][0]["module"])),
        ("second_native_target_rejected",lambda d:d["targets"].append(copy.deepcopy(d["targets"][0]))),
        ("wrong_endpoint_count_rejected",lambda d:d.update(endpoint_count=1)),
        ("reduced_full_type_rejected",lambda d:d["targets"][0]["expected_imported_types"].pop()),
        ("changed_audit_argument_count_rejected",lambda d:d["targets"][0]["full_audit_argument_counts"].__setitem__(0,13)),
        ("changed_source_digest_rejected",lambda d:d["targets"][0].update(source_sha256="0"*64)),
        ("changed_audit_digest_rejected",lambda d:d["targets"][0].update(audit_sha256="0"*64)),
        ("changed_cpu_cap_rejected",lambda d:d["resource_limits"].update(cpu_affinity_count=2)),
        ("changed_memory_cap_rejected",lambda d:d["resource_limits"].update(address_space_bytes=8589934593)),
        ("changed_module_deadline_rejected",lambda d:d["resource_limits"].update(module_proof_budget_seconds=1191)),
        ("changed_cleanup_cap_rejected",lambda d:d["resource_limits"].update(unconditional_cleanup_seconds_max=6)),
        ("custom_axiom_rejected",lambda d:d["allowed_axioms"].append("Unreviewed.custom")),
        ("canonical_key_rejected",lambda d:d.update(new_canonical_kernel_key="0"*64)),
        ("extra_canonical_key_rejected",lambda d:d["new_canonical_keys"].append(None)),
        ("scope_digest_change_rejected",lambda d:d.update(native_scope_sha256="0"*64)),
        ("scope_projection_change_rejected",lambda d:d.update(scope_projection_canonical_sha256="0"*64)),
        ("changed_runtime_provenance_rejected",lambda d:d.update(runtime_intake_sha256="0"*64)),
        ("changed_native_task_rejected",lambda d:d["execution_authority"].update(native_task_id="MODEL_ONLY_WRONG_TASK")),
        ("changed_native_fence_rejected",lambda d:d["execution_authority"].update(native_fence=0)),
        ("changed_native_allocation_rejected",lambda d:d["execution_authority"].update(native_allocation_event=9333))]
    with tempfile.TemporaryDirectory(prefix="exact000_host_guard_",dir=a.output.parent) as td:
        tmp=pathlib.Path(td)
        for name,mutate in variants:
            target=tmp/name;shutil.copytree(packet,target)
            modified=copy.deepcopy(c);mutate(modified)
            data=canon(modified);(target/"input-manifest.json").write_bytes(data)
            case=types.SimpleNamespace(packet=target,expected_manifest=H(data))
            reject(name,lambda case=case:g.packet(case))
        auth={"schema":"manager257-exact000-native-authorization-v1","activation_enabled":False}
        authpath=tmp/"inactive-authorization.json";authpath.write_bytes(canon(auth))
        ns.authorization=authpath;ns.expected_authorization=H(authpath.read_bytes())
        reject("actual_inactive_authorize_rejected",lambda:g.authorize(ns,c))
    admission_raw=a.host_admission.read_bytes()
    h=g.host_admission.validate({"host_admission_path":str(a.host_admission),"host_admission_sha256":H(admission_raw)},c,True)
    check("actual_current_host83_admission",h["accepted_input_count"]==83
          and h["accepted_imports"]==c["accepted_imports"] and h["native_scope_sha256"]==c["native_scope_sha256"]
          and h["original95_selected_count"]==77 and h["delta6_selected_count"]==6
          and len(h["source_object_files"])==166 and len(h["delta6_original_traces"])==6)
    check("actual_transport_config_factory",config["native_scope"]["endpoint_count"]==2
          and config["native_scope"]["full_audit_argument_count"]==28)
    if [x["name"] for x in checks]!=GUARD_NAMES:raise ValueError("Exact finite guard inventory differs")
    result={"schema":"manager257-exact000-hosted-data-guards-v1",
        "status":"PASS_ACTUAL_DATA_GUARDS_INACTIVE_PACKET" if all(r["passed"] for r in checks) else "FAILED_DATA_GUARDS",
        "controller_sha256":H((packet/"gate.py").read_bytes()),
        "manifest_sha256":H((packet/"input-manifest.json").read_bytes()),
        "config_sha256":a.expected_config,"guard_program_sha256":H(pathlib.Path(__file__).read_bytes()),
        "host_admission_sha256":H(admission_raw),"native_methods_called":[],
        "check_count":len(checks),"failed_checks":sum(not x["passed"] for x in checks),"checks":checks,
        "native_calls":0,"runtime_calls":0,"current_host_admission_calls":1,"accepted_object_reads":0,
        "historical_source_reviews_repeated":False,"actual_grant_created":False,"synthetic_negative_data_only":True}
    a.output.write_bytes(canon(result))
    print(json.dumps({k:result[k] for k in ("status","check_count","failed_checks","native_calls")},sort_keys=True))
    return 0 if result["failed_checks"]==0 else 2
if __name__=="__main__":sys.exit(main())
