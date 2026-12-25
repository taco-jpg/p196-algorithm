#!/usr/bin/env python3
"""Bounded DATA-only Uniform guard checks; no native engine method is called."""
import sys
sys.dont_write_bytecode = True
import argparse, copy, hashlib, importlib.util, json, os, stat
from pathlib import Path
COMMON_SHA = "0f0bd440061f66d991fbdaa38801c844940b99c98c0f4dc0f823e8a196b0d144"
def load_common():
    path = Path(__file__).resolve().with_name("uniform_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("uniform_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
c = load_common()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("packet","config","receipt"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--expected-config",required=True)
    p.add_argument("--expected-manifest",required=True)
    args=p.parse_args()
    config=c.load_config(args.config,args.expected_config,False)
    c.need(args.packet.is_absolute() and args.packet.resolve()==args.packet
           and not os.path.lexists(args.receipt),"Fresh receipt and exact source packet required")
    gate=c.import_gate(args.packet)
    probe=c.args_for(args.packet,args.receipt.parent,"uniformv2_data_guard_probe",args.expected_manifest)
    manifest=gate.packet(probe)
    c.need(manifest["activation_enabled"] is False and manifest["accepted_input_count"]==97
           and manifest["pending_G1_input_count"]==0 and manifest["new_module_count"]==2
           and manifest["endpoint_count"]==6,"Guards require the real inactive97/2/6 packet")
    admission=gate.g1_admission.validate(probe,manifest,gate.audit,require_bound=True)
    allocation=gate.native_authority.allocation(probe,manifest,require_bound=True)
    c.need(len(admission["accepted_rows"])==2 and allocation is not None,
           "Real companion admission and distinct allocation required before complete guards")
    checks=[]
    native_methods=[]
    originals=(gate.main,gate.run,gate.original.Gate.stage)
    def forbidden(*unused,**kwargs):
        native_methods.append("FORBIDDEN_NATIVE_METHOD")
        raise AssertionError("Native method forbidden in DATA guard checks")
    gate.main=gate.run=gate.original.Gate.stage=forbidden
    def reject(name,call,substring):
        try:call()
        except ValueError as exc:
            c.need(substring in str(exc),"Wrong rejection boundary for "+name+": "+str(exc))
            checks.append({"name":name,"expected_rejection":str(exc),"passed":True})
        else:raise AssertionError("Guard accepted forbidden case: "+name)
    authority=gate.native_authority
    original_external=authority.external
    original_file_json=authority.file_json
    try:
        # Explicit synthetic negative authorization, never a grant or proof record.
        authority.external=lambda *unused: {"activation_enabled":False}
        reject("inactive_authorization",
               lambda:gate.authorize(probe,manifest),"UniformV2 native activation is disabled")
        authority.external=original_external
        missing=copy.deepcopy(manifest)
        missing["future_G1_admission"]=None
        missing["accepted_input_count"]=96;missing["pending_G1_input_count"]=1
        for field in gate.PENDING_INPUT_FIELDS:
            missing["future_G1_inputs"][1][field]=None
        reject("missing_genuine_companion",
               lambda:gate.g1_admission.validate(probe,missing,gate.audit,True),
               "Genuine independently accepted companion input97 remains unbound")
        unowned=copy.deepcopy(manifest)
        unowned["execution_authority"]={k:None for k in unowned["execution_authority"]}
        unowned["native_allocation_receipt"]=None
        reject("missing_distinct_uniform_allocation",
               lambda:authority.allocation(probe,unowned,True),
               "UniformV2 actual task/fence/allocation remains unbound")
        actual=copy.deepcopy(allocation["allocation"])
        for historical in sorted(authority.HISTORICAL_TASKS):
            mutant=copy.deepcopy(manifest);row=copy.deepcopy(actual)
            mutant["execution_authority"]["native_task_id"]=historical
            claim=row["native_claim"]
            if "structuredContent" in claim:claim=claim["structuredContent"]
            claim["task"]["taskId"]=historical
            authority.file_json=lambda *unused,fixture=row:copy.deepcopy(fixture)
            reject("historical_task_rejected:"+historical,
                   lambda:authority.allocation(probe,mutant,True),
                   "Actual native ownership cannot be inferred")
        authority.file_json=original_file_json
        for key,value in (("endpoint_count",5),("expected_accepted_input_count",96),
                          ("modules",actual["modules"][:1])):
            row=copy.deepcopy(actual);row[key]=value
            authority.file_json=lambda *unused,fixture=row:copy.deepcopy(fixture)
            reject("allocation_scope_mutation:"+key,
                   lambda:authority.allocation(probe,manifest,True),
                   "Actual allocation does not identify the exact UniformV2 scope")
    finally:
        authority.external=original_external
        authority.file_json=original_file_json
        gate.main,gate.run,gate.original.Gate.stage=originals
    c.need(not native_methods and len(checks)==11,"Exact guard count or no-native condition failed")
    result={"schema":"manager85-uniform-hosted-data-guards-v1",
            "status":"PASS_ACTUAL_DATA_GUARDS_INACTIVE_PACKET",
            "guard_program_sha256":c.digest(c.read_file(Path(__file__).resolve())),
            "controller_sha256":c.GATE_SHA,"manifest_sha256":args.expected_manifest,
            "config_sha256":args.expected_config,"check_count":len(checks),"checks":checks,
            "failed_checks":0,"native_methods_called":native_methods,"native_calls":0,
            "fake_grant_created":False,"source_files_modified":False,
            "real_admission_checked":True,"real_allocation_checked":True,
            "synthetic_mutations_are_only_negative_cases":True,
            "fresh_public_claim_census_and_grant_still_required":True,
            "proof_acceptance":None}
    c.write_new(args.receipt.parent,args.receipt.name,c.canonical(result))
    print(json.dumps(result,sort_keys=True))
    return 0

if __name__=="__main__":
    raise SystemExit(main())
