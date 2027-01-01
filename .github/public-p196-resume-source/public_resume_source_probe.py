#!/usr/bin/env python3
"""Unselected current source/graph observation; no artifact admission or native program."""
from pathlib import Path
from types import SimpleNamespace
import argparse
import copy
import hashlib
import importlib.util
import json
import signal
import sys
import traceback

DRIVER_PIN = {"bytes":50396,"sha256":"bdc70d31aa6d63da7c0f3353fc53664a4e2fc58d8d5ad1fae6c54647d4c03461","git_blob":"463c765565ee457804661daebec86dc5f3e95a2b"}

def load_driver():
    path=Path(__file__).with_name("public_full_verify.py");raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=DRIVER_PIN:raise ValueError("Exact unselected source-probe driver template")
    spec=importlib.util.spec_from_file_location("public_resume_source_driver",path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",required=True);parser.add_argument("--evidence",required=True)
    parser.add_argument("--manifest-sha256",required=True)
    args=parser.parse_args();D=load_driver();C=D.C
    C.limits(cpu=1200,address=8589934592)()
    def deadline(signum,frame):raise TimeoutError("Finite source-only graph observation")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(900)
    runtime=None;result=None
    try:
        args.mode="source-probe";args.partition=None;args.products=None;args.artifact_map=None;args.original_products=None
        runtime=D.Runtime(args)
        C.need(runtime.config["closed_prefix_schedule"]["graph_binding_complete"] is False,
               "Source probe uses only the explicitly unselected template")
        C.need(not (runtime.repo/"lean/.lake").exists(),"No product, replay ledger or native cache selected")
        runtime.fixtures()
        source=runtime.inputs();runtime.source=source
        current=D.S.plan(set(source["modules_sha256"]),source["graph"],source["weights"])
        four=D.P.plan(set(source["modules_sha256"]),source["graph"],source["weights"])
        observed=copy.deepcopy(runtime.config);q=observed["closed_prefix_schedule"]
        q.update(graph_binding_complete=True,literal_shared_plan=C.pin(C.encoded(current)),
                 literal_four_plan=C.pin(C.encoded(four)),expected_common_modules=current["common_modules"],
                 expected_exclusive_modules=current["exclusive_modules"],measured_graph_sha256=current["graph_sha256"])
        # Preserve actual source observations before a refusal at the prefix boundary.
        # These records grant no prefix, product, compilation or replay admission.
        observations={
            "observed-current-inputs-before.json":{"source":runtime.source_key(),"files":source["files"]},
            "observed-current-graph-and-weights.json":{"schema":"p196.public-resume.complete-graph-and-weights.v1",
                "snapshot":observed["snapshot"],"graph":source["graph"],"weights":source["weights"],
                "registry_sha256":source["registry_sha256"],"source_tree_sha256":source["source_tree_sha256"]},
            "observed-current-four-plan.json":four,
            "observed-current-shared-plan.json":current}
        for name,value in observations.items():
            raw=C.encoded(value);C.need(len(raw)<=16777216,"Finite whole unselected source observation")
            C.atomic(runtime.evidence/name,value,initial=True)
            C.match(runtime.evidence/name,C.pin(raw),16777216)
        boundary=D.R.prepare_boundary(source,observed)
        C.need(boundary["current_selection"]==current,"Complete independently joined current source plan")
        unselected=C.strict((Path(__file__).with_name("resume_binding.json")).read_bytes())
        D.R.exact(boundary["old_source"],unselected["original_source"],
                  "Whole reversed original input inventory matches the retained compilation manifests")
        after=runtime.inputs()
        D.R.exact(source,after,"Every source, registry, graph and weight remains unchanged after source observation")
        C.need(not (runtime.repo/"lean/.lake").exists(),"No native output created by source observation")
        C.need(runtime.current_compilation_calls()==[] and runtime.call_evidence()=={},
               "No compilation or official checker call from source-only probe")
        C.need({name:C.file_pin(D.PACKAGE/name,1048576) for name in runtime.manifest["files"]}==runtime.control_before,
               "All controls remain literal across source-only observation")
        C.atomic(runtime.evidence/"inputs-after.json",{"source":runtime.source_key(),"files":after["files"],"unchanged":True},initial=True)
        outputs={
            "current-inputs-before.json":{"source":boundary["current_source"],"files":source["files"]},
            "current-graph-and-weights.json":{"schema":"p196.public-resume.complete-graph-and-weights.v1",
                "snapshot":observed["snapshot"],"graph":source["graph"],"weights":source["weights"],
                "registry_sha256":source["registry_sha256"],"source_tree_sha256":source["source_tree_sha256"]},
            "current-four-plan.json":four,
            "current-shared-plan.json":current,
            "current-source-boundary.json":{"schema":"p196.public-resume.unselected-source-boundary.v1",
                "original_source":boundary["old_source"],"current_source":boundary["current_source"],
                "original_selection":C.pin(C.encoded(boundary["old_selection"])),
                "current_selection":C.pin(C.encoded(current)),"original_modules":boundary["modules"],
                "repaired_sources":D.R.REPAIRS,"current_native_acceptance":None,"inherited_replay_keys":0}}
        identities={}
        for name,value in outputs.items():
            raw=C.encoded(value);C.need(len(raw)<=16777216,"Finite whole source observation")
            C.atomic(runtime.evidence/name,value,initial=True)
            C.match(runtime.evidence/name,C.pin(raw),16777216);identities[name]=C.pin(raw)
        result={"schema":"p196.public-resume.source-probe.v1","status":"SOURCE_AND105_CASES_ONLY_NATIVE_UNSELECTED",
                "provider":runtime.provider,"snapshot":observed["snapshot"],"source_only":True,
                "files":identities,"fixture_cases":105,"prefix_module_count":len(boundary["modules"]),
                "scheduled_modules":len(source["modules_sha256"]),"fresh_compilation_required":7075,
                "fresh_official_replays_required":7492,"literal_audits_required":5,
                "observed_configuration_not_selected":True,"Root_binding_created":False,
                "original_product_admission":None,"native_execution":False,"Root_native_acceptance":None}
        C.atomic(runtime.evidence/"source-probe.json",result,initial=True)
        print("PUBLIC_RESUME_SOURCE_PROBE "+json.dumps(result,sort_keys=True),flush=True)
        return 0
    except BaseException as failure:
        if runtime is not None:
            (runtime.evidence/"source-probe-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
            C.atomic(runtime.evidence/"source-probe-failure.json",
                     {"schema":"p196.public-resume.source-probe.v1","status":"FAILED_SOURCE_ONLY",
                      "type":type(failure).__name__,"error":str(failure),"native_execution":False,
                      "original_product_admission":None,"Root_native_acceptance":None},initial=True)
        raise
    finally:
        signal.alarm(0)

if __name__=="__main__":
    raise SystemExit(main())
