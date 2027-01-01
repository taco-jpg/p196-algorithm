#!/usr/bin/env python3
"""Measure the complete current source domain with literal public controls; no native admission."""
from pathlib import Path, PurePosixPath
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import re
import signal
import traceback

DRIVER_PIN = {"bytes":47310,"sha256":"75e1d27369e07850f495ff9f120444f6bd97f949eb2d0ebd374dfec6fa201388","git_blob":"3a5cc2c0810c1d79f556cadd33cae5a5bdf3bf0c"}
MEASUREMENT_PIN = {"bytes":2168,"sha256":"6bed6b7d5e34a70132ca9c87a36b9bf6a4e9717bb2b8f0f16a8c51fd09a2402e","git_blob":"c4605262b52577f0db1ed3f0dd51a310b6471a9b"}
MAX_OUTPUT_BYTES = 16777216
MAX_TOTAL_OUTPUT_BYTES = 67108864
PART_BYTES = 262144

def load_driver():
    path=Path(__file__).with_name("public_full_verify.py");raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=DRIVER_PIN:raise ValueError("Exact literal public source driver")
    spec=importlib.util.spec_from_file_location("public_full_domain_driver",path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module

def selected_paths(config):
    return ["lean","tools/verify.py","tools/lean_source.py","tools/registry_fragments.py",
            ".gitattributes","AGENTS.md",*[a["path"] for a in config["audits"]]]

def tree_inventory(C,raw):
    C.need(isinstance(raw,bytes) and raw and raw.endswith(b"\0"),"Complete NUL-delimited selected tree")
    result={}
    for item in raw.split(b"\0")[:-1]:
        C.need(item.count(b"\t")==1,"Exact selected-tree field separator")
        metadata,name=item.split(b"\t",1);fields=metadata.decode("ascii").split()
        C.need(len(fields)==4,"Complete selected-tree tuple")
        mode,kind,blob,size=fields;name=name.decode("utf-8")
        path=PurePosixPath(name)
        C.need(mode=="100644" and kind=="blob" and re.fullmatch("[0-9a-f]{40}",blob)
               and re.fullmatch("0|[1-9][0-9]*",size) and int(size)<=2147483648,
               "Ordinary complete selected-tree tuple")
        C.need(name and not path.is_absolute() and path.as_posix()==name
               and all(p not in ("",".","..") for p in path.parts)
               and "\\" not in name and not any(ord(c)<32 for c in name) and name not in result,
               "Distinct safe selected input path")
        result[name]={"mode":mode,"git_blob":blob,"bytes":int(size)}
    C.need(0<len(result)<=100000,"Finite complete selected input domain")
    return result

def counts(files):
    return {
        "expected_input_files":len(files),
        "expected_lean_files":sum(n.startswith("lean/") for n in files),
        "expected_modules":sum(n.startswith("lean/P196/") and n.endswith(".lean") for n in files),
        "expected_registry_fragments":sum(n.startswith("lean/registry.d/") and n.endswith(".json") for n in files)}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",required=True);parser.add_argument("--evidence",required=True)
    parser.add_argument("--manifest-sha256",required=True)
    args=parser.parse_args();D=load_driver();C=D.C
    C.limits(cpu=1200,address=8589934592)()
    def deadline(signum,frame):raise TimeoutError("Finite source-only full-domain measurement")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(900)
    runtime=None;summary=None
    try:
        config_path=Path(__file__).with_name("measurement.json")
        C.match(config_path,MEASUREMENT_PIN,1048576)
        request=C.strict(config_path.read_bytes())
        C.need(request["schema"]=="p196.public-full.source-measurement-input.v1"
               and request["source_only"] is True and request["native_execution"] is False
               and request["Root_native_acceptance"] is None and request["original_product_admission"] is None
               and request["original_Actions_endpoint_requests"]==0 and request["remote_ref_writes"] is False,
               "Explicit source-only measurement scope")
        C.need(set(request["snapshot"])=={"commit","tree","lean_tree"}
               and all(isinstance(v,str) and re.fullmatch("[0-9a-f]{40}",v) for v in request["snapshot"].values()),
               "Complete exact current snapshot")
        expected=request["expected_counts"]
        C.need(set(expected)=={"expected_input_files","expected_lean_files","expected_modules","expected_registry_fragments"}
               and all(type(v) is int and 0<v<=100000 for v in expected.values()),
               "Strict finite expected measurement counts")
        args.mode="source-measurement";args.partition=None;args.products=None;args.artifact_map=None
        runtime=D.Runtime(args)
        entry_path=Path(__file__).resolve()
        extra_before={"measure_public_domain.py":C.file_pin(entry_path,1048576),
                      "measurement.json":C.file_pin(config_path,1048576)}
        old_config=copy.deepcopy(runtime.config)
        runtime.record["mode"]="source-measurement"
        runtime.record["snapshot"]=request["snapshot"]
        runtime.record["status"]="SOURCE_MEASUREMENT_INCOMPLETE"
        runtime.record["source_only"]=True;runtime.record["native_execution"]=False
        runtime.record["measurement_input"]=MEASUREMENT_PIN
        C.atomic(runtime.evidence/"execution.json",runtime.record)
        C.need(not (runtime.repo/"lean/.lake").exists(),"No product, replay ledger or native cache selected")
        runtime.fixtures()
        C.need(runtime.git("rev-parse","HEAD^{commit}").decode().strip()==request["snapshot"]["commit"]
               and runtime.git("rev-parse","HEAD^{tree}").decode().strip()==request["snapshot"]["tree"]
               and runtime.git("rev-parse","HEAD:lean").decode().strip()==request["snapshot"]["lean_tree"],
               "Exact selected measurement commit/root/Lean tree")
        observed_tree=tree_inventory(C,runtime.git("ls-tree","-r","-l","-z","--full-tree","HEAD","--",*selected_paths(old_config)))
        observed_counts=counts(observed_tree)
        C.atomic(runtime.evidence/"measured-counts.json",
                 {"schema":"p196.public-full.measured-counts.v1","snapshot":request["snapshot"],
                  "expected":expected,"observed":observed_counts,"count_match":observed_counts==expected,
                  "native_acceptance":False},initial=True)
        C.need(observed_counts==expected,"Complete measured current domain agrees with all expected counts")
        # This caller-only source overlay does not select or invoke any native phase.
        runtime.config=copy.deepcopy(old_config)
        runtime.config["snapshot"]=copy.deepcopy(request["snapshot"])
        runtime.config.update(observed_counts)
        source=runtime.inputs();runtime.source=source
        actual_tree={n:{"mode":r["mode"],"git_blob":r["identity"]["git_blob"],"bytes":r["identity"]["bytes"]}
                     for n,r in source["files"].items()}
        C.need(actual_tree==observed_tree,"Every measured tuple joins whole authenticated Runtime.inputs bytes")
        four=D.P.plan(set(source["modules_sha256"]),source["graph"],source["weights"])
        shared=D.S.plan(set(source["modules_sha256"]),source["graph"],source["weights"])
        C.need(shared["literal_four_plan"]==C.pin(C.encoded(four))
               and shared["module_count"]==observed_counts["expected_modules"]
               and shared["scheduled_compilation_memberships"]==shared["module_count"]
               and shared["duplicated_compilation_memberships"]==0
               and shared["native_acceptance"] is False and shared["inherited_replay_credit"]==0,
               "Literal complete current planners, disjoint coverage and zero native credit")
        source_key=runtime.source_key()
        values={
            "current-inputs-before.json":{"source":source_key,"files":source["files"]},
            "current-graph-and-weights.json":{"schema":"p196.public-full.complete-graph-and-weights.v1",
                "snapshot":request["snapshot"],"graph":source["graph"],"weights":source["weights"],
                "registry_sha256":source["registry_sha256"],"source_tree_sha256":source["source_tree_sha256"]},
            "current-four-plan.json":four,
            "current-shared-plan.json":shared,
            "current-registry.json":source["registry"],
            "current-source-domain.json":{"schema":"p196.public-full.measured-source-domain.v1",
                "snapshot":request["snapshot"],"counts":observed_counts,"modules_sha256":source["modules_sha256"],
                "source_tree_sha256":source["source_tree_sha256"],"registry_sha256":source["registry_sha256"],
                "inherited_replay_keys":0,"native_acceptance":False}}
        identities={};total=0;parts=[];part_dir=runtime.evidence/"parts";part_dir.mkdir(mode=0o700)
        def retain(name,value):
            nonlocal total
            raw=C.encoded(value);C.need(0<len(raw)<=MAX_OUTPUT_BYTES,"Finite complete source observation")
            total+=len(raw);C.need(total<=MAX_TOTAL_OUTPUT_BYTES,"Finite total source observation")
            C.atomic(runtime.evidence/name,value,initial=True)
            whole=C.pin(raw);C.match(runtime.evidence/name,whole,MAX_OUTPUT_BYTES)
            rows=[]
            for start in range(0,len(raw),PART_BYTES):
                body=raw[start:start+PART_BYTES];part_name="parts/%04d.part"%len(parts)
                target=runtime.evidence/part_name
                with target.open("xb") as output:output.write(body);output.flush();os.fsync(output.fileno())
                pin=C.pin(body);C.match(target,pin,PART_BYTES)
                row={"path":part_name,"offset":start,"end":start+len(body),"identity":pin}
                rows.append(row);parts.append(row)
            C.need(sum(r["identity"]["bytes"] for r in rows)==len(raw),"Complete lossless bounded source parts")
            identities[name]={"identity":whole,"parts":rows}
        for name,value in values.items():retain(name,value)
        after=runtime.inputs()
        C.need(after==source,"Every complete input, registry, graph and weight remains unchanged")
        retain("current-inputs-after.json",{"source":source_key,"files":after["files"],"unchanged":True})
        C.need(not (runtime.repo/"lean/.lake").exists(),"Source measurement created no native cache")
        C.need(runtime.runtime is None and runtime.selection is None and runtime.build_phase is None
               and runtime.current_compilation_calls()==[] and runtime.call_evidence()=={},
               "No runtime, selection, compiler or official checker invocation")
        C.need({n:C.file_pin(D.PACKAGE/n,1048576) for n in runtime.manifest["files"]}==runtime.control_before,
               "All literal predecessor controls unchanged")
        C.need(extra_before=={"measure_public_domain.py":C.file_pin(entry_path,1048576),
                             "measurement.json":C.file_pin(config_path,1048576)},
               "Measurement entry and request unchanged")
        C.need(old_config==C.strict((D.PACKAGE/"public_input.json").read_bytes()),
               "Literal predecessor input remains unchanged; no production selection written")
        delivery={"schema":"p196.public-full.source-measurement-delivery.v1",
                  "encoding":"utf-8","part_encoding":"complete contiguous ASCII byte spans",
                  "part_bytes":PART_BYTES,"max_output_bytes":MAX_OUTPUT_BYTES,
                  "max_total_output_bytes":MAX_TOTAL_OUTPUT_BYTES,"total_bytes":total,
                  "part_count":len(parts),"files":identities,"native_acceptance":False,
                  "original_Actions_endpoint_requests":0,"remote_ref_writes":False}
        C.atomic(runtime.evidence/"delivery-index.json",delivery,initial=True)
        summary={"schema":"p196.public-full.source-measurement-result.v1",
                 "status":"SOURCE_AND65_CASES_ONLY_NATIVE_UNSELECTED","provider":runtime.provider,
                 "snapshot":request["snapshot"],"counts":observed_counts,"fixture_cases":65,
                 "common_modules":shared["common_modules"],"exclusive_modules":shared["exclusive_modules"],
                 "common_batches":shared["common_batches"],"total_batches":len(shared["parts"]),
                 "graph_sha256":shared["graph_sha256"],"files":{n:r["identity"] for n,r in identities.items()},
                 "delivery":C.file_pin(runtime.evidence/"delivery-index.json",1048576),
                 "controls":runtime.control_before,"measurement_controls":extra_before,
                 "fresh_compilation_required":shared["module_count"],
                 "fresh_official_replays_required":shared["module_count"],"literal_audits_required":5,
                 "source_only":True,"native_execution":False,"native_selection_created":False,
                 "original_product_admission":None,"Root_native_acceptance":None,
                 "original_Actions_endpoint_requests":0,"remote_ref_writes":False}
        C.need(len(C.encoded(summary))<=32768,"Compact terminal measurement receipt")
        C.atomic(runtime.evidence/"source-measurement.json",summary,initial=True)
        runtime.record["status"]="SOURCE_AND65_CASES_ONLY_NATIVE_UNSELECTED"
        runtime.record["finished_at"]=C.now();runtime.record["measurement"]=C.pin(C.encoded(summary))
        C.atomic(runtime.evidence/"execution.json",runtime.record)
        print("PUBLIC_FULL_SOURCE_MEASUREMENT "+json.dumps(summary,sort_keys=True,separators=(",",":")),flush=True)
        return 0
    except BaseException as failure:
        if runtime is not None:
            (runtime.evidence/"source-measurement-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
            C.atomic(runtime.evidence/"source-measurement-failure.json",
                     {"schema":"p196.public-full.source-measurement-result.v1","status":"FAILED_SOURCE_ONLY",
                      "type":type(failure).__name__,"error":str(failure),"native_execution":False,
                      "original_product_admission":None,"Root_native_acceptance":None},initial=True)
        raise
    finally:
        signal.alarm(0)

if __name__=="__main__":
    raise SystemExit(main())
