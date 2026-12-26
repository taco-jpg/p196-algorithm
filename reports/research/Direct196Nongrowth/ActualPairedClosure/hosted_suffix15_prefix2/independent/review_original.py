#!/usr/bin/env python3
"""Pure DATA review of saved hosted suffix15 original prefix2. No native/network."""
import argparse
import hashlib
import json
import re
from pathlib import Path, PurePosixPath

PIN_KEYS = ("bytes", "sha256", "git_blob")
HEAD = "9a5bda4786b43e8c1039bbf00fc08e0b31931afb"
BRANCH = "research/serotine91-actual-paired-suffix-fifteen-hosted-20261224"
RUN = "52005758547"
WORK = "/home/runner/work/_temp/r91-actual-paired-suffix-fifteen-original/run/work"
RUNROOT = "/home/runner/work/_temp/r91-actual-paired-suffix-fifteen-original/run"
RUNTIME = "/workspace/scratch/ffba608bf883/native_runtime/"
LEAN = RUNTIME + "runtime/toolchain/bin/lean"
CHECKER = RUNTIME + "runtime/checker/.lake/build/bin/lean4checker"
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200}
SCOPE = {"new_modules": 15, "full_endpoints": 17, "new_native_stages": 45, "old_modules": 62,
         "old_selected_files": 129, "old_native_stages": 0, "project_closure": 77}
STANDARD = ["propext", "Classical.choice", "Quot.sound"]
SUCCESS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
EXPECTED = ["P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourQCover",
            "P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition"]
AUTH = {
 "HOSTED_GATE_REVIEW.json": (196620,"36830b4c25069a0364addf34789c96103c4858ad82da717723223ff363c3102b","686b71f526234697392fd57254b3b2cca12a95bb"),
 "LOCAL_R3_GATE_REVIEW.json": (361313,"2ab40e40d464cb91af883e1992aeef58c3ea51dc482807109f6bf13ec95f8f1a","a188e6ae38781e2f901e156f4ba6eae2ebdebedf"),
 "SOURCE_R3_REVIEW.json": (1604315,"0c2662cea4343006ebc59de218f4efe4a3748494134aa7ed42bcf09e36552667","be200787169b1c699e59621bbeedf9a90dd80552")}

def pin(raw):
    if isinstance(raw, str): raw = raw.encode()
    return dict(zip(PIN_KEYS,(len(raw),hashlib.sha256(raw).hexdigest(),hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest())))

def p3(p): return {k:p[k] for k in PIN_KEYS}

def tree_of(files):
    root={}; trees={}
    for path,d in files.items():
        node=root; parts=path.split("/")
        for part in parts[:-1]: node=node.setdefault(part,{})
        if parts[-1] in node: raise ValueError("duplicate tree path")
        node[parts[-1]]=d["git_blob"]
    def build(node,prefix):
        rows=[]
        for name,d in node.items():
            directory=isinstance(d,dict); sha=build(d,prefix+name+"/") if directory else d
            rows.append(((name+("/" if directory else "")).encode(),("40000" if directory else "100644").encode()+b" "+name.encode()+b"\0"+bytes.fromhex(sha)))
        body=b"".join(x[1] for x in sorted(rows)); sha=hashlib.sha1(b"tree "+str(len(body)).encode()+b"\0"+body).hexdigest();trees[prefix]=sha;return sha
    return build(root,""),trees

class ReviewFailure(Exception): pass

def review(inp):
    checks=[]
    def need(name,ok):
        checks.append({"name":name,"passed":bool(ok)})
        if not ok: raise ReviewFailure(name)
    def raw(alias): return inp["texts"][inp["text_aliases"][alias]]["content"]
    def j(alias): return json.loads(raw(alias))
    def text(path): return raw("original/"+path)
    def obj(path): return j("original/"+path)
    obs=inp["observations"]
    def measured(path): return obs[path]["extracted"]
    def fileeq(name,path,expected):
        need(name+" present",path in obs)
        need(name+" full bytes/SHA/Git",measured(path)==p3(expected))
    def identity(name,d):
        need(name+" actual identity",d["source_commit"]==HEAD and d["execution_environment"]=="ROOT_OWNED_GITHUB_ACTIONS" and str(d["workflow_run"])==RUN and str(d["workflow_attempt"])=="1" and d["workflow_branch"]==BRANCH)
    try:
        need("input schema",inp["schema"]=="p196-independent-hosted-suffix15-prefix2-input-v1")
        col=inp["collection"]
        need("original ZIP exact",col["archive"]["bytes"]==111059718 and col["archive"]["sha256"]=="95e83fd72057669fad09c62ce79792e9a257e51d93bb5cf4dbef1fcbefa75331")
        need("Root Library custody",col["library_file_id"]=="libfile_17f4cb8453e48191a106188b481d3e8b" and col["library_version"]==0)
        need("original ZIP1 LOG0 closed",col["original_provider_counters_from_root"]=={"zip_acquisitions":1,"log_acquisitions":0,"closed":True})
        need("reviewer data-only",col["native_processes"]==col["network_requests"]==col["ref_actions"]==col["original_provider_acquisitions_by_reviewer"]==0)
        need("whole640 CRC read",len(obs)==col["file_count"]==640 and col["all_members_crc_verified"] and col["complete_extracted_membership_matches"])
        need("uncompressed size",col["uncompressed_bytes"]==349847783==sum(x["zip"]["bytes"] for x in obs.values()))
        extract=j("root/EXTRACTION_REPORT.json"); root_members={x["path"]:x for x in extract["files_manifest"]}
        need("Root extraction independent identity",extract["archive_bytes"]==col["archive"]["bytes"] and extract["archive_sha256"]==col["archive"]["sha256"] and extract["files"]==640 and extract["zip_crc_all_read"])
        need("complete Root extraction paths",set(root_members)==set(obs))
        for path,d in obs.items():
            p=PurePosixPath(path)
            need("safe ZIP path "+path,not p.is_absolute() and ".." not in p.parts and "\\" not in path)
            need("ZIP/extracted full read "+path,d["zip"]==d["extracted"] and d["crc_verified_by_full_read"])
            need("Root independent member "+path,p3(root_members[path])==d["zip"] and root_members[path]["crc32"]==d["zip_crc32"] and root_members[path]["compressed_bytes"]==d["compressed_bytes"])
        for git,d in inp["texts"].items(): need("whole text identity "+git,pin(d["content"])==p3(d) and d["git_blob"]==git)
        for alias,git in inp["text_aliases"].items():
            need("text alias "+alias,git in inp["texts"])
            if alias.startswith("original/"): fileeq("raw alias "+alias,alias[9:],inp["texts"][git])
        inventory=obj("ORIGINAL_FILE_INVENTORY.json")
        need("inventory only self excluded",set(inventory["files"])==set(obs)-{"ORIGINAL_FILE_INVENTORY.json"} and inventory["file_count"]==639 and inventory["self_hash_excluded"])
        need("original partial results preserved",inventory["preserved_partial_results"] and inventory["bytes"]==349643095==sum(x["bytes"] for x in inventory["files"].values()))
        for path,d in inventory["files"].items(): need("original inventory "+path,p3(d)==measured(path))
        authorities={}
        for name,pp in AUTH.items():
            need("genuine prior authority "+name,pin(raw("authority/"+name))==dict(zip(PIN_KEYS,pp)))
            authorities[name]=j("authority/"+name)
            need("prior no correction "+name,authorities[name].get("correction_required") is False)
        gate=authorities["HOSTED_GATE_REVIEW.json"];sr=authorities["SOURCE_R3_REVIEW.json"]
        need("reuse1393 and565 reviews",gate["check_count"]==1393 and sr["check_count"]==565)
        need("source owner03ab",sr["source_owner"]=="03ab88a1a975dde1c055ed7f51e82d6ac28a81e0")
        c=obj("packet/control.json"); cp=pin(text("packet/control.json"))
        need("actual control equals reviewed whole bytes",cp==p3(gate["control"]) and cp["git_blob"]=="8e50ec422d24fc9b2d384cc661849e76c22639c3")
        for path in ["packet/control.json","preflight/control.json","run/control.json"]: fileeq("actual control "+path,path,cp)
        need("exact original15 scope",c["scope"]==SCOPE and len(c["files"])==225 and len(c["modules"])==len(c["new_order"])==15)
        need("canonical original context",c["branch"]==BRANCH and c["canonical_commit"]=="18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e")
        need("old62 no native plan",len(c["old_order"])==len(c["dependencies"])==62 and c["dependency_compilations"]==c["dependency_replays"]==c["dependency_audits"]==0)
        need("unchanged caps",c["limits"]=={**LIMITS,"jobs":1})
        man=obj("frozen-inputs/payload_manifest.json");mp=pin(text("frozen-inputs/payload_manifest.json"))
        need("reviewed whole manifest",mp==p3(gate["manifest"])==c["payload_manifest"] and len(man["files"])==207)
        frozen={p[14:]:measured(p) for p in obs if p.startswith("frozen-inputs/")}
        archived_frozen_paths=set(frozen)
        copy_paths=set(obj("packet/evidence/OLD62_COPY_RECEIPT.json")["files"])
        need("archive frozen79 plus exact129 old copies",len(frozen)==79 and (set(man["files"])|{"payload_manifest.json"})-archived_frozen_paths==copy_paths and not archived_frozen_paths-set(man["files"])-{"payload_manifest.json"})
        for path in sorted(copy_paths): frozen[path]=measured("packet/"+path)
        need("reconstructed strict208 membership",set(frozen)==set(man["files"])|{"payload_manifest.json"} and len(frozen)==208)
        for path,d in man["files"].items(): need("frozen member "+path,frozen[path]==p3(d))
        tree,trees=tree_of(frozen)
        need("whole reviewed frozen Git tree",tree=="196e95ae56f88ff438ee3360ab83e6d877c29114")
        packet_paths={p[7:] for p in obs if p.startswith("packet/")}
        need("prepared226 membership",packet_paths==set(c["files"])|{"control.json"})
        for path,d in c["files"].items(): fileeq("prepared "+path,"packet/"+path,d)
        for key,path in [("source_plan","NEW20_FULL22_PLAN.json"),("accepted_inputs","ACCEPTED_OLD57_INPUTS.json"),("accepted_local_prefix5","ACCEPTED_LOCAL_PREFIX5.json"),("root_input_checks","ROOT_INPUT_CHECKS.json"),("current_accepted_api_bindings","CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json")]: fileeq("complete authority "+key,"packet/provenance/"+path,c[key])
        p5=obj("packet/provenance/ACCEPTED_LOCAL_PREFIX5.json");adraw=p5["root_admission"]["content"];ad=json.loads(adraw)
        need("genuine complete Root prefix5 admission",pin(adraw)==c["root_prefix_admission"]==p5["root_admission"]["pin"] and pin(adraw)["git_blob"]=="c0b64df5bc70ffe6b71574886aea09ec5d29011e")
        need("original prefix5 admitted",ad["status"]=="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL5TYPE_AXIOM" and ad["accepted_module_count"]==ad["accepted_full_endpoint_count"]==5 and ad["accepted_original_stage_count"]==15)
        need("whole original20 context",len(p5["original_order"])==20 and p5["remaining_order"]==c["new_order"] and len(p5["original_old_order"])==57)
        old=obj("packet/provenance/ACCEPTED_OLD57_INPUTS.json")
        need("old57 genuine context",len(old["modules"])==57 and old["old_native_processes"]==0 and old["status"]=="CURRENT_ACCEPTED_OBJECTS_COPY_ONLY_NO_NEW_NATIVE_EXECUTION")
        need("ordered old57 plus admitted5",c["old_order"]==old["old_order"]+p5["completed_order"] and len(set(c["old_order"]))==62)
        root5={m["module"]:m for m in ad["accepted_modules"]}
        need("same accepted5 witnesses",list(root5)==p5["completed_order"] and set(p5["modules"])==set(root5))
        copy=obj("packet/evidence/OLD62_COPY_RECEIPT.json")
        need("actual129 copy scope",copy["modules"]==c["old_order"] and len(copy["files"])==copy["selected_files"]==129 and copy["selected_traces"]==5)
        need("copy native0",copy["old_compilations"]==copy["old_replays"]==copy["old_audits"]==0 and copy["new_admission_by_copy_adapter"] is False and copy["root_prefix_admission"]==c["root_prefix_admission"])
        expected_copies={}
        for module in c["old_order"]:
            d=c["dependencies"][module]; a=old["modules"].get(module,p5["modules"].get(module))
            need("accepted source/object "+module,p3(a["source"])==d["source"] and p3(a["object"])==d["object"] and d["source_sha256"]==d["source"]["sha256"] and d["object_sha256"]==d["object"]["sha256"])
            if module in root5: need("Root actual accepted5 "+module,p3(root5[module]["source"])==d["source"] and p3(root5[module]["object"])==d["object"] and p3(root5[module]["result"])==d["original_result"] and d["root_admission"]==c["root_prefix_admission"])
            path="work/"+module.replace(".","/")
            for key,suffix in [("source",".lean"),("object",".olean")]: expected_copies[path+suffix]=d[key]
            if a.get("selected_trace") is not None: expected_copies[path+".trace"]=p3(a["selected_trace"])
            imports=inp["source_imports"][module]
            need("actual old source/import closure "+module,imports["pin"]==d["source"] and set(x for x in imports["literal_imports"] if x.startswith("P196."))<=set(c["old_order"]))
        need("exact129 paths",set(expected_copies)==set(copy["files"]) and len(expected_copies)==129)
        for path,d in expected_copies.items():
            need("copy receipt descriptor "+path,p3(copy["files"][path])==d)
            for prefix in ["packet/","preflight/","run/"]: fileeq("copied old "+prefix+path,prefix+path,d)
        return review_stages(inp,need,checks,raw,j,text,obj,measured,identity,c,cp,mp,tree,trees,gate,sr,authorities,col)
    except ReviewFailure as e:
        return {"schema":"p196-independent-hosted-suffix15-original-prefix2-review-v1","status":"FAIL_REVIEW_CHECK","failed_check":str(e),"check_count":len(checks),"checks":checks,"native_processes":0}

def review_stages(inp,need,checks,raw,j,text,obj,measured,identity,c,cp,mp,tree,trees,gate,sr,authorities,col):
    runtime=obj("runtime-provenance/runtime_manifest.json");exp=obj("runtime-provenance/export_receipt.json");hyd=obj("runtime-hydration.json")
    need("whole accepted runtime manifest",pin(text("runtime-provenance/runtime_manifest.json"))["sha256"]==c["runtime"]["manifest_sha256"]=="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9")
    need("whole accepted runtime export",pin(text("runtime-provenance/export_receipt.json"))["sha256"]==c["runtime"]["export_receipt_sha256"]=="76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be")
    need("same toolchain/checker",runtime["toolchain"]==exp["toolchain"]==c["toolchain"]=="leanprover/lean4:v4.19.0" and runtime["checker_commit"]==exp["checker_commit"]==c["checker_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f")
    runtime_files={r["path"]:r for r in runtime["files"]}
    for key,path in [("lean","runtime/toolchain/bin/lean"),("checker","runtime/checker/.lake/build/bin/lean4checker")]: need("exact runtime binary descriptor "+key,runtime_files[path]["type"]=="file" and runtime_files[path]["sha256"]==runtime[key+"_sha256"]==exp[key+"_sha256"]==c["runtime"][key+"_sha256"])
    need("actual hydration accepted artifact",hyd["status"]=="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and str(hyd["artifact_id"])=="17786433755" and str(hyd["workflow_run"])=="51633588102" and hyd["bundle_sha256"]==exp["bundle_sha256"] and hyd["manifest_sha256"]==c["runtime"]["manifest_sha256"] and hyd["export_receipt_sha256"]==c["runtime"]["export_receipt_sha256"])
    need("hydration5145/4672",hyd["records_verified"]==len(runtime["files"])==5145 and hyd["regular_files_verified"]==4672 and hyd["destination"]==RUNTIME.rstrip("/"))
    need("hydration no native credit",hyd["native_processes_launched"]==hyd["runtime_builds"]==hyd["p196_compilations"]==hyd["p196_replays"]==hyd["proof_acceptance_credit"]==0 and type(hyd["proof_acceptance_credit"]) is int and col["runtime_executables_present_in_this_archive"] is False)
    prep=obj("prepare-result.json");preflight=obj("preflight/result.json");job=obj("job-outcomes.json")
    need("actual prepare129 copied",prep["control"]==cp and prep["payload_manifest"]==c["payload_manifest"] and prep["actual_selected_old_files_hashed_and_copied"]==129 and prep["old_modules"]==62 and prep["native_processes"]==0 and prep["new_acceptance"] is False)
    need("preflight only data",preflight["status"]=="PREPARED_ONLY" and preflight["native_processes"]==preflight["old_native_stages"]==0 and preflight["new_acceptance"] is False)
    need("original workflow identity",job["commit"]==HEAD and str(job["run_id"])==RUN and str(job["run_attempt"])=="1" and job["ref"]=="refs/heads/"+BRANCH)
    need("job scope/no acceptance",job["scope"]==SCOPE and job["new_acceptance_by_this_record"] is False and job["collector_native_processes"]==job["provider_original_acquisitions"]==0)
    aggregate=obj("run/result.json");identity("aggregate",aggregate)
    need("aggregate failed after2",aggregate["status"]=="FAILED" and aggregate["native_processes"]==7 and aggregate["old_native_stages"]==0 and aggregate["new_order"]==c["new_order"] and len(aggregate["accepted_modules"])==2)
    need("exact successful prefix",c["new_order"][:2]==EXPECTED)
    need("failed third/later12",aggregate["failed_module"]==c["new_order"][2] and aggregate["uncompleted_modules"]==c["new_order"][2:])
    driver=measured("frozen-inputs/actual_paired_gate.py")
    need("original driver full hash",driver["bytes"]==14255 and driver["sha256"]=="51cedf92bb9ba76c5d1be380731550bc2f0a3bf1e307691c3663cef835ecaa40")
    proposed,endpoints,stages,previous,historical=review_modules(inp,need,text,obj,measured,identity,c,cp,sr,aggregate,driver)
    fd=c["modules"][2];directory="run/modules/02-"+fd["module"].split(".")[-1]
    fr=obj(directory+"/result.json");fc=obj(directory+"/evidence/compile.json");fl=text(directory+"/evidence/compile.log");fdep=obj(directory+"/evidence/dependency-reuse.json")
    identity("failed third",fr)
    need("third exact failed original",fr["status"]=="FAILED" and fr["native_processes_total"]==7 and fr["completed_records"]==[] and fc["exit_code"]==1 and fc["status"]=="FAIL" and fc["seconds"]==11.69350739699999)
    need("line401 failure/failed sorryAx preserved",pin(fl)["sha256"]==fc["log_sha256"]=="2d00201df49fa01754a670d17a38094f4f7ca8a6d4f1a61ba16db7ffbd588f89" and ".lean:401:38: error: no goals to be solved" in fl and fl.count(": error:")==1 and "sorryAx" in fl)
    need("failed third exact prior prefix",fdep["original_dependencies"]==c["dependencies"] and fdep["accepted_prior_targets"]==previous and fc["dependency_reuse_sha256"]==pin(text(directory+"/evidence/dependency-reuse.json"))["sha256"])
    for i,module in enumerate(c["new_order"]):
        op="run/work/"+module.replace(".","/")+".olean";tp="run/work/"+module.replace(".","/")+".trace";d=f"run/modules/{i:02d}-"+module.split(".")[-1]
        need("new object presence "+module,inp["presence"][op]==(i<2) and (op in inp["observations"])==(i<2))
        need("optional trace absent "+module,inp["presence"][tp] is False and tp not in inp["observations"])
        for stage in ["compile","replay","audit"]:
            path=d+"/evidence/"+stage+".json";present=i<2 or (i==2 and stage=="compile")
            need("stage presence "+module+"/"+stage,inp["presence"][path]==present and (path in inp["observations"])==present)
        need("module result presence "+module,inp["presence"][d+"/result.json"]==(i<3))
    need("only seven native receipts",sum(p.startswith("run/modules/") and p.endswith(("/compile.json","/replay.json","/audit.json")) for p in inp["observations"])==7)
    need("proposed2/full3/6",len(proposed)==2 and len(endpoints)==3 and len(stages)==6)
    return finish(inp,checks,col,c,cp,mp,tree,trees,proposed,endpoints,stages,previous,historical,runtime,measured,text,fd,directory,fc,fl)

def review_modules(inp,need,text,obj,measured,identity,c,cp,sr,aggregate,driver):
    previous=[];proposed=[];endpoints=[];stages=[];historical=[]
    reviewed={(x["module"],x["endpoint"]):x for x in sr["complete_twenty_two_endpoint_table"]}
    need("prior full22 intended table",len(reviewed)==22)
    for i,d in enumerate(c["modules"][:2]):
        module=d["module"];leaf=module.split(".")[-1];directory=f"run/modules/{i:02d}-{leaf}";r=obj(directory+"/result.json")
        source=text("packet/"+d["source_path"]);audit=text("packet/"+d["audit_path"]);sp=pin(source);ap=pin(audit)
        opath="run/work/"+module.replace(".","/")+".olean";op=measured(opath)
        depraw=text(directory+"/evidence/dependency-reuse.json");dep=json.loads(depraw)
        meta=obj("packet/"+d["metadata_path"]);identity(module,r)
        need("full successful3 stages "+module,r["status"]==SUCCESS and r["native_processes"]==3 and r["dependency_compilations"]==r["dependency_replays"]==0 and len(r["records"])==3)
        aggregate_result=aggregate["accepted_modules"][i]
        need("aggregate exact original result "+module,set(aggregate_result)-set(r)=={"result_path","result_sha256"} and {k:v for k,v in aggregate_result.items() if k not in {"result_path","result_sha256"}}==r and aggregate_result["result_path"]==directory[4:]+"/result.json" and aggregate_result["result_sha256"]==measured(directory+"/result.json")["sha256"])
        need("exact module control/current index "+module,obj(directory+"/evidence/control.json")==d and d["index"]==i and d["original_index"]==i+5)
        need("current source matches565 authority "+module,sp==sr["all_twenty_source_inventory"][module] and sp["sha256"]==d["source_sha256"]==r["source_sha256"] and sp["bytes"]==d["source_bytes"] and sp["git_blob"]==d["source_git_blob"])
        need("actual source authority "+module,r["original_source_authority"]==d["source_origin"] and r["canonical_source"]==d["canonical_source"] and p3(d["canonical_source"])==sp)
        need("source/context authority "+module,r["source_plan"]==c["source_plan"] and r["accepted_inputs"]==c["accepted_inputs"])
        need("result raw control/driver "+module,r["control_sha256"]==cp["sha256"] and r["driver_sha256"]==driver["sha256"])
        need("executed source full bytes "+module,measured("run/"+d["source_path"])==sp)
        need("actual full audit bytes "+module,ap["sha256"]==d["audit_sha256"]==r["audit_sha256"] and ap["bytes"]==d["audit_bytes"] and ap["git_blob"]==d["audit_git_blob"] and measured(directory+"/ImportedAudit.lean")==ap)
        need("raw metadata/full types retained "+module,meta["module"]==module and meta["endpoints"]==d["endpoints"] and meta["audit"]==ap and meta["type_examples"]==d["type_examples"] and meta["audit_header"]==d["audit_header"])
        historical.append({"module":module,"metadata":measured("packet/"+d["metadata_path"]),"historical_metadata_source":meta["source"],"current_source":sp,"metadata_source_is_current":meta["source"]==sp})
        need("full endpoint count "+module,d["full_endpoint_count"]==len(d["endpoints"])==len(d["type_examples"])==r["full_type_examples"] and r["endpoints"]==d["endpoints"] and r["explicit_type_examples"]==d["type_examples"])
        rendered=d["audit_header"]+"\n".join(d["type_examples"])+"\n"+"".join("#print axioms "+e+"\n" for e in d["endpoints"])
        need("full literal audit renderer "+module,d["original_audit_layout"]=="batched" and d["audit_query_order"]=="examples_then_queries" and rendered==audit)
        need("source-local autoImplicit/heartbeat "+module,"set_option autoImplicit false" in source and "set_option maxHeartbeats 4000000" in source and "set_option autoImplicit false" in audit)
        need("literal imports old/prior only "+module,inp["source_imports"][module]["literal_imports"]==d["imports"] and set(d["imports"])<=set(c["old_order"]+c["new_order"][:i]))
        need("full62 snapshot/prior chain "+module,dep["original_dependencies"]==c["dependencies"] and dep["accepted_prior_targets"]==previous and dep["dependency_compilations"]==dep["dependency_replays"]==0)
        need("actual new object "+module,op["sha256"]==r["object_sha256"] and op["bytes"]==r["object_bytes"] and op["bytes"]>0)
        for e,example in zip(d["endpoints"],d["type_examples"]):
            prior=reviewed[(module,e)]
            need("whole intended type "+e,prior["full_type_example"]==example and prior["audit_pin"]==ap and prior["source_current_pin"]==sp and re.match(r"^\s*example\s",example) is not None and ":=" in example)
            need("standard axioms "+e,r["axioms"][e]==STANDARD)
            endpoints.append({"module":module,"endpoint":e,"full_type_example":example,"source":sp,"audit":ap,"object":op,"axioms":STANDARD})
        need("axioms exact endpoint set "+module,set(r["axioms"])==set(d["endpoints"]))
        for k,stage in enumerate(["compile","replay","audit"]):
            rp=directory+"/evidence/"+stage+".json";lp=directory+"/evidence/"+stage+".log";record=obj(rp);log=text(lp)
            commands={"compile":[LEAN,"-DwarningAsError=true","-j1","-o",WORK+"/"+module.replace(".","/")+".olean",WORK+"/"+module.replace(".","/")+".lean"],"replay":[CHECKER,"-v",module],"audit":[LEAN,"-DwarningAsError=true","-j1",RUNROOT+f"/modules/{i:02d}-{leaf}/ImportedAudit.lean"]}
            need("original receipt equality "+module+"/"+stage,record==r["records"][k] and record["stage"]==stage)
            need("original stage success "+module+"/"+stage,record["exit_code"]==0 and record["status"]=="PASS" and 0<=record["seconds"]<=1200)
            need("exact command/path/caps "+module+"/"+stage,record["command"]==commands[stage] and record["cwd"]==record["LEAN_PATH"]==WORK and record["LEAN_NUM_THREADS"]=="1" and record["limits"]==LIMITS)
            need("stage source/audit/object "+module+"/"+stage,record["source_sha256"]==sp["sha256"] and record["audit_source_sha256"]==ap["sha256"] and record["object_sha256"]==op["sha256"] and record["object_bytes"]==op["bytes"])
            need("stage log/dependency "+module+"/"+stage,record["log_sha256"]==pin(log)["sha256"] and record["dependency_reuse_sha256"]==pin(depraw)["sha256"])
            if stage!="compile": need("same object before/after "+module+"/"+stage,record["input_object_sha256"]==record["object_sha256"])
            if stage=="replay": need("literal checker stdout "+module,log=="replaying "+module+"\n")
            else:
                matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
                axioms={name:[s.strip() for s in values.split(",")] for name,values in matches}
                rest=re.sub(r"'[^']+' depends on axioms:\s*\[[^\]]*\]","",log).strip()
                need("actual full standard-only stdout "+module+"/"+stage,axioms==r["axioms"] and len(matches)==d["full_endpoint_count"] and not rest and "sorryAx" not in log)
            stages.append({"module":module,"stage":stage,"receipt_path":rp,"receipt":measured(rp),"log_path":lp,"log":measured(lp),"record":record})
        resultpin=measured(directory+"/result.json")
        proposed.append({"module":module,"current_index":i,"original20_index":d["original_index"],"source":sp,"source_origin":d["source_origin"],"source_path":"run/"+d["source_path"],"audit":ap,"audit_path":directory+"/ImportedAudit.lean","object":op,"object_path":opath,"result":resultpin,"result_path":directory+"/result.json","endpoints":d["endpoints"],"full_type_examples":d["type_examples"],"original_result":r,"dependency_snapshot":pin(depraw),"prior_targets":previous.copy(),"literal_imports":d["imports"]})
        previous.append({"module":module,"source_sha256":sp["sha256"],"object_sha256":op["sha256"],"result_sha256":resultpin["sha256"]})
    return proposed,endpoints,stages,previous,historical

def finish(inp,checks,col,c,cp,mp,tree,trees,modules,endpoints,stages,previous,historical,runtime,measured,text,failed,directory,record,log):
    findings=[
        "The genuine completed prefix is two modules/full3/six original stages. This independent review is a proposal; Root final admission is separate.",
        "The original aggregate remains FAILED after its third module's sole compile. Actual native count7 includes six successful prefix stages and one failed compile.",
        "All640 ZIP members were fully CRC-read and compared with extracted bytes and Root's extraction manifest; all original partial evidence is preserved.",
        "Original ZIP111059718/SHA95e83fd72057669fad09c62ce79792e9a257e51d93bb5cf4dbef1fcbefa75331 and Library custody are bound; Root intake remains ZIP1/LOG0 closed.",
        "Both successful object bodies were read completely from original ZIP and extraction. Computed object Git identities do not claim reviewer publication of those objects.",
        "The1558373-byte original control is identical in packet/preflight/run and equals the exact previously reviewed hosted control3550fc73.",
        "The whole208-file payload and Git tree reconstruct exactly from79 archived frozen files plus129 exact packet old-copy bodies. Prior1393 hosted-controller and565 source reviews are reused by complete immutable report pins.",
        "All129 selected old files were hashed across packet, preflight and native run work. All62 old modules remain copy-only with zero old native stages.",
        "The exact earlier Root prefix5 admission c0b64 is retained whole; no earlier accepted module is re-admitted or rerun here.",
        "FirstFourQCover uses current03ab repaired source. Its preserved ENDPOINTS source pin is historical and is explicitly distinguished from the current source.",
        "UniformFirstFourTransition is unchanged at its original18e source authority.",
        "All three full literal endpoint types match the prior complete22-endpoint review and the actual compiled imported audits; no weakened #check substitute is used.",
        "All six commands retain8GiB/1200s/thread1. Compile/audit use warningAsError; autoImplicit false remains a source-local option rather than an invented command flag.",
        "Replay and audit receipts bind the same actual object before and after. All six complete stage receipts and logs are preserved.",
        "Successful compile/audit logs contain exactly the declared axioms propext, Classical.choice and Quot.sound.",
        "The failed third log's sorryAx and line401 redundant-tactic diagnostic remain failed evidence only; no third object/replay/audit is credited.",
        "The full62 dependency snapshot and earlier-target chain match in both successes and the subsequent failed compile.",
        "The later12 modules have no native receipts or objects. All15 new optional trace files are explicitly absent.",
        "Hosted runtime identity is bound through exact original hydration/export/manifest records and reviewed guards. Hosted runtime executables are not in this proof archive and were not newly read by this reviewer.",
        "The pure checker replays saved exact texts and full-read observations. It does not repeat compilation, object replay, archive acquisition or fresh binary reads.",
        "Reviewer native/provider-original/network/ref actions and acceptance-count changes are all zero.",
        "The first reviewer harness assumed all208 payload files were physically under frozen-inputs; the archive instead stores79 there plus129 identical selected old files in packet. That failed assumption/program/report is preserved; no original evidence or controller bytes changed.",
        "A second reviewer-only schema assumption treated runtime proof_acceptance_credit as boolean false; its literal saved value is integer0. The final checker requires that exact numeric zero; the original receipt is unchanged.",
        "The aggregate embeds each entire successful result plus exactly result_path/result_sha256. The final checker verifies the whole result and both added bindings; a first exact-object-equality assertion was corrected with its failed harness preserved.",
        "The original expanded example begins with example followed by a newline. The final syntactic check accepts Lean whitespace while still requiring whole-byte equality to the independently reviewed type; the earlier space-only reviewer assertion is preserved.",
    ]
    return {"schema":"p196-independent-hosted-suffix15-original-prefix2-review-v1",
      "status":"PASS_ORIGINAL_PREFIX_TWO_FULL_THREE_PENDING_ROOT_ADMISSION",
      "reviewer":"/root/verification_route","controller_author":"/root/support_witness_lean","root_original_intake_owner":"/root","correction_required":False,
      "input":pin(json.dumps(inp,ensure_ascii=False,indent=2)+"\n"),
      "original_identity":{"source_commit":HEAD,"run_id":RUN,"attempt":1,"job_id_from_root_handoff":"160796232128","branch":BRANCH,"environment":"ROOT_OWNED_GITHUB_ACTIONS"},
      "archive":col["archive"],"library":{"file_id":col["library_file_id"],"version":0},"whole_archive_files":640,"whole_archive_uncompressed_bytes":349847783,
      "original_provider_counters":col["original_provider_counters_from_root"],"control":cp,"payload_manifest":mp,"payload":{"files":208,"tree":tree,"trees_including_root":len(trees)},
      "prior_authorities":{name:dict(zip(PIN_KEYS,pp)) for name,pp in AUTH.items()},"original_scope":SCOPE,
      "proposed_module_count":2,"proposed_full_endpoint_count":3,"proposed_original_stage_count":6,"original_native_process_count":7,"old_native_processes":0,
      "proposed_modules":modules,"full_endpoint_table":endpoints,"original_stage_table":stages,"reuse_descriptors":previous,
      "old_order":c["old_order"],"old_dependencies":c["dependencies"],"old_copy_receipt":pin(text("packet/evidence/OLD62_COPY_RECEIPT.json")),"prior_root_prefix5_admission":c["root_prefix_admission"],
      "historical_metadata_source_distinction":historical,
      "runtime":{"manifest":pin(text("runtime-provenance/runtime_manifest.json")),"export_receipt":pin(text("runtime-provenance/export_receipt.json")),"hydration":pin(text("runtime-hydration.json")),"compiler_sha256":runtime["lean_sha256"],"checker_sha256":runtime["checker_sha256"],"toolchain":runtime["toolchain"],"checker_commit":runtime["checker_commit"],"fresh_hosted_runtime_binary_reads":0},
      "preserved_failure":{"module":failed["module"],"result":measured(directory+"/result.json"),"compile_receipt":measured(directory+"/evidence/compile.json"),"raw_compile_log":measured(directory+"/evidence/compile.log"),"log_text":log,"compile_record":record,"new_object":"ABSENT","replay":"ABSENT","audit":"ABSENT","later_unattempted":c["new_order"][3:]},
      "aggregate_original":{"pin":measured("run/result.json"),"status":"FAILED","completed_prefix":EXPECTED},
      "check_count":len(checks),"checks":checks,"findings_count":len(findings),"findings":findings,
      "execution":{"mode":"ACTUAL_LOCAL_PYTHON_DATA_REVIEW","native_processes":0,"provider_original_acquisitions":0,"network_requests":0,"ref_actions":0,"new_acceptance":False},"root_final_admission_required":True}

if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("inputs",type=Path);parser.add_argument("output",type=Path);args=parser.parse_args()
    report=review(json.loads(args.inputs.read_text()));data=(json.dumps(report,ensure_ascii=False,indent=2)+"\n").encode();args.output.write_bytes(data)
    print(json.dumps({"status":report["status"],"checks":report["check_count"],"failed_check":report.get("failed_check"),**pin(data)}))
    if report["status"].startswith("FAIL"):raise SystemExit(1)
