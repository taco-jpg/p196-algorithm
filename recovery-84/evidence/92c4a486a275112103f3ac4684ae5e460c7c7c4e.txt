#!/usr/bin/env python3
"""Exact retained-source barrier plus current suffix; no historical replay credit."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
PACKAGE=Path(__file__).resolve().parent
BOOTSTRAP_PIN={"bytes":4832,"sha256":"bdd73231017c7e879e5cab1747dfb79440348cac5380606ca753d4f29aeddbae","git_blob":"4f8f3f21d69ddaebb4d2145b91b1d27ffd8d9913"}
TRANSPORT_PIN={"bytes":23470,"sha256":"8bd17c39f280eae6bdca3be217c25ab091db62b8bb733e5fb9ea2a6f5a138c4d","git_blob":"b4a61b442e6b8502b2c762e76921259795f0262b"}
def bootstrap():
    p=PACKAGE/"resume_bootstrap.py";raw=p.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if p.is_symlink() or actual!=BOOTSTRAP_PIN:raise ValueError("Whole resumed bootstrap")
    spec=importlib.util.spec_from_file_location("resume_core_bootstrap",p);value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,K=B.C,B.P,B.S,B.K
T=B.local_module("resume_transport.py",TRANSPORT_PIN)
same=K.same
SOURCE_MODE="VALIDATE_RETAINED_PREFIX_COMPILE_CURRENT_SUFFIX"
WORKFLOW="Resume current 7768 native verification"
WORKFLOW_PATH=".github/workflows/p196-resume-current7768.yml"
COUNTS=K.COUNTS
RESOURCE=K.RESOURCE
def source_selection(config,files,queries,oldconfig,oldfiles,oldroot,selection,original):
    C.need(config["schema"]=="p196.resume7768.configuration.v1" and config["mode"]==SOURCE_MODE,"Explicit resumed source domain")
    same(C.pin(C.encoded(oldconfig)),selection["configuration"],"Whole literal original clean configuration")
    same(C.pin(C.encoded(oldfiles)),selection["inventory"],"Whole literal original clean inventory")
    same(C.pin(C.encoded(oldroot)),selection["Root_input"],"Whole genuine original clean Root input")
    same(oldroot["source"],oldconfig["source"],"Original Root source remains original")
    same(oldroot["configuration"],selection["configuration"],"Original Root configuration remains original")
    same(oldroot["controls"],selection["controls"],"Original Root controls remain original")
    same(selection["source"],oldconfig["source"],"One exact original source104")
    K.source_selection(oldconfig,oldfiles,queries,original)
    same(config["current_runtime"],B.CURRENT_RUNTIME_DESCRIPTOR,"Separately pinned current branch-only Runtime")
    C.need(config["branch"]=="organization/physical-reorganization-checkpoint-35" and oldconfig["branch"]=="organization/synthetic-migration-fixtures-01"
           and selection["provider"]["GITHUB_REF"]=="refs/heads/organization/synthetic-migration-fixtures-01","Current and original branch identities remain distinct")
    B.current_shared_manifest();B.B.shared_manifest()
    for name in ("counts","resource_policy","object_bounds","literal_shared_manifest","original_public_input","queries"):
        same(config[name],oldconfig[name],"Literal current domain or resource "+name)
    same(config["resource_policy"],original["resource_policy"],"Every unchanged process bound")
    same(config["original_inventory"],selection["inventory"],"Exact old inventory selector")
    same(config["original_configuration"],selection["configuration"],"Exact old configuration selector")
    same(config["original_Root"],selection["Root_input"],"Exact old Root selector")
    same(config["retained_selection"],C.pin(C.encoded(selection)),"Whole retained-prefix selection")
    same(config["original_schedule"],selection["schedule"],"Literal complete original36 schedule")
    same(C.pin(C.encoded(files)),config["current_inventory"],"Whole current8477 native inputs")
    C.need(set(files)==set(oldfiles) and len(files)==8477,"No removed or expanded verification input")
    change=config["source_change"];name=change["path"]
    C.need(name=="lean/P196/Boundaries/SevenStep/ScalarHierarchy/WidthOne.lean"
           and change["module"]=="P196.Boundaries.SevenStep.ScalarHierarchy.WidthOne"
           and change["owning_partition"]==4 and change["operation"]=="M"
           and change["before_token"]=="first" and change["after_token"]=="solve"
           and change["headers_imports_queries_literal"] is True,"Exact reviewed one-token source repair")
    same(oldfiles[name],{"mode":"100644","identity":change["before"]},"Exact repaired original source")
    same(files[name],{"mode":"100644","identity":change["after"]},"Exact repaired current source")
    C.need(change["before"]["bytes"]==change["after"]["bytes"]==3753,"Literal source length and schedule weight")
    for path in files:
        if path!=name:same(files[path],oldfiles[path],"Every other current native input remains literal")
    modules=S.module_pins(files);C.need(len(modules)==7768,"Complete7768 current module identities")
    for row in queries:same(row["source"],modules[row["module"]],"Every current query source remains exact")
    C.need(change["module"] not in {r["module"] for r in queries},"WidthOne is outside the fixed1031 added-query domain")
    descriptor=config["source"];C.need(set(descriptor)=={"commit","tree","lean_tree","P196_tree","files"}
       and all(isinstance(descriptor[k],str) and re.fullmatch(r"[0-9a-f]{40}",descriptor[k]) for k in ("commit","tree","lean_tree","P196_tree"))
       and descriptor["files"]==oldconfig["source"]["files"]==146904,"Exact isolated complete source104 child")
    for key,want in (("retained_compilations",871),("fresh_compilations",6897),("fresh_replays",7768),
                     ("fresh_public_queries",1031),("retained_prefix_fresh_queries",9),("selected_original_archives",4),
                     ("remaining_compilation_batches",32),("inherited_replay_credit",0)):
        same(config[key],want,"Exact resumed scope "+key)
    C.need(config["Root_grant"] is None and config["native_acceptance"] is False
           and selection["Root_archive_grants"] is None and selection["native_acceptance"] is False,
           "Static sources grant no requests or native acceptance")
    return {"modules":modules,"changed_path":name,"retained_compilations":871,"fresh_compilations":6897,"inherited_replay_credit":0}

bounded_json=K.bounded_json
ordinary_census=K.ordinary_census
payload_objects=K.payload_objects
complete_native_calls=K.complete_native_calls
validate_queries=K.validate_queries
query_rows=K.query_rows
type_audit=K.type_audit
safe_relative=K.safe_relative
PROVIDER_KEYS=K.PROVIDER_KEYS


def source_bridge(state,schedule,config,selection,oldfiles):
    same(C.pin(C.encoded(schedule)),selection["schedule"],"Byte-identical complete36 partition schedule")
    same(schedule["module_owners"][config["source_change"]["module"]],4,"Repaired module belongs only to failed common04")
    prefix=set().union(*(set(S.part(schedule,i)["targets"]) for i in range(4)))
    C.need(len(prefix)==871 and config["source_change"]["module"] not in prefix,"All871 retained sources remain literal")
    modules=dict(state["modules_sha256"]);modules[config["source_change"]["module"]]=config["source_change"]["before"]["sha256"]
    same(modules,{m:p["sha256"] for m,p in S.module_pins(oldfiles).items()},"Exact inverse of one changed module hash")
    oldhash=hashlib.sha256(json.dumps({"modules":dict(sorted(modules.items())),"registry":state["registry_sha256"],
                                   "toolchain":selection["runtime_key"]["toolchain"]},sort_keys=True).encode()).hexdigest()
    same(oldhash,selection["source_key"]["source_tree_sha256"],"Literal original module/registry/toolchain source key")
    C.need(all(set(state["graph"][m])<=prefix for m in prefix),"Retained prefix is dependency closed")
    return {"schema":"p196.resume7768.source-correspondence.v1","old_source":selection["source_key"],
      "current_source":{"snapshot":{k:config["source"][k] for k in ("commit","tree","lean_tree")},
        "input_inventory":config["current_inventory"],"source_tree_sha256":state["source_tree_sha256"],"module_count":7768},
      "change":config["source_change"],"schedule":selection["schedule"],"retained_modules":sorted(prefix),
      "retained_compilations":871,"fresh_compilations_required":6897,"fresh_replays_required":7768,
      "fresh_public_queries_required":1031,"inherited_replay_credit":0}
def root_authority(root,config,manifest_pin,config_pin,provider,selection):
    fields={"schema","mode","repository","branch","workflow","workflow_path","run_number","attempt","ci_parent","ci_tree","ci_files",
      "source","configuration","controls","retained_selection","retained_compilations","fresh_compilations","fresh_replays",
      "fresh_public_queries","literal_audits","original_archive_grants","inherited_replay_credit","final_repository_acceptance"}
    C.need(type(root) is dict and set(root)==fields and root["schema"]=="p196.resume7768.Root-input.v1"
           and root["mode"]==SOURCE_MODE,"Genuine externally pinned resumed Root input")
    for k in ("ci_parent","ci_tree"):C.need(isinstance(root[k],str) and re.fullmatch(r"[0-9a-f]{40}",root[k]),"Exact CI authority "+k)
    C.need(type(root["ci_files"]) is int and root["ci_files"]>0,"Actual complete current CI count")
    for k,v in (("source",config["source"]),("configuration",config_pin),("controls",manifest_pin),("retained_selection",config["retained_selection"])):
        same(root[k],v,"Exact Root selected "+k)
    C.need(root["repository"]==config["repository"]==provider["GITHUB_REPOSITORY"]
       and root["branch"]==config["branch"] and provider["GITHUB_REF"]=="refs/heads/"+root["branch"]
       and root["workflow"]==provider["GITHUB_WORKFLOW"]==WORKFLOW and root["workflow_path"]==WORKFLOW_PATH
       and provider["GITHUB_EVENT_NAME"]=="push","Exact resumed workflow provider")
    for key,env in (("run_number","GITHUB_RUN_NUMBER"),("attempt","GITHUB_RUN_ATTEMPT")):
        C.need(type(root[key]) is int and root[key]>0 and str(root[key])==os.environ.get(env),"Exact actual selected run counter")
    for k,want in (("retained_compilations",871),("fresh_compilations",6897),("fresh_replays",7768),
                   ("fresh_public_queries",1031),("literal_audits",5),("inherited_replay_credit",0)):
        same(root[k],want,"Exact runtime scope "+k)
    T.archive_grants(root,selection);C.need(root["final_repository_acceptance"] is False,"No final acceptance from selection")
    return root
def old_delivery(selection):
    provider=selection["provider"]
    return {"schema":"p196.public-full.shared-artifact-delivery.v1","repository":provider["GITHUB_REPOSITORY"],
      "head":provider["GITHUB_SHA"],"run_id":provider["GITHUB_RUN_ID"],"attempt":provider["GITHUB_RUN_ATTEMPT"],
      "parts":[{"partition":p["partition"],"producer_job":p["job_name"],"artifact_id":str(p["artifact"]["id"]),
                "artifact_digest":p["artifact"]["sha256"],"artifact_name":p["artifact"]["name"]} for p in selection["parts"]]}
def validate_retained_products(products,acquisition,selection,root,schedule,runtime_key,oldfiles,queries,toolchain,caps):
    same(runtime_key,selection["runtime_key"],"Exact compiler/library/flags/runtime before any retained-object restore")
    custody=T.validate_closed_acquisitions(acquisition,selection,root)
    for part in selection["parts"]:
        directory=Path(products)/part["artifact"]["name"]
        C.match(directory/"manifest.json",part["manifest"],S.MANIFEST_CAP)
    barrier=K.validate_prefix(products,schedule,4,selection["source_key"],runtime_key,selection["provider"],caps,
        old_delivery(selection),selection["Root_input"],selection["controls"],selection["configuration"],oldfiles,queries,toolchain)
    C.need(len(barrier["modules"])==871 and barrier["query_modules"]==3 and barrier["public_queries"]==9,
           "Complete original871 compilation/9 query evidence without replay promotion")
    for part in selection["parts"]:
        directory=Path(products)/part["artifact"]["name"];_,manifest=K.bounded_json(directory/"manifest.json",S.MANIFEST_CAP)
        _,members=K.bounded_json(Path(acquisition)/("part%02d"%part["partition"])/"MEMBERS.json")
        expected={"manifest.json":part["manifest"]}
        expected.update({"payload/"+n:r["identity"] for n,r in manifest["files"].items()})
        expected.update({"evidence/"+n:p for n,p in manifest["clean_proof"]["evidence"].items()})
        same(members["files"],expected,"Every originally scanned archive member equals complete validated producer")
    return barrier,custody

def validate_current_evidence(directory,manifest,queries,schedule,index,source,runtime_key,provider,
                      root_pin,controls_pin,configuration_pin,files,toolchain,bridge_pin):
    clean=manifest.get("resume_proof")
    fields={"schema","configuration","controls","Root_input","evidence","objects",
            "original_endpoint_requests","historical_object_reuse","inherited_replay_credit","retained_bridge"}
    C.need(isinstance(clean,dict) and set(clean)==fields
           and clean["schema"]=="p196.resume7768.same-run-compile-proof.v1","Explicit clean product proof")
    for name,pin in (("configuration",configuration_pin),("controls",controls_pin),("Root_input",root_pin),("retained_bridge",bridge_pin)):
        same(clean[name],pin,"Current clean product "+name)
    C.need(all(type(clean[k]) is int and clean[k]==0 for k in ("original_endpoint_requests","inherited_replay_credit"))
           and type(clean["historical_object_reuse"]) is int and clean["historical_object_reuse"]==871,
           "Only explicitly revalidated871 imports; no worker requests or inherited replay credit")
    evidence=Path(directory)/"evidence";census=ordinary_census(evidence)
    same(census,clean["evidence"],"Every complete original current producer evidence body")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["schema"]=="p196.resume7768.execution.v1" and execution["status"]=="PASSED_CURRENT_SUFFIX_BATCH_ONLY"
           and execution["mode"]=="compile" and type(execution["partition"]) is int and execution["partition"]==index
           and execution["final_cleanup"]=={"killed":[],"remaining":{}}
           and isinstance(execution["elapsed_seconds"],(int,float)) and 0<=execution["elapsed_seconds"]<=20880,
           "Successful complete bounded fresh producer")
    for key in PROVIDER_KEYS:C.need(execution["provider"][key]==provider[key],"Same clean producer provider "+key)
    C.need(execution["provider"]["GITHUB_JOB"]==S.job(index),"Actual exact clean producer job")
    for key,want in (("source",source),("Root_input",root_pin),("resume_controls",controls_pin),("retained_bridge",bridge_pin),
                     ("historical_endpoint_requests",0),("historical_object_reuse",871),("inherited_replay_credit",0),
                     ("fresh_compiled_modules",len(S.part(schedule,index)["targets"]))):
        same(execution[key],want,"Complete clean producer execution "+key)
    seen_phases=set()
    for phase in execution["phases"]:
        C.need(phase["receipt"] not in seen_phases and phase["status"]=="PASSED","All producer phases passed exactly once")
        seen_phases.add(phase["receipt"]);safe_relative(phase["receipt"])
        C.need(re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+/receipt\.json",phase["receipt"]),"Exact phase receipt path")
        receipt=evidence/phase["receipt"];C.match(receipt,phase["identity"],1048576)
        _,row=bounded_json(receipt,1048576);C.successful(row)
        for stream in ("stdout","stderr"):
            C.match(receipt.parent/(stream+".log"),{k:row["streams"][stream][k] for k in ("bytes","sha256","git_blob")},67108864)
    build=[p for p in execution["phases"] if p["name"]=="public-shared-compile"]
    C.need(len(build)==1,"One actual fresh scheduled build phase")
    same(bounded_json(evidence/build[0]["receipt"],1048576)[1],manifest["compile_command"],
         "Whole original compiler phase equals the product manifest")
    C.match(evidence/"source-rules.json",execution["source_rules"],16777216)
    _,rules=bounded_json(evidence/"source-rules.json")
    C.need(rules["status"]=="passed" and rules["mode"]=="rules-only" and rules["errors"]==[]
           and rules["source_tree_sha256"]==source["source_tree_sha256"]
           and rules["source_modules_sha256"]=={m:p["sha256"] for m,p in S.module_pins(files).items()}
           and all(rules["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),
           "Complete literal producer source preflight grants no native acceptance")
    for name in ("inputs-before.json","inputs-after.json"):
        _,row=bounded_json(evidence/name)
        same(row["source"],source,"Producer exact source before and after")
        same(row["files"],files,"Every selected native input unchanged")
    C.need(bounded_json(evidence/"inputs-after.json")[1]["unchanged"] is True,"Actual after-input observation")
    for name in ("resume-controls-before.json","resume-controls-after.json"):
        _,row=bounded_json(evidence/name)
        same(row["controls"],controls_pin,"Complete current control check")
        same(row["Root_input"],root_pin,"Complete genuine source selection check")
        same(C.pin(C.encoded({"schema":"p196.resume7768.control-files.v1","files":row["files"]})),controls_pin,
             "All measured control bodies reconstruct the exact selected manifest")
    _,runtime=bounded_json(evidence/"runtime-preparation.json")
    same(runtime["runtime_key"],runtime_key,"Same current official runtime family")
    same(C.pin(C.encoded(runtime["context_body"])),runtime["context"],"Whole native context")
    same(runtime["context_body"],manifest["native_context"],"Whole producer compilation context")
    calls,all_calls=complete_native_calls(evidence,runtime)
    same(calls,manifest["compiled_calls"],"All original compilation calls, no abbreviated manifest projection")
    S.validate_calls(calls,runtime["context_body"],schedule,index,source,runtime_key,S.module_pins(files))
    types=validate_queries(evidence,queries,schedule,index,execution,runtime,all_calls)
    objects=payload_objects(Path(directory)/"payload",S.part(schedule,index)["targets"],toolchain)
    same(objects,clean["objects"],"Every delivered object, trace and replay key")
    _,recorded=bounded_json(evidence/"current-owned-objects.json")
    same(recorded,objects,"Producer before-query and after-query object family")
    return {"execution":C.file_pin(evidence/"execution.json"),"evidence":C.pin(C.encoded(census)),
            "queries":types,"objects":objects,"original_endpoint_requests":0,"inherited_replay_credit":0}

def validate_retained_queries(evidence,queries,schedule,execution,runtime,all_calls):
    evidence=Path(evidence);raw,body=bounded_json(evidence/"public-types-and-axioms.json")
    same(C.pin(raw),execution["public_type_and_axiom_queries"],"Whole current-batch public query proof")
    expected=[(i,row) for i,row in enumerate(queries) if schedule["module_owners"][row["module"]]<4];records=body["records"]
    C.need(body["schema"]=="p196.resume7768.retained-public-queries.v1" and body["partitions"]==[0,1,2,3]
           and isinstance(records,list) and len(records)==len(expected),"Exact current-batch query domain")
    total=0
    for record,(ordinal,row) in zip(records,expected):
        for key,want in (("index",ordinal),("module",row["module"]),("source",row["source"]),
                         ("query",C.pin(type_audit(row))),("public_names",row["public_declarations"])):
            same(record[key],want,"Whole current public query "+key)
        querypath=evidence/"query-sources"/("Types%03d.lean"%ordinal)
        C.need(querypath.read_bytes()==type_audit(row),"Literal whole #check and #print axioms source")
        matches=[p for p in execution["phases"] if p["name"]=="public-types-%03d"%ordinal]
        C.need(len(matches)==1,"One actual complete query phase")
        phase=matches[0];safe_relative(phase["receipt"]);receipt=evidence/phase["receipt"]
        C.match(receipt,phase["identity"],1048576);_,observed=bounded_json(receipt,1048576)
        same(observed,record["phase"],"Whole query phase receipt");C.successful(observed)
        C.need(len(observed["argv"])==4 and observed["argv"][:3]==["lake","env","lean"]
               and Path(observed["argv"][3]).name=="Types%03d.lean"%ordinal,"Literal strict query invocation")
        streams=[]
        for stream in ("stdout","stderr"):
            identity={k:observed["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
            path=receipt.parent/(stream+".log");C.match(path,identity,67108864);streams.append(path.read_bytes())
        same(C.observe_axioms(b"".join(streams),row["public_declarations"]),record["observed_axioms"],
             "Every complete current query output and permitted axiom")
        matching=[c for c in all_calls if c["metadata"]["original_arguments"]==[observed["argv"][3]]]
        C.need(len(matching)==1 and matching[0]["metadata"]["compilation_module"] is None,
               "One bounded native query call without P196 recompilation")
        C.successful(matching[0]);same(matching[0]["metadata"]["context"],runtime["context"],"Current native query context")
        total+=len(record["public_names"])
    C.need(type(body["modules"]) is int and body["modules"]==len(expected)
           and type(body["public_queries"]) is int and body["public_queries"]==total,"Exact current query accounting")
    C.need(len(expected)==3 and total==9,"All retained-source queries rerun freshly in this workflow")
    return {"modules":len(expected),"public_queries":total,"report":C.pin(raw),"inherited_query_credit":0}


def validate_fixture_reports(evidence):
    evidence=Path(evidence)
    for filename,schema,count in (
      ("owned-cases.json","p196.public-full.owned-fixtures.v1",25),
      ("shared-owned-cases.json","p196.public-full.shared-owned-fixtures.v1",40),
      ("clean-owned-cases.json","p196.clean7768.owned-cases.v1",40),
      ("resume-owned-cases.json","p196.resume7768.owned-cases.v1",40)):
        _,row=bounded_json(evidence/filename,16777216)
        C.need(row["schema"]==schema and row["status"]=="PASSED" and type(row["ran"]) is int
           and row["ran"]==row["expected"]==count and len(set(row["methods"]))==count
           and not row["errors"] and not row["failures"] and not row["skipped"],"All literal105 and new40 cases actually complete")
def validate_complete_phases(evidence,execution):
    seen=set()
    for phase in execution["phases"]:
        C.need(phase["receipt"] not in seen and phase["status"]=="PASSED","Every complete resumed phase passed exactly once")
        seen.add(phase["receipt"]);safe_relative(phase["receipt"])
        C.need(re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+/receipt\.json",phase["receipt"]),"Exact complete resumed phase path")
        path=Path(evidence)/phase["receipt"];C.match(path,phase["identity"],1048576)
        _,row=bounded_json(path,1048576);C.successful(row)
        for stream in ("stdout","stderr"):
            C.match(path.parent/(stream+".log"),{k:row["streams"][stream][k] for k in ("bytes","sha256","git_blob")},67108864)
    C.need(len(seen)==len(execution["phases"])>0,"Nonempty complete resumed process evidence")
def bridge_census(directory):
    root=Path(directory);C.need(root.is_dir() and not root.is_symlink(),"Ordinary complete same-run bridge")
    rows={};total=0
    for path in sorted(root.rglob("*")):
        st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No bridge symlink")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Only ordinary bridge files")
        name=safe_relative(path.relative_to(root).as_posix())
        if name=="manifest.json":continue
        identity=C.file_pin(path,2147483648);total+=identity["bytes"]
        C.need(total<=68719476736 and len(rows)<100000,"Complete bridge has bounded bytes and entries")
        rows[name]=identity
    return rows
def validate_bridge(directory,selection,root,source_correspondence,schedule,runtime_key,provider,caps,
                    root_pin,controls_pin,configuration_pin,files,oldfiles,queries,toolchain):
    directory=Path(directory)
    C.need(directory.is_dir() and not directory.is_symlink()
       and set(p.name for p in directory.iterdir())=={"manifest.json","products","acquisition","evidence","source-bridge.json","old-prefix-barrier.json"},
       "Complete selected retained-prefix bridge layout")
    raw,manifest=bounded_json(directory/"manifest.json",S.MANIFEST_CAP)
    fields={"schema","status","provider","source","source_correspondence","retained_selection","Root_input","controls","configuration",
            "original_barrier","closed_acquisitions","fresh_prefix_queries","objects","files","retained_compilations",
            "fresh_compilations","fresh_public_queries","inherited_replay_credit","Root_acceptance"}
    C.need(set(manifest)==fields and manifest["schema"]=="p196.resume7768.same-run-retained-bridge.v1"
       and manifest["status"]=="VALIDATED_ORIGINAL_PREFIX_AND_FRESH_CURRENT_QUERIES","Explicit complete retained bridge")
    for k in PROVIDER_KEYS:same(manifest["provider"][k],provider[k],"Same current bridge provider "+k)
    C.need(manifest["provider"]["GITHUB_JOB"]=="retained","Only the selected current quarantine producer")
    for k,v in (("source",source_correspondence["current_source"]),("source_correspondence",C.pin(C.encoded(source_correspondence))),
                ("retained_selection",C.pin(C.encoded(selection))),("Root_input",root_pin),("controls",controls_pin),("configuration",configuration_pin)):
        same(manifest[k],v,"Exact bridge authority "+k)
    for k,v in (("retained_compilations",871),("fresh_compilations",0),("fresh_public_queries",9),("inherited_replay_credit",0),("Root_acceptance",None)):
        same(manifest[k],v,"Truthful bridge scope "+k)
    # Whole provenance, original journal and original compile proof precede any build restoration.
    same(bridge_census(directory),manifest["files"],"Every original ZIP, payload, stream and current proof retained literally")
    _,observed_bridge=bounded_json(directory/"source-bridge.json");same(observed_bridge,source_correspondence,"Complete old/current source inverse")
    old,custody=validate_retained_products(directory/"products",directory/"acquisition",selection,root,schedule,runtime_key,oldfiles,queries,toolchain,caps)
    C.match(directory/"old-prefix-barrier.json",manifest["original_barrier"],16777216)
    same(bounded_json(directory/"old-prefix-barrier.json")[1],old,"Literal independently repeated original-prefix proof")
    evidence=directory/"evidence";own_census=ordinary_census(evidence)
    C.match(evidence/"closed-original-custody.json",manifest["closed_acquisitions"],16777216)
    same(bounded_json(evidence/"closed-original-custody.json")[1],custody,"Complete exact four-original journal closure")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["schema"]=="p196.resume7768.execution.v1" and execution["status"]=="PASSED_REVALIDATED_PREFIX_ONLY"
       and execution["mode"]=="retained" and execution["partition"] is None
       and execution["final_cleanup"]=={"killed":[],"remaining":{}}
       and isinstance(execution["elapsed_seconds"],(int,float)) and 0<=execution["elapsed_seconds"]<=20880,
       "Successful complete bounded current prefix job")
    for k in PROVIDER_KEYS:same(execution["provider"][k],provider[k],"Same actual prefix runtime provider "+k)
    C.need(execution["provider"]["GITHUB_JOB"]=="retained","Exact current prefix runtime job")
    for k,v in (("source",source_correspondence["current_source"]),("Root_input",root_pin),("resume_controls",controls_pin),
                ("historical_endpoint_requests",4),("historical_object_reuse",871),("inherited_replay_credit",0),
                ("fresh_compiled_modules",0),("fresh_public_queries",9),("closed_original_custody",manifest["closed_acquisitions"])):
        same(execution[k],v,"Exact complete prefix runtime "+k)
    validate_complete_phases(evidence,execution);validate_fixture_reports(evidence)
    for name in ("inputs-before.json","inputs-after.json"):
        _,row=bounded_json(evidence/name);same(row["source"],source_correspondence["current_source"],"Prefix current source observation")
        same(row["files"],files,"Every current prefix-job native input")
    C.need(bounded_json(evidence/"inputs-after.json")[1]["unchanged"] is True,"Real current after-input observation")
    for name in ("resume-controls-before.json","resume-controls-after.json"):
        _,row=bounded_json(evidence/name)
        same(row["controls"],controls_pin,"Prefix current complete controls")
        same(row["Root_input"],root_pin,"Prefix genuine Root selection")
        same(C.pin(C.encoded({"schema":"p196.resume7768.control-files.v1","files":row["files"]})),controls_pin,"Complete measured prefix control domain")
    C.match(evidence/"source-rules.json",execution["source_rules"],16777216)
    _,rules=bounded_json(evidence/"source-rules.json")
    C.need(rules["status"]=="passed" and rules["mode"]=="rules-only" and rules["errors"]==[]
       and rules["source_tree_sha256"]==source_correspondence["current_source"]["source_tree_sha256"]
       and rules["source_modules_sha256"]=={m:p["sha256"] for m,p in S.module_pins(files).items()}
       and all(rules["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),"Literal complete current prefix source preflight")
    _,runtime=bounded_json(evidence/"runtime-preparation.json")
    same(runtime["runtime_key"],runtime_key,"Same official current prefix runtime")
    same(C.pin(C.encoded(runtime["context_body"])),runtime["context"],"Whole current prefix native context")
    same(runtime["context_body"]["compilation_domain"],S.domain(schedule,S.BATCHES,source_correspondence["current_source"]),
         "Prefix verification permits no P196 compilation")
    compiled,all_calls=complete_native_calls(evidence,runtime);C.need(compiled==[],"No undocumented prefix compilation")
    fresh=validate_retained_queries(evidence,queries,schedule,execution,runtime,all_calls)
    same(fresh["report"],manifest["fresh_prefix_queries"],"Exact complete fresh prefix queries")
    same(manifest["objects"],old["objects"],"No relabeling or replacement of original object/trace/replay-key identities")
    same(bounded_json(evidence/"current-owned-objects.json")[1],old["objects"],"Current prefix query object equality")
    return {"manifest":C.pin(raw),"original_barrier":manifest["original_barrier"],"custody":manifest["closed_acquisitions"],
      "fresh_queries":fresh,"objects":old["objects"],"old_barrier":old,"evidence":C.pin(C.encoded(own_census))}
def seal_bridge(directory,evidence,selection,source_correspondence,provider,root_pin,controls_pin,configuration_pin,oldbarrier,custody):
    directory=Path(directory);evidence=Path(evidence)
    C.need(not (directory/"manifest.json").exists() and not (directory/"evidence").exists(),"One first complete retained bridge seal")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["status"]=="PASSED_REVALIDATED_PREFIX_ONLY" and execution["final_cleanup"]=={"killed":[],"remaining":{}},
           "Only a fully finished prefix job produces reusable provenance")
    census=ordinary_census(evidence);(directory/"evidence").mkdir(mode=0o700)
    for name,pin in census.items():
        target=directory/"evidence"/name;target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(evidence/name,target);C.match(target,pin,1073741824)
    same(ordinary_census(directory/"evidence"),census,"All current prefix evidence copied completely")
    value={"schema":"p196.resume7768.same-run-retained-bridge.v1","status":"VALIDATED_ORIGINAL_PREFIX_AND_FRESH_CURRENT_QUERIES",
      "provider":provider,"source":source_correspondence["current_source"],"source_correspondence":C.pin(C.encoded(source_correspondence)),
      "retained_selection":C.pin(C.encoded(selection)),"Root_input":root_pin,"controls":controls_pin,"configuration":configuration_pin,
      "original_barrier":C.file_pin(directory/"old-prefix-barrier.json",16777216),
      "closed_acquisitions":C.file_pin(evidence/"closed-original-custody.json",16777216),
      "fresh_prefix_queries":C.file_pin(evidence/"public-types-and-axioms.json",16777216),
      "objects":oldbarrier["objects"],"files":bridge_census(directory),"retained_compilations":871,"fresh_compilations":0,
      "fresh_public_queries":9,"inherited_replay_credit":0,"Root_acceptance":None}
    C.need(len(C.encoded(value))<=S.MANIFEST_CAP,"Complete retained bridge manifest bound")
    return C.atomic(directory/"manifest.json",value,initial=True)


def bridge_name(provider):
    return "p196-resume-prefix-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]
def current_delivery(raw,schedule,index,provider):
    C.need(type(raw) is bytes and len(raw)<=65536,"Finite exact resumed artifact delivery")
    value=C.strict(raw);required=[i for i in S.predecessors(index) if i>=4]
    C.need(set(value)=={"schema","repository","head","run_id","attempt","bridge","parts"}
       and value["schema"]=="p196.resume7768.same-run-artifact-delivery.v1","Explicit resumed artifact domain")
    for key,env in (("repository","GITHUB_REPOSITORY"),("head","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),("attempt","GITHUB_RUN_ATTEMPT")):
        C.need(type(value[key]) is str and value[key]==provider[env],"Exact current artifact provider "+key)
    rows=[value["bridge"],*value["parts"]]
    C.need(type(value["parts"]) is list and len(value["parts"])==len(required),"Every exact remaining predecessor artifact")
    ids=set()
    for ordinal,row in enumerate(rows):
        isbridge=ordinal==0;want=None if isbridge else required[ordinal-1]
        C.need(type(row) is dict and set(row)=={"partition","producer_job","artifact_id","artifact_digest","artifact_name"},"Exact resumed artifact record")
        same(row["partition"],want,"Separate prefix bridge and current partition")
        C.need(row["producer_job"]==("retained" if isbridge else S.job(want))
           and row["artifact_name"]==(bridge_name(provider) if isbridge else S.artifact_name(provider,want))
           and type(row["artifact_id"]) is str and re.fullmatch(r"[1-9][0-9]*",row["artifact_id"])
           and type(row["artifact_digest"]) is str and re.fullmatch(r"[0-9a-f]{64}",row["artifact_digest"])
           and row["artifact_id"] not in ids,"Unique successful exact current artifact")
        ids.add(row["artifact_id"])
    return value
def prerequisite_barrier(index,source,source_correspondence,schedule,root_pin,controls_pin,retained,records,objects_by_part):
    required=S.predecessors(index);objects={}
    for n in required:
        C.need(n in objects_by_part and not (set(objects)&set(objects_by_part[n])),"One exact object owner per required partition")
        objects.update(objects_by_part[n])
    expected=set().union(*(set(S.part(schedule,i)["targets"]) for i in required))
    same(set_to_list(objects),sorted(expected),"Complete required object domain")
    fresh_records=[records[n] for n in required if n>=4]
    fresh_queries=retained["fresh_queries"]["public_queries"]+sum(r["queries"]["public_queries"] for r in fresh_records)
    fresh_query_modules=retained["fresh_queries"]["modules"]+sum(r["queries"]["modules"] for r in fresh_records)
    return {"schema":"p196.resume7768.prerequisite-barrier.v1","status":"ALL_PROOFS_COMPLETE_BEFORE_RESTORE",
      "source":source,"source_correspondence":C.pin(C.encoded(source_correspondence)),"schedule":C.pin(C.encoded(schedule)),
      "Root_input":root_pin,"controls":controls_pin,"retained_bridge":retained["manifest"],
      "original_barrier":retained["original_barrier"],"closed_original_acquisitions":retained["custody"],
      "fresh_prefix_queries":retained["fresh_queries"],"current_providers":fresh_records,
      "objects":objects,"modules":sorted(objects),"retained_compilations":871,
      "fresh_compilations":len(objects)-871,"fresh_public_queries":fresh_queries,"fresh_query_modules":fresh_query_modules,
      "inherited_replay_credit":0}
def set_to_list(value):
    return sorted(value)
def validate_prefix(products,schedule,index,source,source_correspondence,runtime_key,provider,caps,delivered,
                    root,root_pin,controls_pin,configuration_pin,files,oldfiles,queries,toolchain,selection):
    C.need(type(index) is int and 4<=index<=S.BATCHES,"Only32 remaining compilation jobs or final verifier")
    products=Path(products);delivered=current_delivery(C.encoded(delivered),schedule,index,provider)
    C.need(products.is_dir() and not products.is_symlink()
       and set(p.name for p in products.iterdir())=={r["artifact_name"] for r in [delivered["bridge"],*delivered["parts"]]},
       "Complete exact current product/bridge directories")
    bridge=products/delivered["bridge"]["artifact_name"]
    retained=validate_bridge(bridge,selection,root,source_correspondence,schedule,runtime_key,provider,caps,
                            root_pin,controls_pin,configuration_pin,files,oldfiles,queries,toolchain)
    manifests={};rows_by_part={};directories={};objects_by_part={};records={}
    for n in range(4):
        part=selection["parts"][n];directory=bridge/"products"/part["artifact"]["name"]
        raw,value=bounded_json(directory/"manifest.json",S.MANIFEST_CAP)
        manifests[n]=C.pin(raw);rows_by_part[n]=value["files"];directories[n]=directory
        objects_by_part[n]={m:retained["objects"][m] for m in S.part(schedule,n)["targets"]}
    for artifact in delivered["parts"]:
        number=artifact["partition"];part=S.part(schedule,number);directory=products/artifact["artifact_name"]
        C.need(directory.is_dir() and not directory.is_symlink()
               and set(p.name for p in directory.iterdir())=={"manifest.json","payload","evidence"},"Exact complete current suffix product")
        raw,value=bounded_json(directory/"manifest.json",S.MANIFEST_CAP)
        C.need(value.get("schema")=="p196.public-full.same-run-shared-products.v1"
           and value.get("status")=="COMPLETE_CURRENT_SHARED_COMPILATION_BATCH"
           and type(value.get("partition")) is int and value["partition"]==number,"Successful exact current suffix partition")
        for key,want in (("selection",C.pin(C.encoded(schedule))),("source",source),("runtime_key",runtime_key),("targets",part["targets"])):
            same(value.get(key),want,"Exact current suffix "+key)
        for key in PROVIDER_KEYS:same(value["provider"][key],provider[key],"Same current suffix provider "+key)
        C.need(value["provider"]["GITHUB_JOB"]==S.job(number),"Exact suffix producer job")
        C.need(value["kernel_replay_acceptance"] is False and value["private_cache"] is False
           and type(value["inherited_replay_keys"]) is int and value["inherited_replay_keys"]==0,"No inherited or producer replay credit")
        same(value["predecessor_manifests"],{str(n):manifests[n] for n in part["predecessors"]},"Original identities and current predecessor manifests stay explicit")
        prior=S.prefix_rows(rows_by_part,part["predecessors"])
        same(value["prerequisite_inventory"],C.pin(C.encoded(prior)),"Whole original/current prerequisite bytes")
        C.successful(value["compile_command"]);same(value["compile_command"]["argv"],S.command(schedule,number),"Literal scheduled native command")
        S.validate_calls(value["compiled_calls"],value["native_context"],schedule,number,source,runtime_key,S.module_pins(files))
        observed=P.census(directory/"payload",set(part["targets"]),caps);same(observed,value["files"],"Every current output byte")
        C.need(type(value["file_count"]) is int and value["file_count"]==len(observed)
           and type(value["total_bytes"]) is int and value["total_bytes"]==sum(r["identity"]["bytes"] for r in observed.values()),"Complete current output counts")
        proof=validate_current_evidence(directory,value,queries,schedule,number,source,runtime_key,provider,
              root_pin,controls_pin,configuration_pin,files,toolchain,retained["manifest"])
        validate_fixture_reports(directory/"evidence")
        expected=prerequisite_barrier(number,source,source_correspondence,schedule,root_pin,controls_pin,retained,records,objects_by_part)
        _,execution=bounded_json(directory/"evidence/execution.json")
        C.match(directory/"evidence/resume-prerequisite-barrier.json",execution["prerequisite_barrier"],16777216)
        same(bounded_json(directory/"evidence/resume-prerequisite-barrier.json")[1],expected,"Whole earlier barrier independently reconstructed")
        manifests[number]=C.pin(raw);rows_by_part[number]=observed;objects_by_part[number]=proof["objects"];directories[number]=directory
        records[number]={"partition":number,"artifact":artifact,"manifest":C.pin(raw),"evidence":proof["evidence"],
                         "execution":proof["execution"],"queries":proof["queries"]}
    barrier=prerequisite_barrier(index,source,source_correspondence,schedule,root_pin,controls_pin,retained,records,objects_by_part)
    if index==S.BATCHES:
        C.need(len(barrier["objects"])==7768 and barrier["retained_compilations"]==871 and barrier["fresh_compilations"]==6897
           and barrier["fresh_public_queries"]==1031 and barrier["fresh_query_modules"]==242,
           "Complete current7768 cover and all1031 fresh queries before final restoration")
    required=S.predecessors(index);combined=S.prefix_rows(rows_by_part,required)
    prefix={"schema":"p196.public-full.complete-shared-prefix.v1",
      "received":[{"partition":n,"manifest":manifests[n],"scope":"ORIGINAL_VALIDATED_COMPILATION" if n<4 else "CURRENT_FRESH_COMPILATION"} for n in required],
      "manifests":{str(n):manifests[n] for n in required},"files":combined,"modules":barrier["modules"],
      "compilation_owners":{m:schedule["module_owners"][m] for m in barrier["modules"]},
      "inverse":"Exact original four manifests remain original; current disjoint manifests retain their genuine source and provider.",
      "kernel_replay_acceptance":False,"inherited_replay_keys":0,"Root_acceptance":None}
    return prefix,barrier,{n:directories[n] for n in required}
def install_payloads(destination,source_directories,expected_files,modules,objects,caps,toolchain):
    destination=Path(destination)
    C.need(not destination.exists() and not destination.is_symlink(),"Absent native destination before all complete proofs")
    # Every manifest and payload is checked before the destination or its parent is created.
    verified={}
    for number,directory in sorted(source_directories.items()):
        _,manifest=bounded_json(Path(directory)/"manifest.json",S.MANIFEST_CAP)
        for name,row in manifest["files"].items():
            safe_relative(name);C.need(name in expected_files and name not in verified,"Unique exact restored file owner")
            same(row,expected_files[name],"Exact complete selected restoration row")
            C.match(Path(directory)/"payload"/name,row["identity"],caps["max_file_bytes"]);verified[name]=(Path(directory)/"payload"/name,row)
    same(sorted(verified),sorted(expected_files),"Complete restoration input domain before write")
    destination.mkdir(mode=0o700,parents=True)
    for name,(source,row) in verified.items():
        target=destination/name;target.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        C.need(not target.exists() and not target.is_symlink(),"No replacement during initial restoration")
        try:os.link(source,target)
        except OSError:shutil.copyfile(source,target)
        C.match(target,row["identity"],caps["max_file_bytes"])
    same(P.census(destination,set(modules),caps),expected_files,"Every restored byte and no extra output")
    same(payload_objects(destination,modules,toolchain),objects,"Exact .olean/.trace/replay-key equality after restoration")
def restore(products,destination,schedule,index,source,source_correspondence,runtime_key,provider,caps,evidence,delivered,
            root,root_pin,controls_pin,configuration_pin,files,oldfiles,queries,toolchain,selection):
    destination=Path(destination);C.need(not destination.exists() and not destination.is_symlink(),"Absent build before complete provenance")
    prefix,barrier,directories=validate_prefix(products,schedule,index,source,source_correspondence,runtime_key,provider,caps,delivered,
       root,root_pin,controls_pin,configuration_pin,files,oldfiles,queries,toolchain,selection)
    C.atomic(Path(evidence)/"resume-prerequisite-barrier.json",barrier,initial=True)
    install_payloads(destination,directories,prefix["files"],prefix["modules"],barrier["objects"],caps,toolchain)
    return prefix,barrier
def seal_product(product,evidence,root_pin,controls_pin,configuration_pin,objects,bridge_pin):
    product=Path(product);evidence=Path(evidence);_,value=bounded_json(product/"manifest.json",S.MANIFEST_CAP)
    C.need("resume_proof" not in value and "clean_proof" not in value and not (product/"evidence").exists(),"One first current suffix proof seal")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["status"]=="PASSED_CURRENT_SUFFIX_BATCH_ONLY" and execution["final_cleanup"]=={"killed":[],"remaining":{}},
           "Only a fully finished current suffix produces compilation evidence")
    census=ordinary_census(evidence);(product/"evidence").mkdir(mode=0o700)
    for name,pin in census.items():
        target=product/"evidence"/name;target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(evidence/name,target);C.match(target,pin,1073741824)
    same(ordinary_census(product/"evidence"),census,"Whole suffix evidence copied and rehashed")
    value["resume_proof"]={"schema":"p196.resume7768.same-run-compile-proof.v1","configuration":configuration_pin,
      "controls":controls_pin,"Root_input":root_pin,"evidence":census,"objects":objects,"retained_bridge":bridge_pin,
      "original_endpoint_requests":0,"historical_object_reuse":871,"inherited_replay_credit":0}
    C.need(len(C.encoded(value))<=S.MANIFEST_CAP,"Whole current suffix manifest bound")
    return C.atomic(product/"manifest.json",value)
