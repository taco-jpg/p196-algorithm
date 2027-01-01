#!/usr/bin/env python3
"""Admit only the completed run7 source-identical prefix; no inherited replay credit."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil

BOOTSTRAP_PIN={"bytes":3324,"sha256":"44aaf26342b1d3beceaf41c074205c7eea527a0a02c1dd07d9871f8b5eeaa703","git_blob":"f7ec5b00407d11e503e2f5cf708e7c07841b3dce"}
def bootstrap():
    path=Path(__file__).with_name("euler_orders_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact Euler/Orders bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R7,X7=B.C,B.P,B.S,B.R7,B.X7

REQUIRED=7526
REUSED=1239
FRESH=6287
PREFIX=(0,1,2,3,4,5)
REPAIR_OWNERS={"P196.Certificates.Graphs.ClosedWalkBound.Euler":6,"P196.Periodic.Bulk.BulkArithmetic.Orders":6}
CLOSED_ORIGINAL_IDS=(18387478095,18387997439,18389741361,18389851631,18391292406,18391676330,18399436986,18399813691,18399991726,18400060213,18404139861,18404563420,18405468057,18406286056,18410468481,18411855226,18418447218,18417864183,18420566634,18419978038)
RUN7_SOURCE={"commit":"30d8b5d369e68cfa99fa737435fa9f1115a3f149","lean_tree":"28ab62156c550b035bc26f1174b500066745659c","tree":"6b1a20c08d9e0e999f8ea4ced7f040848fccef9e"}
RUN7_PROVIDER={"GITHUB_EVENT_NAME":"push","GITHUB_REF":"refs/heads/organization/synthetic-migration-fixtures-01","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"53197927240","GITHUB_SHA":"76d682744232b618d4afa2031ac707652462f2dd","GITHUB_WORKFLOW":"Public exact-prefix continued P196 full verification"}


def need_identity(value,label):
    return R7.need_identity(value,label)


def data(configuration):
    old_cfg,old_held,old_root=B.previous_data()
    expected={"source-repairs.json","run7-providers.json"}
    C.need(isinstance(configuration.get("data"),dict) and set(configuration["data"])==expected,
           "Exactly two current source/provenance data records")
    values={}
    for name,pin in configuration["data"].items():
        need_identity(pin,"Whole current data")
        C.match(B.PACKAGE/name,pin,16777216)
        values[name]=B.regular_json(B.PACKAGE/name)[1]
    C.need(configuration["run7_controls"]==B.MANIFEST_PIN
           and configuration["run7_Root_input"]==B.ROOT_PIN,"Exact completed run7 control and Root provenance")
    return {"run7_configuration":old_cfg,"run7_held":old_held,"run7_root":old_root,
            "source_edits":values["source-repairs.json"],"run7_providers":values["run7-providers.json"]}

def source_key(configuration,observed):
    return {"snapshot":configuration["current"],"input_inventory":C.pin(C.encoded(observed["files"])),
            "source_tree_sha256":observed["source_tree_sha256"],"module_count":len(observed["modules_sha256"])}

def rederive_source(observed,files,toolchain):
    value=copy.deepcopy(observed);value["files"]=files
    modules={p[5:-5].replace("/","."):r["identity"]["sha256"] for p,r in files.items()
             if p.startswith("lean/P196/") and p.endswith(".lean")}
    value["modules_sha256"]=dict(sorted(modules.items()))
    value["weights"]={m:files["lean/"+m.replace(".","/")+".lean"]["identity"]["bytes"] for m in sorted(modules)}
    registry=hashlib.sha256(json.dumps(value["registry"],sort_keys=True).encode()).hexdigest()
    C.need(registry==value["registry_sha256"],"Complete unchanged registry digest")
    value["source_tree_sha256"]=hashlib.sha256(json.dumps(
        {"modules":value["modules_sha256"],"registry":registry,"toolchain":toolchain},sort_keys=True).encode()).hexdigest()
    return value

def source_boundary(configuration,held,observed):
    old_cfg=held["run7_configuration"];old_held=held["run7_held"];edits=held["source_edits"]
    S.same(old_cfg["current"],RUN7_SOURCE,"Genuine immutable run7 source snapshot")
    S.same(configuration["exact_domain"],{"modules":7526,"lean_files":8220,"inputs":8230,
      "registry_fragments":689,"completed_parts":[0,1,2,3,4,5],"completed_modules":1239,
      "underlying_completed_prefix_modules":1033,"run6_common05_modules":206,"fresh_suffix_modules":6287,
      "common_batches":32,"batches":36,"required_fresh_official_replays":7526,"required_literal_audits":5},
      "Exact finite completed-prefix continuation domain")
    C.need(isinstance(edits,dict) and set(edits)=={"schema","run7_native_source","current_snapshot","physical_proof","files"}
           and edits["schema"]=="p196.public-native.common06-proof-local-repairs.v1",
           "Exact separately reviewed source-pair domain")
    S.same(edits["run7_native_source"],RUN7_SOURCE,"Source inverses start at the actual run7 native domain")
    S.same(edits["current_snapshot"],configuration["current"],"Exact repaired physical candidate")
    need_identity(edits["physical_proof"],"Whole actual repaired-source proof")
    S.same(edits["physical_proof"],configuration["source_repair_actual"],"Root-selected physical source receipt")
    rows=edits["files"]
    C.need(isinstance(rows,list) and len(rows)==2
           and [r["path"] for r in rows]==sorted("lean/"+m.replace(".","/")+".lean" for m in REPAIR_OWNERS),
           "Exactly two selected source repairs in the fresh suffix")
    prior_files=copy.deepcopy(observed["files"]);changes=[]
    for row in rows:
        C.need(isinstance(row,dict) and set(row)=={"path","before","after","spans"},
               "Complete exact source repair fields")
        path=row["path"]
        C.need(isinstance(path,str) and re.fullmatch(r"lean/P196/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean",path),
               "Only ordinary current Lean source repairs")
        for side in ("before","after"):
            C.need(isinstance(row[side],dict) and set(row[side])=={"identity","utf8"}
                   and isinstance(row[side]["utf8"],str),"Complete whole source body")
            need_identity(row[side]["identity"],"Exact source body identity")
            S.same(C.pin(row[side]["utf8"].encode("utf-8")),row[side]["identity"],"Whole proof-local source bytes")
        before=row["before"]["utf8"].encode("utf-8");after=row["after"]["utf8"].encode("utf-8")
        C.need(before!=after and isinstance(row["spans"],list) and row["spans"],"Actual nonempty reviewed proof edits")
        at=0;pieces=[]
        for span in row["spans"]:
            C.need(isinstance(span,dict) and set(span)=={"offset","before","after"}
                   and type(span["offset"]) is int and span["offset"]>=at
                   and isinstance(span["before"],str) and isinstance(span["after"],str),"Ordered exact source span")
            left,right=span["before"].encode("utf-8"),span["after"].encode("utf-8")
            offset=span["offset"]
            C.need(before[offset:offset+len(left)]==left and offset<=len(before),"Exact whole beforeimage span")
            pieces.extend((before[at:offset],right));at=offset+len(left)
        pieces.append(before[at:]);C.need(b"".join(pieces)==after,"Complete forward source construction")
        at=0;cursor=0;pieces=[]
        for span in row["spans"]:
            left,right=span["before"].encode("utf-8"),span["after"].encode("utf-8")
            unchanged=span["offset"]-at
            pieces.extend((after[cursor:cursor+unchanged],left));cursor+=unchanged
            C.need(after[cursor:cursor+len(right)]==right,"Exact afterimage inverse span")
            cursor+=len(right);at=span["offset"]+len(left)
        pieces.append(after[cursor:]);C.need(b"".join(pieces)==before,"Complete byte source inverse")
        S.same(prior_files.get(path),{"mode":"100644","identity":row["after"]["identity"]},"Every current repaired native input")
        prior_files[path]={"mode":"100644","identity":row["before"]["identity"]}
        changes.append({"path":path,"before":row["before"]["identity"],"after":row["after"]["identity"]})
    prior=rederive_source(observed,prior_files,configuration["toolchain"])
    prior_selection,prior_automatic,prior_boundary,antecedent=R7.source_boundary(old_cfg,old_held,prior)
    old_key=source_key(old_cfg,prior)
    S.same(C.pin(C.encoded(prior_selection)),configuration["run7_selected_plan"],
           "Whole reconstructed native7 plan matches its retained original marker")
    S.same(old_key,configuration["run7_source_key"],
           "Whole original native7 source inventory and mathematical graph identity")
    C.need(len(prior_files)==len(observed["files"])==8230
           and len(observed["modules_sha256"])==7526,"Complete fixed native input and module cardinality")
    S.same(observed["graph"],prior["graph"],"Every imported dependency remains byte-derived and unchanged")
    S.same(observed["registry"],prior["registry"],"Every registry value remains unchanged")
    prefix=set().union(*(set(S.part(prior_selection,i)["targets"]) for i in PREFIX))
    C.need(len(prefix)==1239 and sum(len(S.part(prior_selection,i)["targets"]) for i in (0,1,2,3,4))==1033
           and len(S.part(prior_selection,5)["targets"])==206,"Exact completed1033 plus206 memberships")
    C.need(all(set(observed["graph"][m])<=prefix for m in prefix),"Complete completed-prefix import closure")
    for module in prefix:
        path="lean/"+module.replace(".","/")+".lean"
        S.same(observed["files"][path],prior_files[path],"Every reused source byte remains exact")
    for row in changes:
        module=row["path"][5:-5].replace("/",".")
        C.need(prior_selection["module_owners"][module]==REPAIR_OWNERS[module] and module not in prefix,
               "Every changed source has its exact fresh common06 owner")
    automatic=S.plan(set(observed["modules_sha256"]),observed["graph"],observed["weights"])
    selection=copy.deepcopy(prior_selection)
    selection["status"]="SOURCE_FROZEN_COMPLETED_RUN7_PREFIX_NO_NATIVE_ACCEPTANCE"
    selection["graph_sha256"]=automatic["graph_sha256"]
    selection["literal_four_plan"]=automatic["literal_four_plan"]
    selection["continuation"]={"schema":"p196.public-native.completed-run7-membership-continuation.v1",
      "run7_source":old_key,"run7_selection":C.pin(C.encoded(prior_selection)),
      "current_snapshot":configuration["current"],"current_automatic_plan":C.pin(C.encoded(automatic)),
      "automatic_membership_selected":False,"source_changes":changes,
      "completed_compilation_prefix":1239,"fresh_compilation_suffix":6287,
      "fresh_same_object_replays":7526,"literal_audits":5,"inherited_replay_credit":0,
      "whole_original_run_status":"FAILED","selected_successful_jobs":["prefix"],
      "partial_common06_products_selected":False,"Root_native_acceptance":None}
    proofs=[];owners={}
    for row in selection["parts"]:
        index=row["index"];own=set(row["targets"])
        previous=set().union(*(set(selection["parts"][i]["targets"]) for i in row["predecessors"])) if row["predecessors"] else set()
        C.need(not own&previous and all(set(observed["graph"][m])<=previous|own for m in own),
               "Complete current fixed-batch dependency closure")
        if row["kind"]=="common":
            C.need(set(row["topological_targets"])==own and len(row["topological_targets"])==len(own),
                   "Complete current common topological domain")
            done=set(previous)
            for module in row["topological_targets"]:
                C.need(set(observed["graph"][module])<=done,"Every current import precedes its use");done.add(module)
        for module in own:
            C.need(module not in owners,"One exact compilation owner");owners[module]=index
        row["new_source_bytes"]=sum(observed["weights"][m] for m in own)
        proofs.append({"index":index,"prerequisite_modules":len(previous),"fresh_modules":len(own),
                       "closed_source_bytes":sum(observed["weights"][m] for m in previous|own),"dependency_closed":True})
    selection["proofs"]=proofs
    S.same(owners,prior_selection["module_owners"],"All7526 frozen owner memberships remain literal")
    C.need(sum(len(selection["parts"][i]["targets"]) for i in range(6,36))==6287,
           "Exactly6287 fresh suffix compilation memberships")
    boundary={"schema":"p196.public-native.completed-run7-source-boundary.v1",
      "run7_source":old_key,"run7_selection":C.pin(C.encoded(prior_selection)),
      "run7_source_boundary":prior_boundary,"current_input_inventory":C.pin(C.encoded(observed["files"])),
      "current_graph":C.pin(C.encoded(observed["graph"])),"current_weights":C.pin(C.encoded(observed["weights"])),
      "source_changes":changes,"completed_modules":sorted(prefix),"completed_import_closure":True,
      "all_other8228_inputs_literal":True,"prior_replay_credit":0,"native_acceptance":False}
    prior_context={"source":prior,"source_key":old_key,"selection":prior_selection,
                   "automatic":prior_automatic,"boundary":prior_boundary,"antecedent":antecedent}
    return selection,automatic,boundary,prior_context

def bridge_name(provider):
    return "p196-completed1239-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]

def custody_name(provider):
    return "p196-completed1239-custody-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]

def fresh_name(provider,index):
    C.need(type(index) is int and 6<=index<36,"Only the current fresh suffix")
    return "p196-current6287-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]+"-%02d"%index

def run7_delivery(configuration):
    rows={a["role"]:a for a in configuration["original"]["artifacts"]}
    bridge=rows["prefix-product"]
    return {"schema":"p196.public-full.completed-run6-delivery.v1","repository":RUN7_PROVIDER["GITHUB_REPOSITORY"],
      "head":RUN7_PROVIDER["GITHUB_SHA"],"run_id":RUN7_PROVIDER["GITHUB_RUN_ID"],"attempt":"1",
      "bridge":{"partition":-1,"producer_job":"prefix","artifact_id":str(bridge["id"]),
        "artifact_digest":bridge["sha256"],"artifact_name":bridge["name"],
        "custody":copy.deepcopy(configuration["run7_original_custody_artifact"])},
      "parts":[]}

def copy_transport(source,destination,caps):
    return R7.copy_transport(source,destination,caps)

def restore_run7(products,destination,configuration,held,prior,runtime_key,evidence,transport):
    """Validate the original native7 prefix only in its genuine source/provider/Root scope."""
    products=Path(products);destination=Path(destination);evidence=Path(evidence)
    C.need(not destination.exists() and not destination.is_symlink(),"No inherited build tree or replay ledger")
    work=evidence.parent/"run7-validation-products"
    copy_transport(products,work,configuration["artifact_limits"])
    selected=run7_delivery(configuration)
    prefix=R7.restore_current(work,destination,held["run7_configuration"],held["run7_held"],
       prior["source_key"],prior["selection"],6,runtime_key,RUN7_PROVIDER,prior["boundary"],
       prior["antecedent"],evidence,selected,S.module_pins(prior["source"]["files"]),X7,B.ROOT_PIN)
    C.need(len(prefix["modules"])==1239 and prefix["validated_prior_compilation_modules"]==1239
           and prefix["fresh_current_compilation_modules"]==0
           and prefix["kernel_replay_acceptance"] is False and prefix["inherited_replay_keys"]==0,
           "Exactly1239 validated prior compilations, zero native7 fresh prefix compilations or replay transfer")
    C.need(set(prefix["modules"])==set().union(*(set(S.part(prior["selection"],i)["targets"]) for i in PREFIX)),
           "No extra or missing prior module")
    shutil.rmtree(work)
    C.need(not work.exists(),"Validation copy removed after exact restore")
    return prefix

def current_delivery(value,selection,index,provider):
    return R7.current_delivery(value,selection,index,provider)

def verify_run7_proof(proof,products,configuration,held,prior,runtime_key,transport):
    proof=Path(proof);products=Path(products)
    C.need(set(p.name for p in proof.iterdir())=={"providers","diagnostics","inventories","completed-custody.json"},
           "Complete separately retained run7 proof layout")
    custody=B.regular_json(proof/"completed-custody.json")[1]
    C.need(custody.get("schema")=="p196.public-native.completed-run7-acquisition.v1"
           and custody.get("status")=="COMPLETE_TWO_RUN7_ARCHIVES_NO_NATIVE_ACCEPTANCE"
           and type(custody.get("original_LOG_requests")) is int and custody["original_LOG_requests"]==0
           and type(custody.get("remote_ref_writes")) is int and custody["remote_ref_writes"]==0
           and custody.get("native_acceptance") is False and custody.get("no_retry") is True,
           "Only separately authorized run7 archive custody, no native or ref authority")
    archives=configuration["original"]["artifacts"];keys={str(a["id"]) for a in archives}
    C.need(len(keys)==2 and set(custody["archives"])==set(custody["original_ZIP_requests"])==set(custody["signed_requests"])==keys
           and all(type(x) is int and x==1 for x in custody["original_ZIP_requests"].values())
           and all(type(x) is int and x in (0,1) for x in custody["signed_requests"].values())
           and type(custody["metadata_requests"]) is int and custody["metadata_requests"]==4,
           "Exactly two run7 ZIP requests and four metadata requests, no retry")
    S.same(custody["closed_original_request_counts"],{str(i):0 for i in CLOSED_ORIGINAL_IDS},
           "All twenty previously acquired archive endpoints remain closed")
    provider_root=proof/"providers"
    expected={"run.json","prefix.json",*[str(a["id"])+".json" for a in archives]}
    C.need(set(p.name for p in provider_root.iterdir())==expected,"All four complete native7 provider records")
    transport.run_metadata(B.regular_json(provider_root/"run.json",4194304)[1],configuration)
    for job in configuration["original"]["jobs"]:
        transport.job_metadata(B.regular_json(provider_root/(job["name"]+".json"),4194304)[1],job,configuration)
    C.need(set(p.name for p in (proof/"diagnostics").iterdir())=={"prefix"}
           and set(p.name for p in (proof/"inventories").iterdir())=={str(a["id"])+".json" for a in archives},
           "One successful run7 diagnostic and two full archive inventories")
    for archive in archives:
        transport.artifact_metadata(B.regular_json(provider_root/(str(archive["id"])+".json"),4194304)[1],archive,configuration)
        raw=need_identity(custody["archives"][str(archive["id"])],"Complete run7 raw archive identity")
        C.need(raw["bytes"]==archive["bytes"] and raw["sha256"]==archive["sha256"],"Complete selected raw ZIP identity")
        inventory=B.regular_json(proof/"inventories"/(str(archive["id"])+".json"))[1]
        S.same(inventory["raw_archive"],raw,"Raw container and full decoded inventory agree")
        root=products/archive["name"] if archive["kind"]=="product" else proof/"diagnostics"/archive["producer"]
        B.R2.validate_archive_inventory(inventory,root,archive)
    product_rows=[a for a in archives if a["kind"]=="product"]
    C.need(len(product_rows)==1 and product_rows[0]["producer"]=="prefix","Only the complete successful prefix product")
    prefix_root=products/product_rows[0]["name"]
    prefix_raw,prefix_manifest=B.regular_json(prefix_root/"manifest.json")
    C.need(prefix_raw==C.encoded(prefix_manifest),"Complete literal native7 product manifest serialization")
    nested=R7.verify_run6_proof(prefix_root/"proof",prefix_root/"run6_products",
              held["run7_configuration"],held["run7_held"],prior["antecedent"],runtime_key,X7)
    S.same(nested[0]["Root_input"],B.ROOT_PIN,"Nested provenance stays under genuine native7 Root selection")
    checks=[transport.verify_diagnostic(proof/"diagnostics"/"prefix","prefix",configuration,held,prior,
               prefix_manifest,runtime_key,nested)]
    return custody,checks

def bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,proof,old_prefix):
    return {"schema":"p196.public-full.completed-run7-compilation-bridge.v1",
      "status":"COMPLETE_VALIDATED_RUN7_COMPILATION_PREFIX_ONLY",
      "configuration":C.pin(C.encoded(configuration)),"current_source":source,
      "current_selection":C.pin(C.encoded(selection)),"runtime_key":runtime_key,"provider":provider,
      "run7_source":boundary["run7_source"],"run7_selection":boundary["run7_selection"],
      "run7_provider":RUN7_PROVIDER,"run7_Root_input":B.ROOT_PIN,
      "run7_artifacts":configuration["original"]["artifacts"],"run7_custody":C.pin(C.encoded(proof)),
      "whole_run7_status":"FAILED","successful_partitions":[0,1,2,3,4,5],"source_boundary":boundary,
      "manifests":old_prefix["manifests"],"files":old_prefix["files"],"modules":old_prefix["modules"],
      "current_fresh_compilation_credit":0,"validated_prior_compilation_modules":1239,
      "underlying_validated_compilation_modules":1239,"successful_run7_fresh_compilation_modules":0,
      "kernel_replay_acceptance":False,"inherited_replay_keys":0,"private_cache":False,
      "Root_native_acceptance":None,
      "qualification":"The two newly selected run7 raw archives remain in this prefix job's separate custody artifact. Their complete decoded products, original manifests, diagnostics, provider metadata, CRC inventories and exact container identities are retained. All twenty older raw containers stay closed: their already-retained inventories and decoded evidence are revalidated by the literal old restore in its exact original scope, without another endpoint request or a claim to reread absent raw containers. The oversized original custody aggregate is an unselected provenance reference. Every current object still requires fresh same-object official replay."}

def publish_bridge(products,destination,configuration,held,source,selection,runtime_key,provider,boundary,proof_root,prefix):
    destination=Path(destination)
    C.need(not destination.exists() and not destination.is_symlink(),"New complete current bridge directory")
    destination.mkdir(mode=0o700,parents=False)
    copy_transport(products,destination/"run7_products",configuration["artifact_limits"])
    shutil.copytree(proof_root,destination/"proof",symlinks=False)
    proof=B.regular_json(destination/"proof/completed-custody.json")[1]
    certificate=bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,proof,prefix)
    C.atomic(destination/"manifest.json",certificate,initial=True)
    B.R2.tree_inventory(destination,configuration["artifact_limits"])
    return certificate

def restore_bridge(directory,destination,configuration,held,source,selection,runtime_key,provider,boundary,prior,evidence,transport,root_input):
    directory=Path(directory)
    C.need(set(p.name for p in directory.iterdir())=={"manifest.json","run7_products","proof"},
           "Exact explicit completed-run7 bridge layout")
    B.R2.tree_inventory(directory,configuration["artifact_limits"])
    raw,certificate=B.regular_json(directory/"manifest.json")
    C.need(raw==C.encoded(certificate),"Deterministic complete current bridge manifest")
    custody,checks=verify_run7_proof(directory/"proof",directory/"run7_products",
                                   configuration,held,prior,runtime_key,transport)
    S.same(custody["Root_input"],root_input,"Run2 archive acquisition binds the exact current Root input")
    old=restore_run7(directory/"run7_products",destination,configuration,held,prior,runtime_key,evidence,transport)
    expected=bridge_certificate(configuration,held,source,selection,runtime_key,
           {**provider,"GITHUB_JOB":"prefix"},boundary,custody,old)
    S.same(certificate,expected,"Whole current bridge reconstructed from literal run7 provenance and bytes")
    C.need(len(old["modules"])==1239,"No unselected prior compilation membership")
    C.atomic(Path(evidence)/"completed-run7-admission.json",
             {"certificate":C.pin(raw),"diagnostics":checks,"prior_manifests":old["manifests"],
              "current_source":source,"fresh_replay_credit":0,"Root_native_acceptance":None},initial=True)
    return old,C.pin(raw)

def restore_current(products,destination,configuration,held,source,selection,index,runtime_key,provider,boundary,prior,evidence,delivered,pins,transport,root_input):
    """Original restore is literal; only the current suffix loop has mixed-origin initial rows."""
    products=Path(products);evidence=Path(evidence)
    delivered=current_delivery(delivered,selection,index,provider)
    required=[i for i in S.predecessors(index) if i>=6]
    expected={delivered["bridge"]["artifact_name"],*[a["artifact_name"] for a in delivered["parts"]]}
    C.need(products.is_dir() and not products.is_symlink()
           and set(p.name for p in products.iterdir())==expected,"Exact current bridge and fresh artifact folders")
    original,bridge=restore_bridge(products/delivered["bridge"]["artifact_name"],destination,configuration,held,
        source,selection,runtime_key,provider,boundary,prior,evidence,transport,root_input)
    return restore_suffix(products,destination,configuration,held,source,selection,index,runtime_key,provider,
                          evidence,delivered,pins,original,bridge,prior)


def emit_fresh(*args,**kwargs):
    return R7.emit_fresh(*args,**kwargs)

def restore_suffix(*args,**kwargs):
    return R7.restore_suffix(*args,**kwargs)
