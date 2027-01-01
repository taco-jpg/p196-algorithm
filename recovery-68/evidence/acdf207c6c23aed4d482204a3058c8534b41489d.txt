#!/usr/bin/env python3
"""Admit only the completed run6 source-identical prefix; no inherited replay credit."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil

BOOTSTRAP_PIN={"bytes":3323,"sha256":"45a51e8140160aa37349b138c10e779b67e52c60837c70a6854ca75f9e7d3f43","git_blob":"7f62b786ba5b6785d858884d1c15b1ef4febee42"}
def bootstrap():
    path=Path(__file__).with_name("common05_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact completed-common05 bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R6,X6=B.C,B.P,B.S,B.R6,B.X6

REQUIRED=7526
REUSED=1239
FRESH=6287
PREFIX=(0,1,2,3,4,5)
REPAIR_OWNERS={"P196.Certificates.Graphs.ClosedWalkBound.Counts":6,"P196.Certificates.Returns.UniformTemplates.Oracle":6,"P196.Periodic.Bulk.BulkArithmetic.Modular":6}
CLOSED_ORIGINAL_IDS=(18387478095,18387997439,18389741361,18389851631,18391292406,18391676330,18399436986,18399813691,18399991726,18400060213,18404139861,18404563420,18405468057,18406286056,18410468481,18411855226)
RUN6_SOURCE={"commit":"5169392ef776f95546bf460177f3bc6bb9bdc6d8","tree":"98f96c0579ebece7d60f6160d7192407c7825b19","lean_tree":"a295f67862f5b3ee7341b2c066cfa8ad5fe3f4ad"}
RUN6_PROVIDER={"GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_REF":"refs/heads/organization/synthetic-migration-fixtures-01","GITHUB_SHA":"c7cf39f682b6303cb759188e2d69a616c5bee4c6","GITHUB_RUN_ID":"53179385038","GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"Public exact-prefix continued P196 full verification","GITHUB_EVENT_NAME":"push"}


def need_identity(value,label):
    return R6.need_identity(value,label)


def data(configuration):
    old_cfg,old_held,old_root=B.previous_data()
    expected={"source-repairs.json","run6-providers.json"}
    C.need(isinstance(configuration.get("data"),dict) and set(configuration["data"])==expected,
           "Exactly two current source/provenance data records")
    values={}
    for name,pin in configuration["data"].items():
        need_identity(pin,"Whole current data")
        C.match(B.PACKAGE/name,pin,16777216)
        values[name]=B.regular_json(B.PACKAGE/name)[1]
    C.need(configuration["run6_controls"]==B.MANIFEST_PIN
           and configuration["run6_Root_input"]==B.ROOT_PIN,"Exact completed run6 control and Root provenance")
    return {"run6_configuration":old_cfg,"run6_held":old_held,"run6_root":old_root,
            "source_edits":values["source-repairs.json"],"run6_providers":values["run6-providers.json"]}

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
    old_cfg=held["run6_configuration"];old_held=held["run6_held"];edits=held["source_edits"]
    S.same(old_cfg["current"],RUN6_SOURCE,"Genuine immutable run6 source snapshot")
    S.same(configuration["exact_domain"],{"modules":7526,"lean_files":8220,"inputs":8230,
      "registry_fragments":689,"completed_parts":[0,1,2,3,4,5],"completed_modules":1239,
      "underlying_completed_prefix_modules":1033,"run6_common05_modules":206,"fresh_suffix_modules":6287,
      "common_batches":32,"batches":36,"required_fresh_official_replays":7526,"required_literal_audits":5},
      "Exact finite completed-prefix continuation domain")
    C.need(isinstance(edits,dict) and set(edits)=={"schema","run6_native_source","current_snapshot","physical_proof","files"}
           and edits["schema"]=="p196.public-native.common06-proof-local-repairs.v1",
           "Exact separately reviewed source-pair domain")
    S.same(edits["run6_native_source"],RUN6_SOURCE,"Source inverses start at the actual run6 native domain")
    S.same(edits["current_snapshot"],configuration["current"],"Exact repaired physical candidate")
    need_identity(edits["physical_proof"],"Whole actual repaired-source proof")
    S.same(edits["physical_proof"],configuration["source_repair_actual"],"Root-selected physical source receipt")
    rows=edits["files"]
    C.need(isinstance(rows,list) and len(rows)==3
           and [r["path"] for r in rows]==sorted("lean/"+m.replace(".","/")+".lean" for m in REPAIR_OWNERS),
           "Exactly three selected source repairs in the fresh suffix")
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
    prior_selection,prior_automatic,prior_boundary,antecedent=R6.source_boundary(old_cfg,old_held,prior)
    old_key=source_key(old_cfg,prior)
    S.same(C.pin(C.encoded(prior_selection)),configuration["run6_selected_plan"],
           "Whole reconstructed native6 plan matches its retained original marker")
    S.same(old_key,configuration["run6_source_key"],
           "Whole original native6 source inventory and mathematical graph identity")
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
    selection["status"]="SOURCE_FROZEN_COMPLETED_RUN6_PREFIX_NO_NATIVE_ACCEPTANCE"
    selection["graph_sha256"]=automatic["graph_sha256"]
    selection["literal_four_plan"]=automatic["literal_four_plan"]
    selection["continuation"]={"schema":"p196.public-native.completed-run6-membership-continuation.v1",
      "run6_source":old_key,"run6_selection":C.pin(C.encoded(prior_selection)),
      "current_snapshot":configuration["current"],"current_automatic_plan":C.pin(C.encoded(automatic)),
      "automatic_membership_selected":False,"source_changes":changes,
      "completed_compilation_prefix":1239,"fresh_compilation_suffix":6287,
      "fresh_same_object_replays":7526,"literal_audits":5,"inherited_replay_credit":0,
      "whole_original_run_status":"FAILED","selected_successful_jobs":["prefix","common05"],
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
    boundary={"schema":"p196.public-native.completed-run6-source-boundary.v1",
      "run6_source":old_key,"run6_selection":C.pin(C.encoded(prior_selection)),
      "run6_source_boundary":prior_boundary,"current_input_inventory":C.pin(C.encoded(observed["files"])),
      "current_graph":C.pin(C.encoded(observed["graph"])),"current_weights":C.pin(C.encoded(observed["weights"])),
      "source_changes":changes,"completed_modules":sorted(prefix),"completed_import_closure":True,
      "all_other8227_inputs_literal":True,"prior_replay_credit":0,"native_acceptance":False}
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

def run6_delivery(configuration):
    rows={a["role"]:a for a in configuration["original"]["artifacts"]}
    bridge=rows["prefix-product"];batch=rows["common05-product"]
    return {"schema":"p196.public-full.completed-run4-delivery.v1","repository":RUN6_PROVIDER["GITHUB_REPOSITORY"],
      "head":RUN6_PROVIDER["GITHUB_SHA"],"run_id":RUN6_PROVIDER["GITHUB_RUN_ID"],"attempt":"1",
      "bridge":{"partition":-1,"producer_job":"prefix","artifact_id":str(bridge["id"]),
        "artifact_digest":bridge["sha256"],"artifact_name":bridge["name"],
        "custody":copy.deepcopy(configuration["run6_original_custody_artifact"])},
      "parts":[{"partition":5,"producer_job":"common05","artifact_id":str(batch["id"]),
        "artifact_digest":batch["sha256"],"artifact_name":batch["name"]}]}

def copy_transport(source,destination,caps):
    source=Path(source);destination=Path(destination)
    rows=R6.R2.tree_inventory(source,caps)
    C.need(not destination.exists() and not destination.is_symlink(),"New exact owned validation copy")
    destination.mkdir(mode=0o700,parents=False)
    for name,row in rows.items():
        R6.R2.copy_file(source/name,destination/name,row["identity"],caps["max_file_bytes"])
    S.same(R6.R2.tree_inventory(destination,caps),rows,"Whole cloned transport inverse")
    return rows

def restore_run6(products,destination,configuration,held,prior,runtime_key,evidence,transport):
    """The literal native6 restore executes only in its genuine old source/provider/Root scope."""
    products=Path(products);destination=Path(destination);evidence=Path(evidence)
    C.need(not destination.exists() and not destination.is_symlink(),"No inherited build tree or replay ledger")
    work=evidence.parent/"run6-validation-products"
    copy_transport(products,work,configuration["artifact_limits"])
    selected=run6_delivery(configuration)
    prefix=R6.restore_current(work,destination,held["run6_configuration"],held["run6_held"],
       prior["source_key"],prior["selection"],6,runtime_key,RUN6_PROVIDER,prior["boundary"],
       prior["antecedent"],evidence,selected,S.module_pins(prior["source"]["files"]),X6,B.ROOT_PIN)
    C.need(len(prefix["modules"])==1239 and prefix["validated_prior_compilation_modules"]==1033
           and prefix["fresh_current_compilation_modules"]==206
           and prefix["kernel_replay_acceptance"] is False and prefix["inherited_replay_keys"]==0,
           "Exactly1033 validated prior plus206 successful common05 compilations, no replay transfer")
    C.need(set(prefix["modules"])==set().union(*(set(S.part(prior["selection"],i)["targets"]) for i in PREFIX)),
           "No extra or missing prior module")
    shutil.rmtree(work)
    C.need(not work.exists(),"Validation copy removed after exact restore")
    return prefix

def current_delivery(value,selection,index,provider):
    expected={"schema","repository","head","run_id","attempt","bridge","parts"}
    C.need(isinstance(value,dict) and set(value)==expected
           and value["schema"]=="p196.public-full.completed-run6-delivery.v1","Exact current delivery schema")
    for key,env in (("repository","GITHUB_REPOSITORY"),("head","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),("attempt","GITHUB_RUN_ATTEMPT")):
        C.need(type(value[key]) is str and value[key]==provider[env],"Exact current delivery provider")
    required=[i for i in S.predecessors(index) if i>=6]
    C.need(isinstance(value["parts"],list) and len(value["parts"])==len(required),"Exact fresh predecessor domain")
    ids=set()
    for number,row in [(-1,value["bridge"]),*list(zip(required,value["parts"]))]:
        fields={"partition","producer_job","artifact_id","artifact_digest","artifact_name"} | ({"custody"} if number==-1 else set())
        C.need(isinstance(row,dict) and set(row)==fields,"Complete current artifact fields")
        C.need(type(row["partition"]) is int and row["partition"]==number
               and row["producer_job"]==("prefix" if number==-1 else S.job(number))
               and row["artifact_name"]==(bridge_name(provider) if number==-1 else fresh_name(provider,number))
               and isinstance(row["artifact_id"],str) and re.fullmatch("[1-9][0-9]*",row["artifact_id"])
               and row["artifact_id"] not in ids and isinstance(row["artifact_digest"],str)
               and re.fullmatch("[0-9a-f]{64}",row["artifact_digest"]),"Unique exact same-run current artifact")
        ids.add(row["artifact_id"])
        if number==-1:
            receipt=row["custody"]
            C.need(isinstance(receipt,dict) and set(receipt)=={"artifact_id","artifact_digest","artifact_name"}
                   and isinstance(receipt["artifact_id"],str) and re.fullmatch("[1-9][0-9]*",receipt["artifact_id"])
                   and receipt["artifact_id"] not in ids and isinstance(receipt["artifact_digest"],str)
                   and re.fullmatch("[0-9a-f]{64}",receipt["artifact_digest"])
                   and receipt["artifact_name"]==custody_name(provider),
                   "Complete distinct current completed-run6 raw archive custody upload before prefix delivery")
            ids.add(receipt["artifact_id"])
    return value

def verify_run6_proof(proof,products,configuration,held,prior,runtime_key,transport):
    proof=Path(proof);products=Path(products)
    C.need(set(p.name for p in proof.iterdir())=={"providers","diagnostics","inventories","completed-custody.json"},
           "Complete separately retained run6 proof layout")
    custody=B.regular_json(proof/"completed-custody.json")[1]
    C.need(custody.get("schema")=="p196.public-native.completed-run6-acquisition.v1"
           and custody.get("status")=="COMPLETE_FOUR_RUN6_ARCHIVES_NO_NATIVE_ACCEPTANCE"
           and type(custody.get("original_LOG_requests")) is int and custody["original_LOG_requests"]==0
           and type(custody.get("remote_ref_writes")) is int and custody["remote_ref_writes"]==0
           and custody.get("native_acceptance") is False and custody.get("no_retry") is True,
           "Only separately authorized run6 archive custody, no native or ref authority")
    archives=configuration["original"]["artifacts"];keys={str(a["id"]) for a in archives}
    C.need(len(keys)==4 and set(custody["archives"])==set(custody["original_ZIP_requests"])==set(custody["signed_requests"])==keys
           and all(type(x) is int and x==1 for x in custody["original_ZIP_requests"].values())
           and all(type(x) is int and x in (0,1) for x in custody["signed_requests"].values())
           and type(custody["metadata_requests"]) is int and custody["metadata_requests"]==7,
           "Exactly four run6 ZIP requests and seven metadata requests, no retry")
    S.same(custody["closed_original_request_counts"],{str(i):0 for i in CLOSED_ORIGINAL_IDS},
           "All sixteen previously acquired archive endpoints remain closed")
    provider_root=proof/"providers"
    expected={"run.json",*[j["name"]+".json" for j in configuration["original"]["jobs"]],
              *[str(a["id"])+".json" for a in archives]}
    C.need(set(p.name for p in provider_root.iterdir())==expected,"All seven complete native6 provider records")
    transport.run_metadata(B.regular_json(provider_root/"run.json",4194304)[1],configuration)
    for job in configuration["original"]["jobs"]:
        transport.job_metadata(B.regular_json(provider_root/(job["name"]+".json"),4194304)[1],job,configuration)
    C.need(set(p.name for p in (proof/"diagnostics").iterdir())=={"prefix","common05"}
           and set(p.name for p in (proof/"inventories").iterdir())=={str(a["id"])+".json" for a in archives},
           "Exactly two successful run6 diagnostics and four full archive inventories")
    for archive in archives:
        transport.artifact_metadata(B.regular_json(provider_root/(str(archive["id"])+".json"),4194304)[1],archive,configuration)
        raw=need_identity(custody["archives"][str(archive["id"])],"Complete run6 raw archive identity")
        C.need(raw["bytes"]==archive["bytes"] and raw["sha256"]==archive["sha256"],"Complete selected raw ZIP identity")
        inventory=B.regular_json(proof/"inventories"/(str(archive["id"])+".json"))[1]
        S.same(inventory["raw_archive"],raw,"Run3 raw container and full decoded inventory agree")
        root=products/archive["name"] if archive["kind"]=="product" else proof/"diagnostics"/archive["producer"]
        R6.R2.validate_archive_inventory(inventory,root,archive)
    product_rows={a["producer"]:a for a in archives if a["kind"]=="product"}
    prefix_root=products/product_rows["prefix"]["name"]
    common_root=products/product_rows["common05"]["name"]
    prefix_raw,prefix_manifest=B.regular_json(prefix_root/"manifest.json")
    common_raw,common_envelope=B.regular_json(common_root/"manifest.json")
    batch_raw,batch=B.regular_json(common_root/"current-batch.json")
    C.need(prefix_raw==C.encoded(prefix_manifest) and common_raw==C.encoded(common_envelope)
           and batch_raw==C.encoded(batch),"Complete literal native6 product manifest serializations")
    S.same(common_envelope["literal_current_batch"],C.pin(batch_raw),"Exact native6 common05 batch")
    S.same(common_envelope["completed_run4_bridge"],C.pin(prefix_raw),"Common05 uses the same complete1033 bridge")
    nested=R6.verify_run4_proof(prefix_root/"proof",prefix_root/"run4_products",
              held["run6_configuration"],held["run6_held"],prior["antecedent"],runtime_key,X6)
    S.same(nested[0]["Root_input"],B.ROOT_PIN,"Nested provenance stays under genuine native6 Root selection")
    checks=[transport.verify_diagnostic(proof/"diagnostics"/producer,producer,configuration,held,prior,
               prefix_manifest,common_envelope,batch,runtime_key,nested) for producer in ("prefix","common05")]
    return custody,checks

def bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,proof,old_prefix):
    return {"schema":"p196.public-full.completed-run6-compilation-bridge.v1",
      "status":"COMPLETE_VALIDATED_RUN6_COMPILATION_PREFIX_ONLY",
      "configuration":C.pin(C.encoded(configuration)),"current_source":source,
      "current_selection":C.pin(C.encoded(selection)),"runtime_key":runtime_key,"provider":provider,
      "run6_source":boundary["run6_source"],"run6_selection":boundary["run6_selection"],
      "run6_provider":RUN6_PROVIDER,"run6_Root_input":B.ROOT_PIN,
      "run6_artifacts":configuration["original"]["artifacts"],"run6_custody":C.pin(C.encoded(proof)),
      "whole_run6_status":"FAILED","successful_partitions":[0,1,2,3,4,5],"source_boundary":boundary,
      "manifests":old_prefix["manifests"],"files":old_prefix["files"],"modules":old_prefix["modules"],
      "current_fresh_compilation_credit":0,"validated_prior_compilation_modules":1239,
      "underlying_validated_compilation_modules":1033,"successful_run6_fresh_compilation_modules":206,
      "kernel_replay_acceptance":False,"inherited_replay_keys":0,"private_cache":False,
      "Root_native_acceptance":None,
      "qualification":"The four newly selected run6 raw archives remain in this prefix job's separate custody artifact. This bridge retains their whole decoded products, original manifests, complete diagnostics, native metadata, CRC inventories and exact container identities. The nested sixteen older raw containers stay closed: their exact previously retained inventories and decoded products are revalidated by the literal old restore in its real old scope, without another endpoint request or a claim to reread absent raw containers. Every current module still requires fresh same-object official replay."}

def publish_bridge(products,destination,configuration,held,source,selection,runtime_key,provider,boundary,proof_root,prefix):
    destination=Path(destination)
    C.need(not destination.exists() and not destination.is_symlink(),"New complete current bridge directory")
    destination.mkdir(mode=0o700,parents=False)
    copy_transport(products,destination/"run6_products",configuration["artifact_limits"])
    shutil.copytree(proof_root,destination/"proof",symlinks=False)
    proof=B.regular_json(destination/"proof/completed-custody.json")[1]
    certificate=bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,proof,prefix)
    C.atomic(destination/"manifest.json",certificate,initial=True)
    R6.R2.tree_inventory(destination,configuration["artifact_limits"])
    return certificate

def restore_bridge(directory,destination,configuration,held,source,selection,runtime_key,provider,boundary,prior,evidence,transport,root_input):
    directory=Path(directory)
    C.need(set(p.name for p in directory.iterdir())=={"manifest.json","run6_products","proof"},
           "Exact explicit completed-run6 bridge layout")
    R6.R2.tree_inventory(directory,configuration["artifact_limits"])
    raw,certificate=B.regular_json(directory/"manifest.json")
    C.need(raw==C.encoded(certificate),"Deterministic complete current bridge manifest")
    custody,checks=verify_run6_proof(directory/"proof",directory/"run6_products",
                                   configuration,held,prior,runtime_key,transport)
    S.same(custody["Root_input"],root_input,"Run2 archive acquisition binds the exact current Root input")
    old=restore_run6(directory/"run6_products",destination,configuration,held,prior,runtime_key,evidence,transport)
    expected=bridge_certificate(configuration,held,source,selection,runtime_key,
           {**provider,"GITHUB_JOB":"prefix"},boundary,custody,old)
    S.same(certificate,expected,"Whole current bridge reconstructed from literal run6 provenance and bytes")
    C.need(len(old["modules"])==1239,"No unselected prior compilation membership")
    C.atomic(Path(evidence)/"completed-run6-admission.json",
             {"certificate":C.pin(raw),"diagnostics":checks,"prior_manifests":old["manifests"],
              "current_source":source,"fresh_replay_credit":0,"Root_native_acceptance":None},initial=True)
    return old,C.pin(raw)

def emit_fresh(build,destination,configuration,selection,index,source,runtime_key,provider,phase,prefix,calls,context,pins,bridge):
    result=S.emit(build,destination,selection,index,source,runtime_key,provider,phase,
                  configuration["artifact_limits"],prefix,calls,context,pins)
    destination=Path(destination)
    raw=(destination/"manifest.json").read_bytes()
    C.need(raw==C.encoded(result),"Literal fresh S.emit bytes")
    os.rename(destination/"manifest.json",destination/"current-batch.json")
    envelope={"schema":"p196.public-full.completed-run6-suffix-envelope.v1",
              "status":"COMPLETE_CURRENT_SUFFIX_COMPILATION_BATCH",
              "literal_current_batch":C.pin(raw),"completed_run6_bridge":bridge,
              "configuration":C.pin(C.encoded(configuration)),"partition":index,
              "provider":provider,"validated_prior_compilation_prefix_modules":1239,
              "fresh_compiled_modules":len(S.part(selection,index)["targets"]),
              "inherited_replay_keys":0,"kernel_replay_acceptance":False,"Root_native_acceptance":None}
    C.atomic(destination/"manifest.json",envelope,initial=True)
    return envelope,result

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

def restore_suffix(products,destination,configuration,held,source,selection,index,runtime_key,provider,evidence,delivered,pins,original,bridge,prior):
    """Called only after the production original bridge check; separately exercised with real files."""
    products=Path(products);evidence=Path(evidence)
    required=[i for i in S.predecessors(index) if i>=6]
    manifests={int(k):v for k,v in original["manifests"].items()};rows_by_part={}
    for i in PREFIX:
        rows_by_part[i]={n:r for n,r in original["files"].items()
                        if prior["selection"]["module_owners"][P.output_module(n,set(original["modules"]))]==i}
    received=[{"origin":"completed-run6-compilation-prefix","current_artifact":delivered["bridge"],"bridge":bridge}]
    for number,artifact in zip(required,delivered["parts"]):
        row=S.part(selection,number);directory=products/artifact["artifact_name"]
        C.need(directory.is_dir() and not directory.is_symlink()
               and set(p.name for p in directory.iterdir())=={"manifest.json","current-batch.json","payload"},
               "Exact fresh envelope plus literal S.emit layout")
        _,envelope=B.regular_json(directory/"manifest.json")
        raw,value=B.regular_json(directory/"current-batch.json")
        expected_envelope={"schema":"p196.public-full.completed-run6-suffix-envelope.v1",
              "status":"COMPLETE_CURRENT_SUFFIX_COMPILATION_BATCH",
              "literal_current_batch":C.pin(raw),"completed_run6_bridge":bridge,
              "configuration":C.pin(C.encoded(configuration)),"partition":number,
              "provider":{**provider,"GITHUB_JOB":S.job(number)},"validated_prior_compilation_prefix_modules":1239,
              "fresh_compiled_modules":len(row["targets"]),
              "inherited_replay_keys":0,"kernel_replay_acceptance":False,"Root_native_acceptance":None}
        S.same(envelope,expected_envelope,"Truthful exact suffix origin envelope")
        C.need(raw==C.encoded(value)
               and value.get("schema")=="p196.public-full.same-run-shared-products.v1"
               and value.get("status")=="COMPLETE_CURRENT_SHARED_COMPILATION_BATCH"
               and type(value.get("partition")) is int and value["partition"]==number,"Literal complete current S.emit record")
        for key,want in (("selection",C.pin(C.encoded(selection))),("source",source),
                         ("runtime_key",runtime_key),("targets",row["targets"])):
            S.same(value.get(key),want,"Exact fresh product "+key)
        for key in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW"):
            C.need(type(value["provider"].get(key)) is str and value["provider"][key]==provider[key],
                   "No cross-run or cross-source fresh suffix product")
        C.need(value["provider"].get("GITHUB_JOB")==S.job(number)
               and value.get("kernel_replay_acceptance") is False and value.get("private_cache") is False
               and type(value.get("inherited_replay_keys")) is int and value["inherited_replay_keys"]==0,
               "Exact current producer without replay promotion")
        S.same(value["predecessor_manifests"],{str(i):manifests[i] for i in row["predecessors"]},
               "Complete exact mixed-origin predecessor manifest lineage")
        prior=S.prefix_rows(rows_by_part,row["predecessors"])
        S.same(value["prerequisite_inventory"],C.pin(C.encoded(prior)),"Every exact original or fresh prerequisite byte")
        C.successful(value["compile_command"])
        S.same(value["compile_command"]["argv"],S.command(selection,number),"Exact fresh finite batch command")
        S.validate_calls(value["compiled_calls"],value["native_context"],selection,number,source,runtime_key,pins)
        observed=P.census(directory/"payload",set(row["targets"]),configuration["artifact_limits"])
        S.same(observed,value["files"],"Every fresh delivered product byte")
        C.need(type(value.get("file_count")) is int and value["file_count"]==len(observed)
               and type(value.get("total_bytes")) is int
               and value["total_bytes"]==sum(r["identity"]["bytes"] for r in observed.values()),"Complete fresh count and byte census")
        for name,entry in observed.items():
            target=Path(destination)/name;target.parent.mkdir(parents=True,exist_ok=True)
            C.need(not target.exists() and not target.is_symlink(),"One physical output per original or fresh owner")
            os.replace(directory/"payload"/name,target);os.chmod(target,0o644)
            C.match(target,entry["identity"],configuration["artifact_limits"]["max_file_bytes"])
        with (evidence/("shared-batch-%02d-manifest.json"%number)).open("xb") as out:
            out.write(raw);out.flush();os.fsync(out.fileno())
        manifests[number]=C.pin(raw);rows_by_part[number]=observed
        received.append({"origin":"current-fresh-compilation","partition":number,"artifact":artifact,
                         "manifest":C.pin(raw),"file_count":len(observed),"total_bytes":value["total_bytes"]})
    all_indices=S.predecessors(index);combined=S.prefix_rows(rows_by_part,all_indices)
    modules=set().union(*(set(S.part(selection,i)["targets"]) for i in all_indices))
    S.same(P.census(destination,modules,configuration["artifact_limits"]),combined,"Complete current original-plus-fresh union")
    return {"schema":"p196.public-full.completed-run6-current-prefix.v1","received":received,
      "manifests":{str(i):manifests[i] for i in all_indices},"files":combined,"modules":sorted(modules),
      "compilation_owners":{n:selection["module_owners"][n] for n in sorted(modules)},
      "completed_run6_bridge":bridge,"validated_prior_compilation_modules":1239,
      "fresh_current_compilation_modules":len(modules)-1239,"kernel_replay_acceptance":False,
      "inherited_replay_keys":0,"Root_acceptance":None,
      "inverse":"Each original or current literal producer manifest retains its actual provider/source/selection scope. Exact typed output rows reconstruct each distinct module owner; raw original archives remain separately retained."}

