#!/usr/bin/env python3
"""Admit only the completed run8 source-identical prefix; no inherited replay credit."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil

BOOTSTRAP_PIN={"bytes":3354,"sha256":"35bc4861dd6b0df898b86f7381a39ceaa2243eb2662def2b3bf3d36f4b2e82e9","git_blob":"3885264ce47366e91e5512fbde770d7d1b29f0a3"}
def bootstrap():
    path=Path(__file__).with_name("existence_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact Existence bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R8,X8=B.C,B.P,B.S,B.R8,B.X8

REQUIRED=7526
REUSED=1239
FRESH=6287
PREFIX=(0,1,2,3,4,5)
REPAIR_OWNERS={"P196.Periodic.Bulk.BulkArithmetic.Existence":6}
CLOSED_ORIGINAL_IDS=(18387478095,18387997439,18389741361,18389851631,18391292406,18391676330,18399436986,18399813691,18399991726,18400060213,18404139861,18404563420,18405468057,18406286056,18410468481,18411855226,18417864183,18418447218,18419978038,18420566634,18424259969,18426125607)
RUN8_SOURCE={"commit":"a4a74029f0a6b6f15eb7bc53fee536ee5ba4ddd8","lean_tree":"220372b999c92c47158c031a350869eefb43f9ae","tree":"ff73e9a45f9b7d75f05bf0677ef2f5fc1ee1c280"}
RUN8_PROVIDER={"GITHUB_EVENT_NAME":"push","GITHUB_REF":"refs/heads/organization/synthetic-migration-fixtures-01","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"53211896484","GITHUB_SHA":"5185656b59a53f521b4cbcb9f71c3cb0b3080944","GITHUB_WORKFLOW":"Public exact-prefix continued P196 full verification"}


def need_identity(value,label):
    return R8.need_identity(value,label)


def data(configuration):
    old_cfg,old_held,old_root=B.previous_data()
    expected={"source-repairs.json","run8-providers.json"}
    C.need(isinstance(configuration.get("data"),dict) and set(configuration["data"])==expected,
           "Exactly two current source/provenance data records")
    values={}
    for name,pin in configuration["data"].items():
        need_identity(pin,"Whole current data")
        C.match(B.PACKAGE/name,pin,16777216)
        values[name]=B.regular_json(B.PACKAGE/name)[1]
    C.need(configuration["run8_controls"]==B.MANIFEST_PIN
           and configuration["run8_Root_input"]==B.ROOT_PIN,"Exact completed run8 control and Root provenance")
    return {"run8_configuration":old_cfg,"run8_held":old_held,"run8_root":old_root,
            "source_edits":values["source-repairs.json"],"run8_providers":values["run8-providers.json"]}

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
    old_cfg=held["run8_configuration"];old_held=held["run8_held"];edits=held["source_edits"]
    S.same(old_cfg["current"],RUN8_SOURCE,"Genuine immutable run8 source snapshot")
    S.same(configuration["exact_domain"],{"modules":7526,"lean_files":8220,"inputs":8230,
      "registry_fragments":689,"completed_parts":[0,1,2,3,4,5],"completed_modules":1239,
      "underlying_completed_prefix_modules":1033,"run6_common05_modules":206,"fresh_suffix_modules":6287,
      "common_batches":32,"batches":36,"required_fresh_official_replays":7526,"required_literal_audits":5},
      "Exact finite completed-prefix continuation domain")
    C.need(isinstance(edits,dict) and set(edits)=={"schema","run8_native_source","current_snapshot","physical_proof","files"}
           and edits["schema"]=="p196.public-native.common06-existence-repair.v1",
           "Exact separately reviewed source-pair domain")
    S.same(edits["run8_native_source"],RUN8_SOURCE,"Source inverses start at the actual run8 native domain")
    S.same(edits["current_snapshot"],configuration["current"],"Exact repaired physical candidate")
    need_identity(edits["physical_proof"],"Whole actual repaired-source proof")
    S.same(edits["physical_proof"],configuration["source_repair_actual"],"Root-selected physical source receipt")
    rows=edits["files"]
    C.need(isinstance(rows,list) and len(rows)==1
           and [r["path"] for r in rows]==sorted("lean/"+m.replace(".","/")+".lean" for m in REPAIR_OWNERS),
           "Exactly one selected source repair in the fresh suffix")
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
    prior_selection,prior_automatic,prior_boundary,antecedent=R8.source_boundary(old_cfg,old_held,prior)
    old_key=source_key(old_cfg,prior)
    S.same(C.pin(C.encoded(prior_selection)),configuration["run8_selected_plan"],
           "Whole reconstructed native8 plan matches its retained original marker")
    S.same(old_key,configuration["run8_source_key"],
           "Whole original native8 source inventory and mathematical graph identity")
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
    selection["status"]="SOURCE_FROZEN_COMPLETED_RUN8_PREFIX_NO_NATIVE_ACCEPTANCE"
    selection["graph_sha256"]=automatic["graph_sha256"]
    selection["literal_four_plan"]=automatic["literal_four_plan"]
    selection["continuation"]={"schema":"p196.public-native.completed-run8-membership-continuation.v1",
      "run8_source":old_key,"run8_selection":C.pin(C.encoded(prior_selection)),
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
    boundary={"schema":"p196.public-native.completed-run8-source-boundary.v1",
      "run8_source":old_key,"run8_selection":C.pin(C.encoded(prior_selection)),
      "run8_source_boundary":prior_boundary,"current_input_inventory":C.pin(C.encoded(observed["files"])),
      "current_graph":C.pin(C.encoded(observed["graph"])),"current_weights":C.pin(C.encoded(observed["weights"])),
      "source_changes":changes,"completed_modules":sorted(prefix),"completed_import_closure":True,
      "all_other8229_inputs_literal":True,"prior_replay_credit":0,"native_acceptance":False}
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

def run8_delivery(configuration):
    rows={a["role"]:a for a in configuration["original"]["artifacts"]}
    bridge=rows["prefix-product"]
    return {"schema":"p196.public-full.completed-run6-delivery.v1","repository":RUN8_PROVIDER["GITHUB_REPOSITORY"],
      "head":RUN8_PROVIDER["GITHUB_SHA"],"run_id":RUN8_PROVIDER["GITHUB_RUN_ID"],"attempt":"1",
      "bridge":{"partition":-1,"producer_job":"prefix","artifact_id":str(bridge["id"]),
        "artifact_digest":bridge["sha256"],"artifact_name":bridge["name"],
        "custody":copy.deepcopy(configuration["run8_original_custody_artifact"])},
      "parts":[]}

def copy_transport(source,destination,caps):
    return R8.copy_transport(source,destination,caps)

def restore_run8(products,destination,configuration,held,prior,runtime_key,evidence,transport):
    """Validate the original native8 prefix only in its genuine source/provider/Root scope."""
    products=Path(products);destination=Path(destination);evidence=Path(evidence)
    C.need(not destination.exists() and not destination.is_symlink(),"No inherited build tree or replay ledger")
    work=evidence.parent/"run8-validation-products"
    copy_transport(products,work,configuration["artifact_limits"])
    selected=run8_delivery(configuration)
    prefix=R8.restore_current(work,destination,held["run8_configuration"],held["run8_held"],
       prior["source_key"],prior["selection"],6,runtime_key,RUN8_PROVIDER,prior["boundary"],
       prior["antecedent"],evidence,selected,S.module_pins(prior["source"]["files"]),X8,B.ROOT_PIN)
    C.need(len(prefix["modules"])==1239 and prefix["validated_prior_compilation_modules"]==1239
           and prefix["fresh_current_compilation_modules"]==0
           and prefix["kernel_replay_acceptance"] is False and prefix["inherited_replay_keys"]==0,
           "Exactly1239 validated prior compilations, zero native8 fresh prefix compilations or replay transfer")
    C.need(set(prefix["modules"])==set().union(*(set(S.part(prior["selection"],i)["targets"]) for i in PREFIX)),
           "No extra or missing prior module")
    shutil.rmtree(work)
    C.need(not work.exists(),"Validation copy removed after exact restore")
    return prefix

def current_delivery(value,selection,index,provider):
    return R8.current_delivery(value,selection,index,provider)

def verify_run8_proof(proof,products,configuration,held,prior,runtime_key,transport):
    proof=Path(proof);products=Path(products)
    C.need(set(p.name for p in proof.iterdir())=={"providers","diagnostics","inventories","completed-custody.json","diagnostic-first.json"},
           "Complete separately retained run8 proof layout")
    custody=B.regular_json(proof/"completed-custody.json")[1]
    C.need(custody.get("schema")=="p196.public-native.completed-run8-acquisition.v1"
           and custody.get("status")=="QUARANTINED_TWO_RUN8_ARCHIVES_NO_RESTORE"
           and type(custody.get("original_LOG_requests")) is int and custody["original_LOG_requests"]==0
           and type(custody.get("remote_ref_writes")) is int and custody["remote_ref_writes"]==0
           and custody.get("native_acceptance") is False and custody.get("no_retry") is True,
           "Only separately authorized run8 archive custody, no native or ref authority")
    archives=configuration["original"]["artifacts"];keys={str(a["id"]) for a in archives}
    C.need(len(keys)==2 and set(custody["archives"])==set(custody["original_ZIP_requests"])==set(custody["signed_requests"])==keys
           and all(type(x) is int and x==1 for x in custody["original_ZIP_requests"].values())
           and all(type(x) is int and x in (0,1) for x in custody["signed_requests"].values())
           and type(custody["metadata_requests"]) is int and custody["metadata_requests"]==4,
           "Exactly two run8 ZIP requests and four metadata requests, no retry")
    S.same(custody["closed_original_request_counts"],{str(i):0 for i in CLOSED_ORIGINAL_IDS},
           "All twenty-two ineligible archive endpoints remain closed")
    S.same(custody.get("request_order"),[a["id"] for a in archives],
           "The selected small diagnostic preceded the single quarantined product request")
    diagnostic=next(a for a in archives if a["kind"]=="diagnostic")
    first_raw,first=B.regular_json(proof/"diagnostic-first.json")
    C.need(first_raw==C.encoded(first),"Whole deterministic diagnostic-first receipt")
    S.same(custody.get("diagnostic_first"),first,"Acquisition journal binds the complete diagnostic-first result")
    first_check=transport.verify_diagnostic_first(proof/"diagnostics"/"prefix","prefix",
                    configuration,held,prior,runtime_key)
    inv_raw=B.regular_json(proof/"inventories"/(str(diagnostic["id"])+".json"))[0]
    S.same(first,{"schema":"p196.public-native.run8-diagnostic-first.v1",
                "status":"DIAGNOSTIC_COMPLETE_PRODUCT_STILL_UNREQUESTED",
                "archive_id":diagnostic["id"],"archive":custody["archives"][str(diagnostic["id"])],
                "inventory":C.pin(inv_raw),"validation":first_check,
                "product_requests_at_check":0,"object_restoration_performed":False,
                "native_acceptance":False},"Complete original diagnostic-first validation reconstructed")
    provider_root=proof/"providers"
    expected={"run.json","prefix.json",*[str(a["id"])+".json" for a in archives]}
    C.need(set(p.name for p in provider_root.iterdir())==expected,"All four complete native8 provider records")
    transport.run_metadata(B.regular_json(provider_root/"run.json",4194304)[1],configuration)
    for job in configuration["original"]["jobs"]:
        transport.job_metadata(B.regular_json(provider_root/(job["name"]+".json"),4194304)[1],job,configuration)
    C.need(set(p.name for p in (proof/"diagnostics").iterdir())=={"prefix"}
           and set(p.name for p in (proof/"inventories").iterdir())=={str(a["id"])+".json" for a in archives},
           "One successful run8 diagnostic and two full archive inventories")
    for archive in archives:
        transport.artifact_metadata(B.regular_json(provider_root/(str(archive["id"])+".json"),4194304)[1],archive,configuration)
        raw=need_identity(custody["archives"][str(archive["id"])],"Complete run8 raw archive identity")
        C.need(raw["bytes"]==archive["bytes"] and raw["sha256"]==archive["sha256"],"Complete selected raw ZIP identity")
        inventory=B.regular_json(proof/"inventories"/(str(archive["id"])+".json"))[1]
        S.same(inventory["raw_archive"],raw,"Raw container and full decoded inventory agree")
        root=products/archive["name"] if archive["kind"]=="product" else proof/"diagnostics"/archive["producer"]
        B.R2.validate_archive_inventory(inventory,root,archive)
    product_rows=[a for a in archives if a["kind"]=="product"]
    C.need(len(product_rows)==1 and product_rows[0]["producer"]=="prefix","Only the complete successful prefix product")
    prefix_root=products/product_rows[0]["name"]
    prefix_raw,prefix_manifest=B.regular_json(prefix_root/"manifest.json")
    C.need(prefix_raw==C.encoded(prefix_manifest),"Complete literal native8 product manifest serialization")
    nested=R8.verify_run7_proof(prefix_root/"proof",prefix_root/"run7_products",
              held["run8_configuration"],held["run8_held"],prior["antecedent"],runtime_key,X8)
    S.same(nested[0]["Root_input"],B.ROOT_PIN,"Nested provenance stays under genuine native8 Root selection")
    checks=[transport.verify_diagnostic(proof/"diagnostics"/"prefix","prefix",configuration,held,prior,
               prefix_manifest,runtime_key,nested)]
    old_raw,old_journal=B.regular_json(prefix_root/"proof/completed-custody.json")
    S.same(old_journal,nested[0],"Complete nested runtime journal returned by literal native8 validation")
    execution=B.regular_json(proof/"diagnostics/prefix/p196-public-evidence/execution.json")[1]
    barrier=journal_closure(custody,first,old_raw,old_journal,execution,configuration,held)
    return custody,checks,barrier


def journal_closure(custody,first,old_raw,old_journal,execution,configuration,held):
    """Close actual historical counters before any current object restoration."""
    C.need(isinstance(old_raw,bytes) and old_raw==C.encoded(old_journal),
           "Complete original runtime journal bytes, no reconstructed missing record")
    identity=C.pin(old_raw)
    S.same(identity,execution["run7_custody"],"Original execution binds the whole recovered native8 journal")
    S.same(identity,first["validation"]["pending_original_journal"],"The diagnostic-first record binds that same journal")
    C.need(old_journal.get("schema")=="p196.public-native.completed-run7-acquisition.v1"
           and old_journal.get("status")=="COMPLETE_TWO_RUN7_ARCHIVES_NO_NATIVE_ACCEPTANCE"
           and old_journal.get("no_retry") is True and old_journal.get("native_acceptance") is False
           and type(old_journal.get("original_LOG_requests")) is int and old_journal["original_LOG_requests"]==0
           and type(old_journal.get("remote_ref_writes")) is int and old_journal["remote_ref_writes"]==0,
           "Complete native8 runtime acquisition result, no broader acceptance")
    S.same(old_journal["Root_input"],B.ROOT_PIN,"Actual original journal preserves genuine native8 Root authority")
    known=held["run8_root"]["closed_older_request_counts"]
    S.same(known,configuration["journal_barrier"]["known_closed_historical_counts"],
           "Twenty prior historical counts come from the exact original Root record")
    C.need(len(known)==20 and all(type(v) is int and v==1 for v in known.values()),
           "Twenty observed historical counts, no assumed lifetime-zero history")
    old_ids={str(a["id"]) for a in held["run8_configuration"]["original"]["artifacts"]}
    C.need(len(old_ids)==2 and old_ids==set(configuration["journal_barrier"]["required_native8_historical_counts"]),
           "Only the two native8-owned historical acquisitions")
    C.need(set(old_journal["archives"])==set(old_journal["original_ZIP_requests"])==set(old_journal["signed_requests"])==old_ids
           and all(type(v) is int and v==1 for v in old_journal["original_ZIP_requests"].values())
           and all(type(v) is int and v in (0,1) for v in old_journal["signed_requests"].values())
           and type(old_journal["metadata_requests"]) is int and old_journal["metadata_requests"]==4,
           "Both complete historical acquisitions have actual once-only counters")
    S.same(old_journal["closed_original_request_counts"],{k:0 for k in known},
           "Native8 did not reopen any of the twenty closed originals")
    C.need(all(type(v) is int for v in old_journal["closed_original_request_counts"].values()),
           "Historical zero request counts are exact integers")
    for archive in held["run8_configuration"]["original"]["artifacts"]:
        pin=need_identity(old_journal["archives"][str(archive["id"])],"Whole retained historical container")
        C.need(pin["bytes"]==archive["bytes"] and pin["sha256"]==archive["sha256"],
               "Recovered journal binds the exact two historical raw containers")
    C.need(configuration["journal_barrier"]["observed_native8_historical_counts"] is None,
           "No source configuration fabricates a historical observation")
    S.same(old_journal["original_ZIP_requests"],configuration["journal_barrier"]["required_native8_historical_counts"],
           "The pending required values are now independently observed in the complete journal")
    S.same(custody["closed_original_request_counts"],{str(i):0 for i in CLOSED_ORIGINAL_IDS},
           "This current consumer requested none of the22 historical endpoints")
    C.need(all(type(v) is int and v==0 for v in custody["closed_original_request_counts"].values()),
           "Current closed-endpoint zero counters are exact integers")
    C.need(type(first["product_requests_at_check"]) is int and first["product_requests_at_check"]==0
           and first["object_restoration_performed"] is False and first["native_acceptance"] is False,
           "Diagnostic-first was complete before the product request or any restore")
    S.same(first["validation"]["execution"],configuration["execution_pins"]["prefix"],
           "Original complete execution is authenticated before the barrier")
    counts={**known,**old_journal["original_ZIP_requests"]}
    C.need(len(counts)==22 and set(counts)=={str(i) for i in CLOSED_ORIGINAL_IDS},
           "Exactly22 distinct observed historical acquisitions close")
    return {"schema":"p196.public-native.completed-run8-journal-closure.v1",
      "status":"COMPLETE_ORIGINAL_RUNTIME_JOURNAL_CLOSED_BEFORE_RESTORE",
      "original_run":configuration["original"]["run"],"original_Root_input":B.ROOT_PIN,
      "execution":configuration["execution_pins"]["prefix"],"original_journal_identity":identity,
      "complete_original_journal":old_journal,"observed_historical_original_request_counts":counts,
      "diagnostic_first":C.pin(C.encoded(first)),"current_Root_input":custody["Root_input"],
      "current_acquisition_journal":C.pin(C.encoded(custody)),
      "current_original_ZIP_requests":custody["original_ZIP_requests"],
      "current_ineligible_endpoint_requests":custody["closed_original_request_counts"],
      "object_restoration_performed":False,"prior_kernel_replay_credit":0,"native_acceptance":False}

def bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,proof,old_prefix,barrier):
    return {"schema":"p196.public-full.completed-run8-compilation-bridge.v1",
      "status":"COMPLETE_VALIDATED_RUN8_COMPILATION_PREFIX_ONLY",
      "configuration":C.pin(C.encoded(configuration)),"current_source":source,
      "complete_runtime_journal_barrier":barrier,
      "current_selection":C.pin(C.encoded(selection)),"runtime_key":runtime_key,"provider":provider,
      "run8_source":boundary["run8_source"],"run8_selection":boundary["run8_selection"],
      "run8_provider":RUN8_PROVIDER,"run8_Root_input":B.ROOT_PIN,
      "run8_artifacts":configuration["original"]["artifacts"],"run8_custody":C.pin(C.encoded(proof)),
      "whole_run8_status":"FAILED","successful_partitions":[0,1,2,3,4,5],"source_boundary":boundary,
      "manifests":old_prefix["manifests"],"files":old_prefix["files"],"modules":old_prefix["modules"],
      "current_fresh_compilation_credit":0,"validated_prior_compilation_modules":1239,
      "underlying_validated_compilation_modules":1239,"successful_run8_fresh_compilation_modules":0,
      "kernel_replay_acceptance":False,"inherited_replay_keys":0,"private_cache":False,
      "Root_native_acceptance":None,
      "qualification":"The two newly selected run8 raw archives remain in this prefix job's separate custody artifact. Their complete decoded products, original manifests, diagnostics, provider metadata, CRC inventories and exact container identities are retained. All twenty-two older raw containers stay closed: their already-retained inventories and decoded evidence are revalidated by the literal old restore in its exact original scope, without another endpoint request or a claim to reread absent raw containers. The oversized original custody aggregate is an unselected provenance reference. Every current object still requires fresh same-object official replay."}

def publish_bridge(products,destination,configuration,held,source,selection,runtime_key,provider,boundary,proof_root,prefix,barrier):
    destination=Path(destination)
    C.need(not destination.exists() and not destination.is_symlink(),"New complete current bridge directory")
    destination.mkdir(mode=0o700,parents=False)
    copy_transport(products,destination/"run8_products",configuration["artifact_limits"])
    shutil.copytree(proof_root,destination/"proof",symlinks=False)
    proof=B.regular_json(destination/"proof/completed-custody.json")[1]
    certificate=bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,proof,prefix,barrier)
    C.atomic(destination/"manifest.json",certificate,initial=True)
    B.R2.tree_inventory(destination,configuration["artifact_limits"])
    return certificate

def restore_bridge(directory,destination,configuration,held,source,selection,runtime_key,provider,boundary,prior,evidence,transport,root_input):
    directory=Path(directory)
    C.need(set(p.name for p in directory.iterdir())=={"manifest.json","run8_products","proof"},
           "Exact explicit completed-run8 bridge layout")
    B.R2.tree_inventory(directory,configuration["artifact_limits"])
    raw,certificate=B.regular_json(directory/"manifest.json")
    C.need(raw==C.encoded(certificate),"Deterministic complete current bridge manifest")
    custody,checks,barrier=verify_run8_proof(directory/"proof",directory/"run8_products",
                                   configuration,held,prior,runtime_key,transport)
    S.same(custody["Root_input"],root_input,"Run2 archive acquisition binds the exact current Root input")
    old=restore_run8(directory/"run8_products",destination,configuration,held,prior,runtime_key,evidence,transport)
    expected=bridge_certificate(configuration,held,source,selection,runtime_key,
           {**provider,"GITHUB_JOB":"prefix"},boundary,custody,old,barrier)
    S.same(certificate,expected,"Whole current bridge reconstructed from literal run8 provenance and bytes")
    C.need(len(old["modules"])==1239,"No unselected prior compilation membership")
    C.atomic(Path(evidence)/"completed-run8-admission.json",
             {"certificate":C.pin(raw),"diagnostics":checks,"prior_manifests":old["manifests"],
              "current_source":source,"fresh_replay_credit":0,"complete_runtime_journal_barrier":barrier,"Root_native_acceptance":None},initial=True)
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
    return R8.emit_fresh(*args,**kwargs)

def restore_suffix(*args,**kwargs):
    return R8.restore_suffix(*args,**kwargs)
