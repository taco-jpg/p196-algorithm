#!/usr/bin/env python3
"""Explicit source and artifact bridge; old restore and fresh emit remain literal."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat

BOOTSTRAP_PIN={"bytes":3577,"sha256":"9937980462ef5c29c5deb597ad079db54e4872ebc02fe04db6a1ad6e3095007e","git_blob":"d3d469226b8fda4256be75884ec7f40fcb601fef"}
def bootstrap():
    path=Path(__file__).with_name("resume_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact continuation bootstrap")
    spec=importlib.util.spec_from_file_location("resume_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S=B.C,B.P,B.S

PREFIX=(0,1,2)
REQUIRED=7526
REUSED=619
FRESH=6907

def need_identity(value,label):
    C.need(isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
           and type(value["bytes"]) is int and value["bytes"]>=0
           and isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"])
           and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]),label)
    return value

def data(configuration):
    result={}
    C.need(set(configuration["data"])=={"original-inputs.json","original-graph.json","original-plan.json",
                                      "Cores-pair.json","original-providers.json","independent-source.json",
                                      "independent-registry.json","original-registry.json"},"Eight exact source-data files")
    for name,pin in configuration["data"].items():
        path=B.PACKAGE/name;C.match(path,pin,16777216)
        result[name]=B.regular_json(path)[1]
    S.same(configuration["old_controls"],B.OLD_PINS,"All eleven predecessor files remain literal")
    C.need(B.unchanged_old_controls(),"Complete unchanged predecessor source")
    return result

def old_delivery(configuration,index=3):
    provider=configuration["original"]["provider"]
    rows={a["partition"]:a for a in configuration["original"]["artifacts"] if a["kind"]=="product"}
    C.need(set(rows)==set(PREFIX),"Exactly three completed original products")
    value={"schema":"p196.public-full.shared-artifact-delivery.v1",
           "repository":provider["GITHUB_REPOSITORY"],"head":provider["GITHUB_SHA"],
           "run_id":provider["GITHUB_RUN_ID"],"attempt":provider["GITHUB_RUN_ATTEMPT"],"parts":[]}
    for number in S.predecessors(index):
        a=rows[number]
        value["parts"].append({"partition":number,"producer_job":S.job(number),
          "artifact_id":str(a["id"]),"artifact_digest":a["sha256"],"artifact_name":a["name"]})
    return value

def source_boundary(configuration,held,observed):
    domain=configuration["exact_domain"]
    S.same(domain,{"modules":7526,"lean_files":8220,"inputs":8230,"registry_fragments":689,
      "old_prefix_parts":[0,1,2],"old_prefix_modules":619,"fresh_suffix_modules":6907,
      "common_batches":32,"batches":36,"required_fresh_official_replays":7526,"required_literal_audits":5},
      "Exact selected current continuation domain")
    old=held["original-inputs.json"];graph=held["original-graph.json"];selected=held["original-plan.json"]
    pair=held["Cores-pair.json"];change=configuration["changed_source"]
    C.need(pair["path"]==change["path"],"Only the exact repaired Cores path")
    before=pair["before"]["body"].encode("utf-8");after=pair["after"]["body"].encode("utf-8")
    S.same(C.pin(before),change["before"],"Whole original Cores source")
    S.same(C.pin(after),change["after"],"Whole repaired Cores source")
    C.need(len(pair["spans"])==1,"Exactly one proof-body insertion")
    span=pair["spans"][0]
    C.need(type(span["offset"]) is int and span["offset"]==911 and span["before"]==""
           and span["after"]==change["proof_insert"]=="  have _ := hn\n"
           and before[:911].endswith(span["anchor_before"].encode("utf-8"))
           and after==before[:911]+span["after"].encode("ascii")+before[911:]
           and after[:911]+after[926:]==before,"Whole Cores forward and inverse")
    expected=copy.deepcopy(old["files"])
    S.same(expected[change["path"]],{"mode":"100644","identity":change["before"]},"Exact sole source beforeimage")
    expected[change["path"]]={"mode":"100644","identity":change["after"]}
    extra=configuration["independent_source"];source_pair=held["independent-source.json"]
    module="P196.Boundaries.Seams.MovingAntiCopyTransfer"
    path="lean/P196/Boundaries/Seams/MovingAntiCopyTransfer.lean"
    registry_path="lean/registry.d/boundaries/seams/MovingAntiCopyTransfer.json"
    C.need(extra["module"]==module and extra["path"]==path and extra["registry_path"]==registry_path
           and extra["project"]=="MovingAntiCopyTransfer","Only the separately selected independent source")
    C.need(set(source_pair)=={"schema","path","original_utf8","canonical_before_utf8","canonical_utf8","hypothesis_repair"}
           and source_pair["schema"]=="p196.public-native.independent-source-pair.v2"
           and source_pair["path"]==path,"Exact finite independent source pair")
    old_source=source_pair["original_utf8"].encode("utf-8")
    canonical_before=source_pair["canonical_before_utf8"].encode("utf-8")
    new_source=source_pair["canonical_utf8"].encode("utf-8")
    S.same(C.pin(old_source),{"bytes":3561,"sha256":"8153d7ebfd83185cca21d2b0291225a0ed29eedb487bf737880e05aa6f42010c",
      "git_blob":"9b8f9ab7692bdd34deaa43b83edeb42f5a75dc1d"},"Whole frozen uncompiled original source")
    old_paper=b"research/checkpoints/moving-anti-copy-seam-transfer.md"
    new_paper=b"reports/boundaries/seams/moving-anti-copy-seam-transfer.md"
    C.need(old_source.count(old_paper)==1 and canonical_before==old_source.replace(old_paper,new_paper)
           and canonical_before.count(new_paper)==1 and canonical_before.replace(new_paper,old_paper)==old_source,
           "Only the exact prior paper-reference comment changes; complete original inverse")
    S.same(C.pin(canonical_before),{"bytes":3565,"sha256":"db573aedeeab9142e4a261b81d3a3132ce5bee690925282e6d872900aa0498b7",
      "git_blob":"e80a3caf795ac201b0ed1a144f69b763a8478770"},"Whole failed first-run canonical source")
    repair=source_pair["hypothesis_repair"]
    C.need(isinstance(repair,dict) and set(repair)=={"source_pair","previous_failed_attempt","spans"},
           "Exact selected two-hypothesis repair")
    S.same(repair["source_pair"],extra["hypothesis_repair_source"],"Whole selected repair source pair")
    S.same(repair["previous_failed_attempt"],configuration["previous_failed_attempt"],
           "Closed failed first run and zero original requests")
    exact_spans=[
      {"theorem":"saturatedInjection","before":"    (hv : q-10*ho = 8) : q = 18 := by omega",
       "after":"    (hv : q-10*ho = 8) : q = 18 := by\n  have _ := hho\n  omega"},
      {"theorem":"saturatedPredecessor","before":"    (hv : q+1-10*ho = 9) : q = 18 := by omega",
       "after":"    (hv : q+1-10*ho = 9) : q = 18 := by\n  have _ := hho\n  omega"}]
    S.same(repair["spans"],exact_spans,"Only two exact existing-hho proof references")
    patched=canonical_before
    for item in exact_spans:
        old_part=item["before"].encode("ascii");new_part=item["after"].encode("ascii")
        C.need(patched.count(old_part)==1,"Unique whole selected proof preimage")
        patched=patched.replace(old_part,new_part)
    C.need(patched==new_source and len(new_source)-len(canonical_before)==36,
           "Complete current two-proof forward correspondence")
    restored=new_source
    for item in reversed(exact_spans):
        old_part=item["before"].encode("ascii");new_part=item["after"].encode("ascii")
        C.need(restored.count(new_part)==1,"Unique whole selected proof afterimage")
        restored=restored.replace(new_part,old_part)
    C.need(restored==canonical_before,"Complete failed-canonical byte inverse")
    S.same(C.pin(new_source),extra["identity"],"Exact current independent source body")
    names=["mass","prefixBalance","fPrefix","gPrefix","complementOutputs","gSeamDefect","overlapPeriod",
           "fRightTransfer","gRightTransfer","fLeftTransfer","gLeftTransfer","gStationaryTransfer",
           "saturatedLow","saturatedInjection","saturatedPredecessor"]
    C.need(re.findall(r"^(?:def|theorem) ([A-Za-z0-9_]+)",new_source.decode("utf-8"),re.M)==names
           and new_source.startswith(b"import Std\n\n"),"One Std-only source with literal15 public declarations")
    fragment=held["independent-registry.json"]
    C.need(isinstance(fragment,dict) and set(fragment)=={"MovingAntiCopyTransfer"},"Exactly one new registry project")
    entry=fragment["MovingAntiCopyTransfer"]
    C.need(isinstance(entry,dict) and set(entry)=={"id","title","scope","roots","modules","endpoints"}
           and entry["id"]=="MovingAntiCopyTransfer" and entry["modules"]==[module]
           and entry["roots"]==[module]
           and isinstance(entry["title"],str) and entry["title"].strip()
           and isinstance(entry["scope"],str) and entry["scope"].strip()
           and entry["endpoints"]==["MovingAntiCopyTransfer."+name for name in names[1:]],
           "Complete exact new module and all14 conditional theorem endpoints")
    C.need(path not in expected and registry_path not in expected
           and module not in graph["graph"] and module not in selected["module_owners"],
           "No prior current source or owner is rewritten")
    expected[path]={"mode":"100644","identity":extra["identity"]}
    expected[registry_path]={"mode":"100644","identity":configuration["data"]["independent-registry.json"]}
    S.same(observed["files"],expected,"All8230 current inputs: exact Cores proof reference and two additions")
    C.need(len(expected)==8230 and len(observed["modules_sha256"])==7526
           and len([p for p in expected if p.startswith("lean/")])==8220,"Complete source cardinalities")
    expected_graph=copy.deepcopy(graph["graph"]);expected_graph[module]=[]
    S.same(observed["graph"],expected_graph,"Every old import edge literal; one independent Std-only module")
    expected_modules={p[5:-5].replace("/","."):r["identity"]["sha256"] for p,r in expected.items()
                      if p.startswith("lean/P196/") and p.endswith(".lean")}
    S.same(observed["modules_sha256"],dict(sorted(expected_modules.items())),"Every current module source hash")
    prior_registry=copy.deepcopy(observed["registry"])
    C.need("MovingAntiCopyTransfer" in prior_registry["projects"],"Actual parser discovers the new project")
    S.same(prior_registry["projects"].pop("MovingAntiCopyTransfer"),entry,"Exact full new registry contract")
    S.same(prior_registry,held["original-registry.json"],"Whole predecessor registry value remains literal")
    C.need(hashlib.sha256(json.dumps(prior_registry,sort_keys=True).encode()).hexdigest()==graph["registry_sha256"],
           "Remove only the one new project to recover the complete original registry value")
    expected_weights=copy.deepcopy(graph["weights"])
    name=change["path"][5:-5].replace("/",".")
    C.need(expected_weights[name]==change["before"]["bytes"],"Original repaired-module weight")
    expected_weights[name]=change["after"]["bytes"]
    expected_weights[module]=extra["identity"]["bytes"]
    S.same(observed["weights"],expected_weights,"Exact repaired weight and one new independent source weight")
    old_plan=S.plan(set(graph["graph"]),graph["graph"],graph["weights"])
    S.same(old_plan,selected,"Complete original automatic plan independently reconstructed")
    C.need(old["source"]["snapshot"]==graph["snapshot"]
           and old["source"]["source_tree_sha256"]==graph["source_tree_sha256"]
           and old["source"]["module_count"]==7525,"Exact original source and measured graph")
    S.same(C.pin(C.encoded(old["files"])),old["source"]["input_inventory"],"Whole original source-inventory bytes")
    prefix=set().union(*(set(S.part(selected,i)["targets"]) for i in PREFIX))
    C.need(len(prefix)==619 and name not in prefix and selected["module_owners"][name]==3,
           "Exactly 619 unchanged originals; repaired module remains in fresh common03")
    C.need(all(set(observed["graph"][n])<=prefix for n in prefix),"Original prefix is dependency-closed")
    for n in prefix:
        prior_path="lean/"+n.replace(".","/")+".lean"
        S.same(expected[prior_path],old["files"][prior_path],"Every reused module source remains literal")
    # Membership is explicitly frozen, not claimed to be the new automatic weighted result.
    result=copy.deepcopy(selected)
    result["parts"][3]["targets"]=sorted([module,*result["parts"][3]["targets"]])
    result["parts"][3]["topological_targets"]=[module,*result["parts"][3]["topological_targets"]]
    result["module_owners"][module]=3
    result["common_topological_order"].insert(619,module)
    result["module_count"]=7526;result["scheduled_compilation_memberships"]=7526
    result["common_modules"]=selected["common_modules"]+1
    result["largest_common_new_modules"]=max(len(r["targets"]) for r in result["parts"] if r["kind"]=="common")
    current_automatic=S.plan(set(observed["modules_sha256"]),observed["graph"],observed["weights"])
    result["status"]="SOURCE_FROZEN_MEMBERSHIP_CONTINUATION_NO_NATIVE_ACCEPTANCE"
    result["literal_four_plan"]=current_automatic["literal_four_plan"]
    result["graph_sha256"]=current_automatic["graph_sha256"]
    result["continuation"]={"schema":"p196.public-full.explicit-membership-transport.v1",
        "original_selection":C.pin(C.encoded(selected)),"original_source":old["source"],
        "current_snapshot":configuration["current"],"changed_source":change,
        "current_automatic_plan":C.pin(C.encoded(current_automatic)),
        "automatic_membership_selected":False,"original_compilation_prefix_modules":619,
        "fresh_compilation_suffix_modules":6907,"fresh_official_replays_required":7526,
        "independent_current_source":extra,"early_uncredited_check_required":True,
        "original_replay_credit":0,"Root_native_acceptance":None}
    owners={};proofs=[]
    for row in result["parts"]:
        index=row["index"];own=set(row["targets"])
        prior=set().union(*(set(result["parts"][i]["targets"]) for i in row["predecessors"])) if row["predecessors"] else set()
        C.need(not own&prior and all(set(observed["graph"][n])<=prior|own for n in own),
               "Every frozen current batch has complete earlier or local dependencies")
        if row["kind"]=="common":
            C.need(set(row["topological_targets"])==own and len(row["topological_targets"])==len(own),
                   "Exact current common topological domain")
            done=set(prior)
            for n in row["topological_targets"]:
                C.need(set(observed["graph"][n])<=done,"Current frozen topological order");done.add(n)
        for n in own:C.need(n not in owners,"One exact current compilation owner");owners[n]=index
        row["new_source_bytes"]=sum(observed["weights"][n] for n in own)
        proofs.append({"index":index,"prerequisite_modules":len(prior),"fresh_modules":len(own),
                       "closed_source_bytes":sum(observed["weights"][n] for n in prior|own),"dependency_closed":True})
    C.need(set(owners)==set(observed["modules_sha256"]) and len(owners)==7526
           and sum(len(result["parts"][i]["targets"]) for i in range(3,36))==6907,
           "Exact disjoint619 original plus6907 current fresh compilation coverage")
    S.same(owners,{**selected["module_owners"],module:3},"Every old owner literal; one exact new common03 owner")
    result["proofs"]=proofs
    return result,current_automatic,{"old_source":old["source"],"old_plan":C.pin(C.encoded(selected)),
        "current_input_inventory":C.pin(C.encoded(expected)),"reused_modules":sorted(prefix),
        "current_graph":C.pin(C.encoded(observed["graph"])),"current_weights":C.pin(C.encoded(observed["weights"])),
        "source_changes":[change],"source_additions":[{"path":path,"identity":extra["identity"]},
          {"path":registry_path,"identity":configuration["data"]["independent-registry.json"]}],
        "new_project":entry,"early_compilation_acceptance_credit":0,"official_replay_credit":0,"native_acceptance":False}

def early_selection(configuration,selection):
    module=configuration["independent_source"]["module"]
    C.need(module=="P196.Boundaries.Seams.MovingAntiCopyTransfer"
           and selection["module_count"]==7526 and selection["module_owners"][module]==3,
           "One exact independent early source; full continuation remains separately bound")
    return {"schema":"p196.public-full.closed-prefix-schedule.v1",
      "status":"UNACCEPTED_PREFLIGHT_ONLY_NO_PRODUCT_REUSE","common_batches":32,"module_count":1,
      "parts":[{"index":i,"job":S.job(i),"predecessors":S.predecessors(i),
                "targets":[module] if i==3 else []} for i in range(36)],
      "module_owners":{module:3},
      "early_precheck":{"schema":"p196.public-native.independent-source-early-selection.v1",
        "full_current_selection":C.pin(C.encoded(selection)),
        "source":configuration["independent_source"],"compiled_prefix_reuse":False,
        "continuation_compilation_credit":0,"kernel_replay_acceptance":False,"Root_native_acceptance":None}}

def fresh_name(provider,index):
    S.job(index);C.need(index>=3,"No fresh artifact relabels an original batch")
    return "p196-resumed-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]+"-%02d"%index

def bridge_name(provider):
    return "p196-prefix619-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]

def custody_name(provider):
    return "p196-prefix619-custody-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]

def current_delivery(value,selection,index,provider):
    expected={"schema","repository","head","run_id","attempt","bridge","parts"}
    C.need(isinstance(value,dict) and set(value)==expected
           and value["schema"]=="p196.public-full.continuation-delivery.v1","Exact current delivery schema")
    for key,env in (("repository","GITHUB_REPOSITORY"),("head","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),("attempt","GITHUB_RUN_ATTEMPT")):
        C.need(type(value[key]) is str and value[key]==provider[env],"Exact current delivery provider")
    required=[i for i in S.predecessors(index) if i>=3]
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
                   "Complete distinct current raw-original custody upload before prefix delivery")
            ids.add(receipt["artifact_id"])
    return value

def tree_inventory(root,caps):
    """Whole ordinary current transport; includes proof files but never exceeds product bounds."""
    root=Path(root);C.need(root.is_dir() and not root.is_symlink(),"Ordinary owned transport")
    rows={};total=0
    for path in sorted(root.rglob("*")):
        st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No transport symlinks")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"No transport special file")
        name=path.relative_to(root).as_posix()
        C.need(all(p not in ("",".","..") for p in name.split("/")),"Safe exact relative transport path")
        pin=C.file_pin(path,caps["max_file_bytes"]);total+=pin["bytes"]
        C.need(len(rows)<caps["max_files"] and total<=caps["max_total_bytes"],"Unchanged complete product transport bounds")
        rows[name]={"mode":"100644","identity":pin}
    return rows

def copy_file(source,target,expected,cap):
    source=Path(source);target=Path(target)
    C.match(source,expected,cap);target.parent.mkdir(parents=True,exist_ok=True)
    C.need(not target.exists() and not target.is_symlink(),"One exact owned transport path")
    try:os.link(source,target)
    except OSError:shutil.copyfile(source,target)
    os.chmod(target,0o644);C.match(target,expected,cap)

def restore_original(products,destination,configuration,held,runtime_key,evidence):
    """Call the literal old restore under its actual ORIGINAL identity, never a relabel."""
    return S.restore(products,destination,held["original-plan.json"],3,held["original-inputs.json"]["source"],
         runtime_key,configuration["original"]["provider"],configuration["artifact_limits"],evidence,
         old_delivery(configuration),S.module_pins(held["original-inputs.json"]["files"]))

def validate_archive_inventory(inventory,root,archive):
    C.need(isinstance(inventory,dict)
           and inventory.get("schema")=="p196.public-native.complete-original-archive-inventory.v1"
           and inventory.get("all_member_CRCs_read") is True,"Complete original archive inventory statement")
    actual=tree_inventory(root,{"max_files":100002,"max_file_bytes":2147483648,"max_total_bytes":68736253952})
    declared={};seen=set();total=0
    for row in inventory.get("members",[]):
        name=row.get("path")
        C.need(isinstance(name,str) and name and name not in seen and "\\" not in name and ":" not in name
               and not name.startswith("/") and all(p not in ("",".","..") for p in name.rstrip("/").split("/")),
               "Exact unique original member path")
        seen.add(name)
        C.need(type(row.get("crc32")) is int and 0<=row["crc32"]<=4294967295,"Exact retained member CRC")
        if row.get("directory") is True:
            C.need(name.endswith("/") and row.get("bytes")==0,"Exact empty original directory")
        else:
            C.need(row.get("directory") is False and type(row.get("compressed_bytes")) is int
                   and row["compressed_bytes"]>=0,"Exact original compressed member")
            pin=need_identity(row.get("identity"),"Complete original member identity")
            declared[name]={"mode":"100644","identity":pin};total+=pin["bytes"]
    S.same(actual,declared,"Complete decoded original member-to-byte inverse")
    C.need(type(inventory.get("expanded_bytes")) is int and inventory["expanded_bytes"]==total
           and type(inventory.get("files")) is int and inventory["files"]==len(declared),"Whole original inventory counts")
    raw=need_identity(inventory["raw_archive"],"Complete retained original container identity")
    C.need(raw["bytes"]==archive["bytes"] and raw["sha256"]==archive["sha256"],
           "Original container matches the separately selected metadata digest")
    return actual

def verify_old_proof(proof,products,configuration,held,runtime_key,transport):
    proof=Path(proof);products=Path(products)
    C.need(set(p.name for p in proof.iterdir())=={"providers","diagnostics","inventories","original-custody.json"},
           "Complete original proof layout")
    custody=B.regular_json(proof/"original-custody.json")[1]
    C.need(custody.get("schema")=="p196.public-native.original-prefix-acquisition.v1"
           and custody.get("status")=="COMPLETE_ORIGINAL_ARCHIVE_CUSTODY_NO_NATIVE_ACCEPTANCE"
           and custody.get("original_LOG_requests")==0 and custody.get("remote_ref_writes")==0
           and custody.get("native_acceptance") is False and custody.get("no_retry") is True,
           "Original raw archives retained without native or ref authority")
    archives=configuration["original"]["artifacts"];keys={str(a["id"]) for a in archives}
    C.need(set(custody["archives"])==set(custody["original_ZIP_requests"])==set(custody["signed_requests"])==keys
           and all(type(x) is int and x==1 for x in custody["original_ZIP_requests"].values())
           and all(type(x) is int and x in (0,1) for x in custody["signed_requests"].values())
           and type(custody["metadata_requests"]) is int and custody["metadata_requests"]==10,
           "Exactly six original requests, at most one signed request each, no repeat")
    provider_root=proof/"providers"
    expected={"run.json",*[j["name"]+".json" for j in configuration["original"]["jobs"]],
              *[str(a["id"])+".json" for a in archives]}
    C.need(set(p.name for p in provider_root.iterdir())==expected,"All ten complete original provider records")
    transport.run_metadata(B.regular_json(provider_root/"run.json",4194304)[1],configuration)
    for job in configuration["original"]["jobs"]:
        transport.job_metadata(B.regular_json(provider_root/(job["name"]+".json"),4194304)[1],job,configuration)
    manifests={};checks=[]
    C.need(set(p.name for p in (proof/"diagnostics").iterdir())=={"00","01","02"}
           and set(p.name for p in (proof/"inventories").iterdir())=={str(a["id"])+".json" for a in archives},
           "Exact three original diagnostics and six complete inventories")
    for archive in archives:
        transport.artifact_metadata(B.regular_json(provider_root/(str(archive["id"])+".json"),4194304)[1],archive,configuration)
        raw=need_identity(custody["archives"][str(archive["id"])],"Retained complete original raw ZIP")
        C.need(raw["bytes"]==archive["bytes"] and raw["sha256"]==archive["sha256"],
               "Every retained original raw ZIP has exact selected size and SHA")
        inventory=B.regular_json(proof/"inventories"/(str(archive["id"])+".json"))[1]
        S.same(inventory["raw_archive"],raw,"Original container custody and inventory agree")
        root=products/archive["name"] if archive["kind"]=="product" else proof/"diagnostics"/("%02d"%archive["partition"])
        validate_archive_inventory(inventory,root,archive)
    for index in PREFIX:
        artifact=next(a for a in archives if a["kind"]=="product" and a["partition"]==index)
        manifest_raw,manifest=B.regular_json(products/artifact["name"]/"manifest.json")
        C.need(manifest_raw==C.encoded(manifest),"Literal original manifest serialization")
        checks.append(transport.verify_diagnostic(proof/"diagnostics"/("%02d"%index),index,
                       configuration,held,manifest,runtime_key,manifests))
        manifests[index]=manifest
    return custody,manifests,checks

def bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,proof,old_prefix):
    return {"schema":"p196.public-full.explicit-original-prefix-bridge.v1",
      "status":"COMPLETE_VALIDATED_ORIGINAL_COMPILATION_PREFIX_ONLY",
      "configuration":C.pin(C.encoded(configuration)),"current_source":source,
      "current_selection":C.pin(C.encoded(selection)),"runtime_key":runtime_key,"provider":provider,
      "original_source":held["original-inputs.json"]["source"],
      "original_selection":C.pin(C.encoded(held["original-plan.json"])),
      "original_provider":configuration["original"]["provider"],"original_artifacts":configuration["original"]["artifacts"],
      "original_custody":C.pin(C.encoded(proof)),"source_boundary":boundary,
      "original_manifests":old_prefix["manifests"],"files":old_prefix["files"],"modules":old_prefix["modules"],
      "current_fresh_compilation_credit":0,"original_compilation_modules":619,
      "kernel_replay_acceptance":False,"inherited_replay_keys":0,"private_cache":False,
      "Root_native_acceptance":None,
      "qualification":"Original raw product ZIPs remain in the prefix job's separate custody artifact. The current bridge transports their complete decoded products, original diagnostics, native metadata, CRC inventories and exact container identities. Downstream jobs validate the decoded inverse and original restore under the original scope; they do not claim to re-read absent raw containers or inherit official replay."}

def publish_bridge(build,destination,configuration,held,source,selection,runtime_key,provider,boundary,proof_root,prefix):
    destination=Path(destination);destination.mkdir(mode=0o700,parents=False)
    products=destination/"original_products";products.mkdir()
    for index in PREFIX:
        a=next(a for a in configuration["original"]["artifacts"] if a["kind"]=="product" and a["partition"]==index)
        directory=products/a["name"];directory.mkdir();(directory/"payload").mkdir()
        original=Path(proof_root).parent/"original-manifests"/("%02d.json"%index)
        raw,manifest=B.regular_json(original)
        C.need(C.pin(raw)==prefix["manifests"][str(index)],"Original retained manifest is literal")
        copy_file(original,directory/"manifest.json",C.pin(raw),16777216)
        for name,row in manifest["files"].items():
            copy_file(Path(build)/name,directory/"payload"/name,row["identity"],configuration["artifact_limits"]["max_file_bytes"])
    proof=destination/"proof";shutil.copytree(proof_root,proof,symlinks=False)
    custody=B.regular_json(proof/"original-custody.json")[1]
    certificate=bridge_certificate(configuration,held,source,selection,runtime_key,provider,boundary,custody,prefix)
    C.atomic(destination/"manifest.json",certificate,initial=True)
    tree_inventory(destination,configuration["artifact_limits"])
    return certificate

def restore_bridge(directory,destination,configuration,held,source,selection,runtime_key,provider,boundary,evidence,transport,root_input):
    directory=Path(directory)
    C.need(set(p.name for p in directory.iterdir())=={"manifest.json","original_products","proof"},
           "Exact explicit bridge layout")
    tree_inventory(directory,configuration["artifact_limits"])
    raw,certificate=B.regular_json(directory/"manifest.json")
    C.need(raw==C.encoded(certificate),"Deterministic complete bridge manifest")
    custody,manifests,checks=verify_old_proof(directory/"proof",directory/"original_products",
                                           configuration,held,runtime_key,transport)
    S.same(custody["Root_input"],root_input,"Original acquisition binds this exact genuine Root input")
    old=restore_original(directory/"original_products",destination,configuration,held,runtime_key,evidence)
    expected=bridge_certificate(configuration,held,source,selection,runtime_key,
           {**provider,"GITHUB_JOB":"prefix"},boundary,custody,old)
    S.same(certificate,expected,"Whole current bridge and original provenance reconstructed")
    C.need(len(old["modules"])==619,"No unselected old compilation membership")
    C.atomic(Path(evidence)/"original-prefix-admission.json",
             {"certificate":C.pin(raw),"diagnostics":checks,"old_prefix":old["manifests"],
              "current_source":source,"fresh_replay_credit":0,"Root_native_acceptance":None},initial=True)
    return old,C.pin(raw)

def emit_fresh(build,destination,configuration,selection,index,source,runtime_key,provider,phase,prefix,calls,context,pins,bridge):
    result=S.emit(build,destination,selection,index,source,runtime_key,provider,phase,
                  configuration["artifact_limits"],prefix,calls,context,pins)
    destination=Path(destination)
    raw=(destination/"manifest.json").read_bytes()
    C.need(raw==C.encoded(result),"Literal fresh S.emit bytes")
    os.rename(destination/"manifest.json",destination/"current-batch.json")
    envelope={"schema":"p196.public-full.current-suffix-envelope.v1",
              "status":"COMPLETE_CURRENT_SUFFIX_COMPILATION_BATCH",
              "literal_current_batch":C.pin(raw),"original_prefix_bridge":bridge,
              "configuration":C.pin(C.encoded(configuration)),"partition":index,
              "provider":provider,"original_compilation_prefix_modules":619,
              "fresh_compiled_modules":len(S.part(selection,index)["targets"]),
              "inherited_replay_keys":0,"kernel_replay_acceptance":False,"Root_native_acceptance":None}
    C.atomic(destination/"manifest.json",envelope,initial=True)
    return envelope,result

def restore_current(products,destination,configuration,held,source,selection,index,runtime_key,provider,boundary,evidence,delivered,pins,transport,root_input):
    """Original restore is literal; only the current suffix loop has mixed-origin initial rows."""
    products=Path(products);evidence=Path(evidence)
    delivered=current_delivery(delivered,selection,index,provider)
    required=[i for i in S.predecessors(index) if i>=3]
    expected={delivered["bridge"]["artifact_name"],*[a["artifact_name"] for a in delivered["parts"]]}
    C.need(products.is_dir() and not products.is_symlink()
           and set(p.name for p in products.iterdir())==expected,"Exact current bridge and fresh artifact folders")
    original,bridge=restore_bridge(products/delivered["bridge"]["artifact_name"],destination,configuration,held,
        source,selection,runtime_key,provider,boundary,evidence,transport,root_input)
    return restore_suffix(products,destination,configuration,held,source,selection,index,runtime_key,provider,
                          evidence,delivered,pins,original,bridge)

def restore_suffix(products,destination,configuration,held,source,selection,index,runtime_key,provider,evidence,delivered,pins,original,bridge):
    """Called only after the production original bridge check; separately exercised with real files."""
    products=Path(products);evidence=Path(evidence)
    required=[i for i in S.predecessors(index) if i>=3]
    manifests={int(k):v for k,v in original["manifests"].items()};rows_by_part={}
    for i in PREFIX:
        rows_by_part[i]={n:r for n,r in original["files"].items()
                        if held["original-plan.json"]["module_owners"][P.output_module(n,set(original["modules"]))]==i}
    received=[{"origin":"original-compilation-prefix","current_artifact":delivered["bridge"],"bridge":bridge}]
    for number,artifact in zip(required,delivered["parts"]):
        row=S.part(selection,number);directory=products/artifact["artifact_name"]
        C.need(directory.is_dir() and not directory.is_symlink()
               and set(p.name for p in directory.iterdir())=={"manifest.json","current-batch.json","payload"},
               "Exact fresh envelope plus literal S.emit layout")
        _,envelope=B.regular_json(directory/"manifest.json")
        raw,value=B.regular_json(directory/"current-batch.json")
        expected_envelope={"schema":"p196.public-full.current-suffix-envelope.v1",
              "status":"COMPLETE_CURRENT_SUFFIX_COMPILATION_BATCH",
              "literal_current_batch":C.pin(raw),"original_prefix_bridge":bridge,
              "configuration":C.pin(C.encoded(configuration)),"partition":number,
              "provider":{**provider,"GITHUB_JOB":S.job(number)},"original_compilation_prefix_modules":619,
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
    return {"schema":"p196.public-full.explicit-continuation-prefix.v1","received":received,
      "manifests":{str(i):manifests[i] for i in all_indices},"files":combined,"modules":sorted(modules),
      "compilation_owners":{n:selection["module_owners"][n] for n in sorted(modules)},
      "original_prefix_bridge":bridge,"original_compilation_modules":619,
      "fresh_current_compilation_modules":len(modules)-619,"kernel_replay_acceptance":False,
      "inherited_replay_keys":0,"Root_acceptance":None,
      "inverse":"Each original or current literal producer manifest retains its actual provider/source/selection scope. Exact typed output rows reconstruct each distinct module owner; raw original archives remain separately retained."}
