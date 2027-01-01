#!/usr/bin/env python3
"""Explicit two-job public compilation reuse; never a replay ledger."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil

PINS = {"public_common.py":{"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},"public_products.py":{"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},"public_schedule.py":{"bytes":19988,"sha256":"68935d4317446116e077b6f34363079ed33e60f2ba604eb99c9377249aee48f6","git_blob":"6a19215153583de096230e270489ca82c6d2795b"}}
OLD_INPUT = {"bytes":26620,"sha256":"869e8e68f87cecc4cf8011faec3185ba6ce658024bae80b4fb69bf41f6747fa1","git_blob":"1a5fbb86859b36defbf10537174bec1f959b157e"}
REPAIRS = [{"path":"lean/P196/Nondecimal/GeneralBase/IntrinsicCarries/IntrinsicCarry.lean","module":"P196.Nondecimal.GeneralBase.IntrinsicCarries.IntrinsicCarry","before":{"bytes":5814,"sha256":"70822d294da24b5d99883c4568aa52be2c4964b5b715610f9c551e569a03d0ca","git_blob":"78864c0a74b3696d0af9e2db6e0362e0de458c3c"},"after":{"bytes":5827,"sha256":"917afec9aebc765b8eaee3c517e9dab248ed8caa4b87c630aeea4e842190d517","git_blob":"0ff632ea6c994232e65d36ddd276e4fef13f599b"}},{"path":"lean/P196/DigitCarry/FiniteProducts/MarkerCounts/NumericMarkerCount.lean","module":"P196.DigitCarry.FiniteProducts.MarkerCounts.NumericMarkerCount","before":{"bytes":8857,"sha256":"67dddcf7872d4a818e57144965ab813570d9ef2c7d78545bb1977370dc352769","git_blob":"6ac0dce1e511b52e79b7551ff1f14af156ccf9b0"},"after":{"bytes":8872,"sha256":"f22510eb380fa0402c5d0db363821d985ef4c6a9fdb724ef8c9522b56dd87bd8","git_blob":"ebfc9b437cb7b62f0edaf5f127d36be1f28d071b"}},{"path":"lean/P196/Periodic/Bulk/BulkArithmetic/Scalar.lean","module":"P196.Periodic.Bulk.BulkArithmetic.Scalar","before":{"bytes":3773,"sha256":"789ee1578225de34ce8f34f9d4da80c4b41f1897f0eb53ce48ca6444e8b10f37","git_blob":"44deb90fdb78296a3589dc58ebbaffb89f37b2ab"},"after":{"bytes":3803,"sha256":"55cd22e54c5e61678143f9bb847edb656692243de6b341b8ab9e0f91ac40cbf2","git_blob":"3892a4e26cc7a32dec0227e33cd1a79fcff4fa5f"}}]
OLD_RUN = "53044941937"
OLD_HEAD = "3d255f82955180326c7e841e6c73c15055c1440b"
OLD_WORKFLOW = "Public same-candidate shared P196 full verification"
REPAIR_SOURCE = {"bytes":643198,"sha256":"f5cc2e3408d84de6b9a684cc7e488b57f82ec76eaf85c3190d592df42b51e2f7","git_blob":"255cd5a9a7416f326af4e972573626d53e4c3468"}
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "refs/heads/organization/synthetic-migration-fixtures-01"
PREFIX_MODULES = 417
FIRST_FRESH = 2
CAPS = {"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736}

def load(name):
    path=Path(__file__).with_name(name); raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=PINS[name]: raise ValueError("Literal resume dependency: "+name)
    spec=importlib.util.spec_from_file_location(name[:-3],path); value=importlib.util.module_from_spec(spec); spec.loader.exec_module(value); return value
C=load("public_common.py"); P=load("public_products.py"); S=load("public_schedule.py")

def exact(a,b,label):
    C.need(C.encoded(a)==C.encoded(b),label)

def pin_shape(value):
    C.need(isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
           and type(value["bytes"]) is int and 0<=value["bytes"]<=CAPS["max_total_bytes"]
           and type(value["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",value["sha256"])
           and type(value["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",value["git_blob"]),
           "Exact typed whole-file identity")
    return value

def source_key(files,registry,snapshot):
    modules={name[5:-5].replace("/","."):row["identity"]["sha256"] for name,row in files.items()
             if name.startswith("lean/P196/") and name.endswith(".lean")}
    registry_sha=hashlib.sha256(json.dumps(registry,sort_keys=True).encode()).hexdigest()
    tree_sha=hashlib.sha256(json.dumps({"modules":dict(sorted(modules.items())),"registry":registry_sha,
                   "toolchain":"leanprover/lean4:v4.19.0"},sort_keys=True).encode()).hexdigest()
    return {"snapshot":snapshot,"input_inventory":C.pin(C.encoded(files)),
            "source_tree_sha256":tree_sha,"module_count":len(modules)}

def prepare_boundary(source,config):
    """Reverse exactly the approved three bodies before reconstructing the old plan."""
    path=Path(__file__).with_name("old_public_input.json")
    C.match(path,OLD_INPUT,1048576); old=C.strict(path.read_bytes())
    for key in ("repository","toolchain","lean_commit","lean_native_sha256","checker","installer",
                "expected_modules","expected_registry_fragments","expected_lean_files","expected_input_files",
                "partitions","native_files","audits","resource_policy","private_restore",
                "production_ledger_composition","Serotine_ownership_granted","remote_ref_writes"):
        exact(config[key],old[key],"Literal native policy: "+key)
    for key,value in CAPS.items():
        C.need(type(config["public_handoff"][key]) is int and config["public_handoff"][key]==value,
               "Literal product resource bound")
    C.need(len(source["files"])==8192 and len(source["modules_sha256"])==7492,
           "Exact unchanged full native input and module domain")
    before=copy.deepcopy(source["files"])
    for row in REPAIRS:
        exact(before[row["path"]],{"mode":"100644","identity":row["after"]},"Exact current repaired source")
        before[row["path"]]={"mode":"100644","identity":row["before"]}
    old_pins=S.module_pins(before); current_pins=S.module_pins(source["files"])
    C.need(set(old_pins)==set(current_pins)==set(source["graph"])==set(source["weights"]),
           "No added or omitted module in resumed old7492 lane")
    previous=S.plan(set(old_pins),source["graph"],{name:value["bytes"] for name,value in old_pins.items()})
    exact(C.pin(C.encoded(previous)),old["closed_prefix_schedule"]["literal_shared_plan"],
          "Whole original recomputed graph, source weights and schedule")
    exact(previous["literal_four_plan"],old["closed_prefix_schedule"]["literal_four_plan"],
          "Whole original four-way dependency closure")
    current=S.plan(set(current_pins),source["graph"],source["weights"])
    selected=config["closed_prefix_schedule"]
    exact(C.pin(C.encoded(current)),selected["literal_shared_plan"],"Selected complete current schedule")
    exact(current["literal_four_plan"],selected["literal_four_plan"],"Selected complete current four-plan")
    C.need(previous["graph_sha256"]==current["graph_sha256"]==selected["measured_graph_sha256"],
           "Complete import graph unchanged, no source-hash-only dependency inference")
    prefix=[]
    for index in (0,1):
        exact(S.part(current,index)["targets"],S.part(previous,index)["targets"],
              "Current first-two batch membership must equal the original prefix")
        prefix.extend(S.part(previous,index)["targets"])
    C.need(len(prefix)==len(set(prefix))==PREFIX_MODULES
           and all(set(source["graph"][name])<=set(prefix) for name in prefix),
           "Exact 417-module dependency-closed compilation prefix")
    C.need(not ({row["module"] for row in REPAIRS}&set(prefix)),"No repaired module may inherit compilation")
    for name in prefix:exact(current_pins[name],old_pins[name],"Whole unchanged prefix source")
    for row in REPAIRS:
        C.need(current["module_owners"][row["module"]]>=FIRST_FRESH,"Every repaired module compiles afresh")
    return {"schema":"p196.public-resume.source-boundary.v1","old_selection":previous,
            "current_selection":current,"old_source":source_key(before,source["registry"],old["snapshot"]),
            "current_source":source_key(source["files"],source["registry"],config["snapshot"]),
            "old_pins":old_pins,"current_pins":current_pins,"modules":sorted(prefix),
            "original_input":OLD_INPUT,"repaired_sources":REPAIRS,
            "current_native_acceptance":False,"inherited_replay_keys":0}

def original_provider(index):
    C.need(type(index) is int and index in (0,1),"Only two completed original owners")
    return {"GITHUB_REPOSITORY":REPOSITORY,"GITHUB_SHA":OLD_HEAD,"GITHUB_REF":BRANCH,
            "GITHUB_RUN_ID":OLD_RUN,"GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":OLD_WORKFLOW,
            "GITHUB_JOB":S.job(index),"GITHUB_EVENT_NAME":"push"}

def current_provider(provider):
    C.need(provider.get("GITHUB_REPOSITORY")==REPOSITORY and provider.get("GITHUB_REF")==BRANCH
           and provider.get("GITHUB_EVENT_NAME")=="push"
           and type(provider.get("GITHUB_SHA")) is str and re.fullmatch("[0-9a-f]{40}",provider["GITHUB_SHA"])
           and all(type(provider.get(k)) is str and re.fullmatch("[1-9][0-9]*",provider[k])
                   for k in ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT"))
           and provider["GITHUB_RUN_ID"]!=OLD_RUN
           and type(provider.get("GITHUB_WORKFLOW")) is str and bool(provider["GITHUB_WORKFLOW"]),
           "Distinct current public run with exact branch and provider")
    return {k:v for k,v in provider.items() if k!="GITHUB_JOB"}

def binding(raw,expected,boundary,provider):
    C.need(type(raw) is bytes and len(raw)<=1048576,"Bounded complete resume binding")
    pin_shape(expected);exact(C.pin(raw),expected,"Whole Root-selected resume binding")
    value=C.strict(raw)
    C.need(raw==C.encoded(value),"Canonical whole binding bytes")
    exact(value.get("repair_SOURCE"),REPAIR_SOURCE,"Exact sealed three-source compatibility proof")
    C.need(set(value)=={"schema","status","repair_SOURCE","mechanism_SOURCE","Root_source","Root_input",
                       "original_custody","current_source","current_selection","original_source","original_selection",
                       "parts","replay_acceptance","private_restore","production_authority"}
           and value["schema"]=="p196.public-resume.fixed-prefix-binding.v1"
           and value["status"]=="ROOT_SELECTED_PUBLIC_COMPILATION_PREFIX_ONLY",
           "Explicit separately selected compilation-only interface")
    for key in ("repair_SOURCE","mechanism_SOURCE","Root_source","Root_input","original_custody"):pin_shape(value[key])
    exact(value["current_source"],boundary["current_source"],"Current complete native source key")
    exact(value["original_source"],boundary["old_source"],"Original complete native source key")
    exact(value["current_selection"],C.pin(C.encoded(boundary["current_selection"])),"Current schedule binding")
    exact(value["original_selection"],C.pin(C.encoded(boundary["old_selection"])),"Original schedule binding")
    C.need(value["replay_acceptance"] is False and value["private_restore"] is False
           and value["production_authority"] is None,"No compilation-to-replay or private authority")
    C.need(isinstance(value["parts"],list) and len(value["parts"])==2,"Exactly two completed original artifacts")
    ids=set();jobs=set()
    for index,row in enumerate(value["parts"]):
        C.need(isinstance(row,dict) and set(row)=={"partition","manifest","artifact","artifact_provider","job_provider","job_id"}
               and type(row["partition"]) is int and row["partition"]==index,
               "Explicit complete original part domain")
        for key in ("manifest","artifact_provider","job_provider"):pin_shape(row[key])
        art=row["artifact"]
        C.need(isinstance(art,dict) and set(art)=={"id","name","digest","bytes"}
               and type(art["id"]) is int and art["id"]>0 and art["id"] not in ids
               and type(art["bytes"]) is int and 0<art["bytes"]<=CAPS["max_total_bytes"]
               and type(art["digest"]) is str and re.fullmatch("[0-9a-f]{64}",art["digest"])
               and art["name"]==S.artifact_name(original_provider(index),index),
               "Unique exact original complete product artifact")
        C.need(type(row["job_id"]) is int and row["job_id"]>0 and row["job_id"] not in jobs,
               "Unique original producer numeric job")
        ids.add(art["id"]);jobs.add(row["job_id"])
    current_provider(provider)
    return value

def read_json(path,expected,cap=16777216):
    pin_shape(expected);C.match(path,expected,cap);raw=Path(path).read_bytes()
    exact(C.pin(raw),expected,"Whole retained input bytes")
    return C.strict(raw),raw

def inspect_original(directory,expected,boundary,runtime_key,prior_manifests,prior_files,caps):
    """Read a separately attested original product; never relabel it as current."""
    directory=Path(directory);index=expected["partition"];old_provider=original_provider(index)
    C.need(directory.is_dir() and not directory.is_symlink()
           and set(p.name for p in directory.iterdir())=={"manifest.json","payload","artifact-provider.json","job-provider.json"},
           "Exact retained original-part directory")
    artifact,_=read_json(directory/"artifact-provider.json",expected["artifact_provider"],1048576)
    job,_=read_json(directory/"job-provider.json",expected["job_provider"],1048576)
    a=expected["artifact"]
    C.need(type(artifact.get("id")) is int and artifact["id"]==a["id"]
           and artifact.get("name")==a["name"] and type(artifact.get("size_in_bytes")) is int
           and artifact["size_in_bytes"]==a["bytes"] and artifact.get("digest")=="sha256:"+a["digest"]
           and artifact.get("expired") is False
           and type(artifact.get("workflow_run",{}).get("id")) is int
           and artifact["workflow_run"]["id"]==int(OLD_RUN)
           and artifact["workflow_run"].get("head_sha")==OLD_HEAD,
           "Exact original artifact metadata, archive digest and run")
    C.need(type(job.get("id")) is int and job["id"]==expected["job_id"]
           and type(job.get("run_id")) is int and job["run_id"]==int(OLD_RUN)
           and type(job.get("run_attempt")) is int and job["run_attempt"]==1
           and job.get("head_sha")==OLD_HEAD and job.get("name")==S.job(index)
           and job.get("status")=="completed" and job.get("conclusion")=="success",
           "Original producer job completed successfully")
    value,raw=read_json(directory/"manifest.json",expected["manifest"],S.MANIFEST_CAP)
    C.need(value.get("schema")=="p196.public-full.same-run-shared-products.v1"
           and value.get("status")=="COMPLETE_CURRENT_SHARED_COMPILATION_BATCH"
           and type(value.get("partition")) is int and value["partition"]==index,
           "Original whole product is a completed batch, never partial data")
    old=boundary["old_selection"];own=S.part(old,index)["targets"]
    for key,want in (("selection",C.pin(C.encoded(old))),("source",boundary["old_source"]),
                     ("runtime_key",runtime_key),("provider",old_provider),("targets",own),
                     ("predecessor_manifests",{str(i):prior_manifests[i] for i in range(index)}),
                     ("prerequisite_inventory",C.pin(C.encoded(prior_files)))):
        exact(value.get(key),want,"Original product "+key)
    C.need(value.get("kernel_replay_acceptance") is False and value.get("private_cache") is False
           and type(value.get("inherited_replay_keys")) is int and value["inherited_replay_keys"]==0,
           "Original compilation never supplies replay credit")
    C.successful(value["compile_command"]);exact(value["compile_command"]["argv"],S.command(old,index),"Original exact compiler command")
    context=value["native_context"]
    C.need(context.get("native_call_source")=={"bytes":8752,"sha256":"1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579","git_blob":"c76f7d9f8a2179b2f32b7c829447b1892487c65a"}
           and context.get("toolchain")=="leanprover/lean4:v4.19.0"
           and context.get("checker") is None,"Literal original native wrapper and compilation-only context")
    S.validate_calls(value["compiled_calls"],context,old,index,boundary["old_source"],runtime_key,boundary["old_pins"])
    observed=P.census(directory/"payload",set(own),caps)
    exact(observed,value["files"],"Every original product mode, length and digest")
    C.need(type(value.get("file_count")) is int and value["file_count"]==len(observed)
           and type(value.get("total_bytes")) is int and value["total_bytes"]==sum(r["identity"]["bytes"] for r in observed.values()),
           "Exact original product census")
    return {"partition":index,"manifest":C.pin(raw),"artifact":a,"job_id":expected["job_id"],
            "artifact_provider":expected["artifact_provider"],"job_provider":expected["job_provider"],
            "files":observed,"modules":own,"original_provider":old_provider,
            "original_call_streams_rehashed":False,"current_compilation_claim":False,
            "kernel_replay_acceptance":False,"inherited_replay_keys":0}

def admit_originals(products,boundary,runtime_key,selected,provider,caps):
    exact(caps,{**caps,**CAPS},"No wider public product caps")
    products=Path(products)
    C.need(products.is_dir() and not products.is_symlink()
           and set(p.name for p in products.iterdir())=={"common00","common01"},
           "Only completed00 and01 inputs; common02 and every partial product are excluded")
    receipts=[];files={};owners={};manifests={}
    for index in (0,1):
        result=inspect_original(products/S.job(index),selected["parts"][index],boundary,runtime_key,manifests,files,caps)
        for name,row in result["files"].items():
            C.need(name not in files,"Unique original product owner");files[name]=row;owners[name]=index
        manifests[index]=result["manifest"];receipts.append({k:v for k,v in result.items() if k not in ("files","modules")})
    exact(sorted({name for r in (S.part(boundary["old_selection"],i) for i in (0,1)) for name in r["targets"]}),
          boundary["modules"],"Complete selected original module union")
    return {"schema":"p196.public-resume.admitted-compilation-prefix.v1",
            "status":"COMPILATION_BYTES_ONLY_REQUIRES_FRESH_CURRENT_REPLAY",
            "binding":C.pin(C.encoded(selected)),"current_provider":current_provider(provider),
            "source":boundary["current_source"],"selection":C.pin(C.encoded(boundary["current_selection"])),
            "runtime_key":runtime_key,"original_source":boundary["old_source"],
            "original_selection":C.pin(C.encoded(boundary["old_selection"])),
            "received":receipts,"files":dict(sorted(files.items())),"file_owners":owners,
            "modules":boundary["modules"],"manifests":{str(i):manifests[i] for i in (0,1)},
            "original_custody":selected["original_custody"],"Root_selection":selected["Root_input"],
            "archive_bytes_rehashed_in_this_stage":False,
            "source_of_archive_digest":"Exact Root-selected original artifact metadata and custody; every delivered product is rehashed here.",
            "fresh_official_replays_required":7492,"kernel_replay_acceptance":False,
            "inherited_replay_keys":0,"Root_native_acceptance":None}

def required(index):
    C.need(type(index) is int and FIRST_FRESH<=index<=S.BATCHES,"Only remaining compile batches or final verifier")
    return [i for i in S.predecessors(index) if i>=FIRST_FRESH]

def artifact_name(provider,index):
    required(index);C.need(index<S.BATCHES,"No compilation product for final replay")
    return "p196-public-resumed-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]+"-%02d"%index

def delivery(raw,index,provider):
    C.need(type(raw) is bytes and len(raw)<=65536,"Bounded current resumed delivery")
    value=C.strict(raw);indices=required(index);current_provider(provider)
    C.need(set(value)=={"schema","repository","head","run_id","attempt","parts"}
           and value["schema"]=="p196.public-resume.same-run-delivery.v1","Distinct resumed delivery schema")
    for key,env in (("repository","GITHUB_REPOSITORY"),("head","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),("attempt","GITHUB_RUN_ATTEMPT")):
        C.need(type(value[key]) is str and value[key]==provider[env],"Exact resumed current provider")
    C.need(isinstance(value["parts"],list) and len(value["parts"])==len(indices),"Complete resumed prerequisite artifact domain")
    ids=set()
    for index,row in zip(indices,value["parts"]):
        C.need(isinstance(row,dict) and set(row)=={"partition","producer_job","artifact_id","artifact_digest","artifact_name"}
               and type(row["partition"]) is int and row["partition"]==index and row["producer_job"]==S.job(index)
               and type(row["artifact_id"]) is str and re.fullmatch("[1-9][0-9]*",row["artifact_id"])
               and type(row["artifact_digest"]) is str and re.fullmatch("[0-9a-f]{64}",row["artifact_digest"])
               and row["artifact_name"]==artifact_name(provider,index) and row["artifact_id"] not in ids,
               "Unique exact current resumed artifact")
        ids.add(row["artifact_id"])
    return value

def copy_rows(source,destination,rows,caps):
    for name,row in rows.items():
        target=Path(destination)/name
        target.parent.mkdir(parents=True,exist_ok=True)
        C.need(not target.exists() and not target.is_symlink(),"One exact owned product destination")
        C.match(Path(source)/name,row["identity"],caps["max_file_bytes"])
        with (Path(source)/name).open("rb") as reader,target.open("xb") as writer:
            shutil.copyfileobj(reader,writer,1048576);writer.flush();os.fsync(writer.fileno())
        os.chmod(target,0o644);C.match(target,row["identity"],caps["max_file_bytes"])

def restore(products,originals,destination,boundary,index,runtime_key,provider,caps,evidence,delivered,selected):
    """New schema only; the old same-run restore function remains untouched."""
    indices=required(index);delivered=delivery(C.encoded(delivered),index,provider)
    admission=admit_originals(originals,boundary,runtime_key,selected,provider,caps)
    destination=Path(destination);products=Path(products);evidence=Path(evidence)
    C.need(not destination.exists() and not destination.is_symlink(),"Fresh owned resumed build")
    C.need(products.is_dir() and not products.is_symlink()
           and set(p.name for p in products.iterdir())=={r["artifact_name"] for r in delivered["parts"]},
           "Exact current resumed artifacts with no extra folder")
    destination.mkdir(mode=0o700,parents=True)
    for index0 in (0,1):
        rows={name:row for name,row in admission["files"].items() if admission["file_owners"][name]==index0}
        copy_rows(Path(originals)/S.job(index0)/"payload",destination,rows,caps)
    manifests=dict(admission["manifests"]);all_files=dict(admission["files"]);modules=set(admission["modules"])
    rows_by_part={i:{name:row for name,row in admission["files"].items() if admission["file_owners"][name]==i} for i in (0,1)}
    admission_pin=C.pin(C.encoded(admission));received=[]
    C.atomic(evidence/"prior-compilation-admission.json",admission,initial=True)
    selection=boundary["current_selection"];source=boundary["current_source"]
    for number,artifact in zip(indices,delivered["parts"]):
        directory=products/artifact["artifact_name"]
        C.need(directory.is_dir() and not directory.is_symlink()
               and set(p.name for p in directory.iterdir())=={"manifest.json","payload"},"Exact new resumed product layout")
        C.regular(directory/"manifest.json");raw=(directory/"manifest.json").read_bytes()
        C.need(len(raw)<=S.MANIFEST_CAP,"Bounded complete resumed manifest");value=C.strict(raw)
        row=S.part(selection,number)
        required_files=S.prefix_rows(rows_by_part,row["predecessors"])
        C.need(value.get("schema")=="p196.public-resume.current-products.v1"
               and value.get("status")=="COMPLETE_CURRENT_RESUMED_COMPILATION_BATCH"
               and type(value.get("partition")) is int and value["partition"]==number,"Completed resumed owner")
        for key,want in (("source",source),("selection",C.pin(C.encoded(selection))),("runtime_key",runtime_key),
                         ("prior_compilation_admission",admission_pin),("targets",row["targets"]),
                         ("predecessor_manifests",{str(i):manifests[str(i)] for i in row["predecessors"]}),
                         ("prerequisite_inventory",C.pin(C.encoded(required_files)))):
            exact(value.get(key),want,"Exact resumed product "+key)
        exact(value.get("provider"),{**provider,"GITHUB_JOB":S.job(number)},"Same current resumed producer")
        C.need(value.get("kernel_replay_acceptance") is False and value.get("private_cache") is False
               and type(value.get("inherited_replay_keys")) is int and value["inherited_replay_keys"]==0,
               "No imported or generated replay acceptance")
        C.successful(value["compile_command"]);exact(value["compile_command"]["argv"],S.command(selection,number),"Current compiler command")
        S.validate_calls(value["compiled_calls"],value["native_context"],selection,number,source,runtime_key,boundary["current_pins"])
        observed=P.census(directory/"payload",set(row["targets"]),caps)
        exact(observed,value["files"],"Whole current resumed payload")
        C.need(type(value.get("file_count")) is int and value["file_count"]==len(observed)
               and type(value.get("total_bytes")) is int and value["total_bytes"]==sum(r["identity"]["bytes"] for r in observed.values()),
               "Complete current resumed count and bytes")
        C.need(not (set(observed)&set(all_files)) and not (set(row["targets"])&modules),"Disjoint original and fresh ownership")
        copy_rows(directory/"payload",destination,observed,caps)
        all_files.update(observed);rows_by_part[number]=observed;modules.update(row["targets"]);manifests[str(number)]=C.pin(raw)
        C.atomic(evidence/("resumed-batch-%02d-manifest.json"%number),value,initial=True)
        received.append({"partition":number,"artifact":artifact,"manifest":C.pin(raw)})
    exact(P.census(destination,modules,caps),dict(sorted(all_files.items())),"Exact complete resumed dependency union")
    return {"schema":"p196.public-resume.complete-prefix.v1","prior_compilation_admission":admission_pin,
            "original_modules":admission["modules"],"modules":sorted(modules),"files":dict(sorted(all_files.items())),
            "manifests":manifests,"received_current":received,"received_original":admission["received"],
            "kernel_replay_acceptance":False,"inherited_replay_keys":0,"Root_native_acceptance":None}

def emit(build,destination,boundary,index,runtime_key,provider,phase,caps,prefix,calls,context):
    required(index);C.need(index<S.BATCHES,"Fresh compiler owner only")
    selection=boundary["current_selection"];source=boundary["current_source"];own=S.part(selection,index)["targets"]
    C.successful(phase);exact(phase["argv"],S.command(selection,index),"Exact fresh owned command")
    S.validate_calls(calls,context,selection,index,source,runtime_key,boundary["current_pins"])
    prior=set(prefix["modules"]);C.need(not (prior&set(own)),"No original or earlier module recompiled")
    rows=P.census(build,prior|set(own),caps)
    exact({n:r for n,r in rows.items() if P.output_module(n,prior|set(own)) in prior},prefix["files"],
          "Every imported prerequisite remains byte-identical after fresh compilation")
    own_rows={n:r for n,r in rows.items() if P.output_module(n,prior|set(own)) in set(own)}
    destination=Path(destination);destination.mkdir(mode=0o700,parents=False,exist_ok=False)
    payload=destination/"payload";payload.mkdir(mode=0o700)
    copy_rows(build,payload,own_rows,caps);exact(P.census(payload,set(own),caps),own_rows,"Exact owned payload readback")
    value={"schema":"p196.public-resume.current-products.v1","status":"COMPLETE_CURRENT_RESUMED_COMPILATION_BATCH",
           "partition":index,"selection":C.pin(C.encoded(selection)),"source":source,"runtime_key":runtime_key,
           "provider":provider,"targets":own,"prior_compilation_admission":prefix["prior_compilation_admission"],
           "predecessor_manifests":prefix["manifests"],"prerequisite_inventory":C.pin(C.encoded(prefix["files"])),
           "files":own_rows,"file_count":len(own_rows),"total_bytes":sum(r["identity"]["bytes"] for r in own_rows.values()),
           "compile_command":phase,"compiled_calls":calls,"native_context":context,
           "kernel_replay_acceptance":False,"private_cache":False,"inherited_replay_keys":0}
    C.need(len(C.encoded(value))<=S.MANIFEST_CAP,"Complete bounded resumed product manifest")
    C.atomic(destination/"manifest.json",value,initial=True)
    return value

def object_replay_links(union,replays):
    """Exact object checks; the public caller separately requires the full7492 domain."""
    modules=set(union["modules"])
    C.need(set(replays)==modules,"Complete selected replay-call domain")
    for module,rows in replays.items():
        C.need(isinstance(rows,list) and len(rows)==1,"One fresh replay per current compiled object")
        row=rows[0];C.successful(row);metadata=row["metadata"]
        C.need(metadata.get("kind")=="checker" and metadata.get("original_arguments")==[module]
               and metadata.get("effective_arguments")==[module],"Exact fresh checker module")
        stem="lib/lean/"+module.replace(".","/")
        expected={"module":module,"olean":union["files"][stem+".olean"]["identity"],
                  "trace":union["files"][stem+".trace"]["identity"]}
        for key,value in expected.items():
            exact(metadata.get("object_before",{}).get(key),value,"Replay uses the admitted original or fresh object: "+key)
            exact(metadata.get("object_after",{}).get(key),value,"Replay retains the identical compiled object: "+key)

def replay_union(union,replays,build,caps):
    """Join every delivered object to its fresh actual official replay, not its source alone."""
    modules=set(union["modules"])
    C.need(len(modules)==7492,"All7492 fresh replay calls are required")
    object_replay_links(union,replays)
    exact(P.census(build,modules,caps),union["files"],"Complete compiled union unchanged after all current replay and audits")
    return {"schema":"p196.public-resume.current-object-replay-join.v1","modules":len(modules),
            "fresh_replay_calls":len(replays),"old_compilation_modules":len(union["original_modules"]),
            "inherited_replay_keys":0,"Root_native_acceptance":None}
