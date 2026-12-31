#!/usr/bin/env python3
"""Strict full-verifier evidence validation; no inherited native credit."""
from pathlib import Path
import hashlib
import importlib.util
import json
COMMON_PIN={"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}
def utilities():
    path=Path(__file__).with_name("public_common.py");raw=path.read_bytes()
    got={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if got!=COMMON_PIN: raise ValueError("Exact public utilities required")
    spec=importlib.util.spec_from_file_location("public_common",path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
C=utilities()
def count(value, expected, label):
    C.need(type(value) is int and value==expected,label)
def accept(report, source, config, replays, runtime):
    C.need(report.get("status")=="passed" and report.get("mode")=="full" and report.get("base") is None,"Successful full verifier")
    C.need(report.get("source_commit")==config["snapshot"]["commit"] and report.get("toolchain")==config["toolchain"]
           and report.get("compiler_version")==runtime["compiler_version"],"Exact public source/compiler")
    modules=source["modules_sha256"];projects=source["registry"]["projects"]
    count(len(modules),config["expected_modules"],"All selected modules")
    for key in ("registry_sha256","source_tree_sha256"):
        C.need(report.get(key)==source[key],"Exact original source fingerprint")
    C.need(report.get("source_modules_sha256")==modules,"Complete source module hashes")
    C.need(report.get("verification_script_sha256")==config["native_files"]["tools/verify.py"]["sha256"]
           and report.get("verification_support_sha256")=={n:config["native_files"]["tools/"+n]["sha256"] for n in ("lean_source.py","registry_fragments.py")},"Literal verifier and helpers")
    C.need(report.get("allowed_axioms")==sorted(C.ALLOWED_AXIOMS) and set(source["registry"]["allowed_axioms"])==C.ALLOWED_AXIOMS,"Unchanged axioms")
    endpoints=sum(len(p["endpoints"]) for p in projects.values())
    count(report.get("registered_projects"),len(projects),"All projects")
    count(report.get("registered_endpoint_entries"),endpoints,"All endpoints")
    count(report.get("kernel_replay_batch_size"),1,"One official checker target")
    C.need(report.get("requested_build_modules")==sorted(modules) and report.get("requested_audit_projects")==sorted(projects),"Complete build/audit domain")
    C.need(report.get("errors")==[],"No verifier errors")
    phases=report.get("phases",{})
    C.need(set(phases)=={"rules","build","kernel_replay","axioms"} and all(p.get("status")=="passed" for p in phases.values()),"All native phases passed")
    C.need(phases["rules"].get("errors")==[] and phases["axioms"].get("errors")==[],"No source or axiom error")
    b=phases["build"];k=phases["kernel_replay"];a=phases["axioms"]
    count(b.get("returncode"),0,"Lake build zero")
    count(b.get("selected_module_count"),len(modules),"All build modules")
    capture=b.get("complete_streams",{})
    C.need(capture.get("schema")=="p196.native-build.complete-streams.v1" and capture.get("complete") is True
           and capture.get("overflow") is False and capture.get("errors")==[] and capture.get("argv")==["lake","build"]
           and capture.get("process_started") is True,"Complete literal Lake streams")
    count(capture.get("returncode"),0,"Actual Lake zero")
    for name,value in (("module_count",len(modules)),("requested_replay_count",len(modules)),("accepted_unchanged_count",0),("incomplete_count",0),("batch_size",1)):
        count(k.get(name),value,"Fresh official replay "+name)
    C.need(k.get("errors")==[] and set(k.get("accepted_module_keys",{}))==set(modules) and set(replays)==set(modules),"All current same-object replays")
    keys={}
    for module,rows in replays.items():
        C.need(len(rows)==1,"Exactly one requested replay per current module")
        row=rows[0];C.successful(row);m=row["metadata"]
        C.need(m.get("kind")=="checker" and m.get("original_arguments")==[module] and m.get("effective_arguments")==[module]
               and m.get("context")==runtime["context"] and m.get("native")==runtime["checker_native"],"Current official checker body/context")
        before=m.get("object_before")
        C.need(isinstance(before,dict) and before==m.get("object_after") and before.get("module")==module
               and isinstance(before.get("replay_key"),str) and len(before["replay_key"])==64,"Same object and trace")
        count(m.get("per_module_wall_seconds"),1200,"Per-module wall")
        count(m.get("per_module_address_space"),8589934592,"Per-module address space")
        keys[module]=before["replay_key"]
    C.need(keys==k["accepted_module_keys"],"Official accepted keys equal actual replay objects")
    count(a.get("endpoint_entries_checked"),endpoints,"All endpoint entries")
    observed=report.get("endpoint_audits")
    audited={name:project for name,project in projects.items() if project["endpoints"]}
    C.need(isinstance(observed,dict) and set(observed)==set(audited),"All nonempty registered axiom reports")
    for name,project in audited.items():
        row=observed[name]
        C.need(row.get("requested")==project["endpoints"] and set(row.get("observed_axioms",{}))==set(project["endpoints"]),"Exact endpoint domain")
        for value in row["observed_axioms"].values():
            C.need(isinstance(value,list) and all(isinstance(x,str) for x in value) and set(value)<=C.ALLOWED_AXIOMS,"Only permitted axioms")
    return {"modules":len(modules),"fresh_same_object_replays":len(keys),"accepted_unchanged_replays":0,
            "projects":len(projects),"endpoint_entries":endpoints,"five_literal_audits_still_required":True,
            "final_repository_acceptance":False,"Root_acceptance":None}
def literals(results,audits):
    C.need(len(results)==len(audits)==5,"Five literal audits")
    for result,audit in zip(results,audits):
        C.need(result["name"]==audit["name"] and result["source"]==audit["identity"],"Exact literal order/source")
        C.successful(result["command"])
        C.need(set(result["observed_axioms"])==set(audit["endpoints"]) and all(set(v)<=C.ALLOWED_AXIOMS for v in result["observed_axioms"].values()),"All literal endpoints and axioms")
    C.need(results[4]["finished_monotonic"]-results[3]["started_monotonic"]<=300,"Original shared five-minute OneLow/Full22 bound")
    return {"literal_audits":5,"endpoint_entries":sum(len(x["endpoints"]) for x in audits),"historical_native_credit":0}
