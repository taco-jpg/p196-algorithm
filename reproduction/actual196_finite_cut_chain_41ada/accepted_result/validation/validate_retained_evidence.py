#!/usr/bin/env python3
"""Metadata-only validation of already retained original files."""
from pathlib import Path
import hashlib,json,re
R=Path("/tmp/p196_fixed_cut_chain_original_custody_51819971414")
ROOT="/workspace/scratch/41adaf5a294f"
D=ROOT+"/profile_cut_chain/fixed_batch"
REPO="/home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_finite_cut_chain_41ada/hosted_fixed_batch"
PREP=D+"/prepared_source"
BASE=ROOT+"/anchored_successor_normalization/native/lean"
counts={}
def check(ok,label):
    counts[label]=counts.get(label,0)+1
    if not ok: raise AssertionError(label)
def sha(b): return hashlib.sha256(b).hexdigest()
def dump(p,v):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("x") as f:json.dump(v,f,indent=2,sort_keys=True);f.write("\n")
inventory=json.loads((R/"original_member_inventory.json").read_text())["members"]
members={x["canonical_path"]:x for x in inventory if not x["directory"]}
role_rows=json.loads((R/"original_role_inventory.json").read_text())["roles"]
roles={x["role"]:x for x in role_rows if x["status"]=="EXACT_ORIGINAL_MEMBER"}
def raw(p):
    check(p.lstrip("/") in members,"retained original path")
    r=members[p.lstrip("/")];b=Path(r["local_path"]).read_bytes()
    check(len(b)==r["bytes"] and sha(b)==r["sha256"],"retained raw identity")
    return b
def obj(p):return json.loads(raw(p))
def role(k):return obj(roles[k]["logical_path"])
def desc(p):
    row=members[p.lstrip("/")]
    return {k:row[k] for k in ("bytes","sha256","git_blob")} | {"original_path":"/"+row["canonical_path"]}
def norm(mapping):
    out={}
    for p,h in mapping.items():
        k=p if p.startswith("/") else ROOT+"/"+p
        check(k not in out or out[k]==h,"nonconflicting protection aliases");out[k]=h
    return out
def rows_map(rows):
    out={}
    for r in rows:
        check(r["path"] not in out,"unique protection row");out[r["path"]]=r["sha256"]
    return out
def audits(t,endpoints):
    pattern=r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]"
    matches=list(re.finditer(pattern,t,re.S))
    check(len(matches)==len(endpoints),"exact audit count")
    check(not re.sub(pattern,"",t,flags=re.S).strip(),"no additional audit output")
    out={}
    for endpoint,m in zip(endpoints,matches):
        check(endpoint==m.group(1),"exact audit order")
        axioms=[x.strip() for x in m.group(2).split(",") if x.strip()]
        check(set(axioms)<={"propext","Classical.choice","Quot.sound"} and len(axioms)==len(set(axioms)),"standard axioms only")
        out[endpoint]=axioms
    return out
def main():
    check(not (R/"evidence_validation.json").exists(),"no completed metadata repeat")
    expected=json.loads((R/"expected_source_inventory.json").read_text())
    check(len(members)==len(inventory)==324,"complete original inventory")
    check(len(roles)==56 and [x["role"] for x in role_rows if x["status"]!="EXACT_ORIGINAL_MEMBER"]==
          ["coordinator_failure","restoration_failure"],"exact success role absence")
    for r in inventory:raw("/"+r["canonical_path"])
    for r in expected["source_files"]:
        for base in (REPO,PREP):
            b=raw(base+"/"+r["path"])
            check(sha(b)==r["sha256"] and len(b)==r["bytes"],"unchanged bound source copy")
    plan=obj(REPO+"/plan.json")
    check(sha(raw(REPO+"/plan.json"))==expected["bindings"]["plan_sha256"],"original plan pin")
    guard=raw(REPO+"/batch_binding.py").decode()
    constants={k:re.search(r"^"+k+r" = '([0-9a-f]{64})'",guard,re.M).group(1) for k in ("COMPILER_SHA","CHECKER_SHA","HELPER_SHA")}
    for base in (REPO,PREP):
        check(sha(raw(base+"/execution_review.json"))==expected["root_execution_review_sha256"],"original Root execution review")
        check(raw(base+"/execution_review.json")==(R/"authority/root_execution_review.json").read_bytes(),"raw Root authority correspondence")
        check(raw(base+"/dispatch.json")==(R/"authority/dispatch.json").read_bytes(),"raw dispatch correspondence")
    run=json.loads((R/"provider/run.json").read_text());jobs=json.loads((R/"provider/jobs.json").read_text())
    artifacts=json.loads((R/"provider/artifacts.json").read_text())
    check(run["id"]==51819971414 and run["head_sha"]==expected["source_commit"] and run["run_attempt"]==1 and
          run["status"]=="completed" and run["conclusion"]=="success","original provider identity")
    job=next(j for j in jobs["jobs"] if j["id"]==160204397440)
    check(job["run_id"]==51819971414 and job["head_sha"]==expected["source_commit"] and job["conclusion"]=="success","original job identity")
    artifact=next(a for a in artifacts["artifacts"] if a["id"]==17861328355)
    check(artifact["size_in_bytes"]==5742222 and artifact["workflow_run"]["id"]==51819971414 and
          artifact["workflow_run"]["head_sha"]==expected["source_commit"],"original artifact identity")
    context=obj(D+"/execution_context.json")
    check(context["source_commit"]==expected["source_commit"] and context["bindings"]==expected["bindings"] and
          context["execution_review_sha256"]==expected["root_execution_review_sha256"],"original actual source context")
    base_inventory=obj(PREP+"/base_import_inventory.json");base_inputs=obj(PREP+"/base_execution_inputs.json")
    accepted={r["module"]:{"source":r["source_sha256"],"object":r["object_sha256"]} for r in base_inventory["modules"]}
    check(len(accepted)==len(base_inventory["modules"])==81,"exact accepted base union")
    base_protected=rows_map(base_inputs["protected_files"])
    check(len(base_protected)==1339,"exact original base protection count")
    restored=role("restored_inputs")
    check(restored["status"]=="EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED" and restored["source_object_import_pairs"]==81 and
          restored["p196_compilations"]==restored["p196_replays"]==0,"byte-only restoration")
    check(restored["restored_files"]==base_protected,"full exact restoration map")
    ready=role("native_runtime_ready")
    check(ready["status"]=="READY_PINNED_TOOLS_ONLY" and ready["lean_sha256"]==constants["COMPILER_SHA"] and
          ready["checker_sha256"]==constants["CHECKER_SHA"] and ready["p196_compilations"]==ready["p196_replays"]==0,
          "original pinned runtime readiness")
    stages=[];prior_file_rows=[];union_protected={}
    for i,stage in enumerate(plan["stages"]):
        name=stage["name"];module=stage["module"];sd=ROOT+"/"+stage["stage_directory"]
        original=stage["staging_directory"]+"/"+name+"/attempt_0001"
        endpoints=[stage["namespace"]+"."+e for e in stage["endpoints"]]
        source=raw(roles[f"{i}_source_snapshot"]["logical_path"]);object_raw=raw(roles[f"{i}_object"]["logical_path"])
        check(len(source)==stage["source_bytes"] and sha(source)==stage["source_sha256"] and source==
              raw(PREP+"/sources/"+name+".lean.txt"),"unchanged reviewed target source")
        check(object_raw.startswith(b"olean") and len(object_raw)>=64,"genuine object carrier")
        inv=obj(sd+"/harness/import_inventory.json")
        pins={r["module"]:{"source":r["source_sha256"],"object":r["object_sha256"]} for r in inv["modules"]}
        check(pins==accepted and len(pins)==81+i and inv["prospective_total_module_closure"]==82+i,"sequential accepted import union")
        check(inv["direct_p196_imports"]==stage["direct_p196_imports"],"actual direct import scope")
        inputs=obj(sd+"/harness/execution_inputs.json");input_map=rows_map(inputs["protected_files"])
        for path,h in base_protected.items():check(input_map.get(path)==h,"all base protections retained")
        for path,h in prior_file_rows:check(input_map.get(path)==h,"previous stage completed files retained")
        check(inputs["same_batch_predecessors"]==[{"index":j,"module":plan["stages"][j]["module"],
              "certificate_sha256":sha(raw(ROOT+"/"+plan["stages"][j]["stage_directory"]+"/stage_verified.json"))}
              for j in range(i)],"genuine predecessor certificate chain")
        check(inputs["dependency_count"]==81+i and inputs["complete_closure_count"]==82+i,"actual stage closure counts")
        harness=raw(sd+"/harness/compile_new_module.py");template=raw(PREP+"/templates/"+name+"/compile_new_module.py.template")
        check(template.count(b"__STAGE_INPUTS_SHA256__")==1 and harness==template.replace(b"__STAGE_INPUTS_SHA256__",
              sha(raw(sd+"/harness/execution_inputs.json")).encode()),"strict helper exact reviewed binding")
        cr=role(f"{i}_compile_receipt");ci=role(f"{i}_compile_invocation");cert=role(f"{i}_stage_verified")
        check(cr["status"]=="COMPILER_SUCCESS" and type(cr["returncode"]) is int and cr["returncode"]==0,"actual strict compile success")
        check(cr["module"]==module and cr["source_sha256"]==stage["source_sha256"] and
              cr["object_sha256"]==sha(object_raw) and cr["object_bytes"]==len(object_raw),"strict receipt source/object binding")
        target=BASE+"/"+module.replace(".","/")+".lean"
        lean=ROOT+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean"
        checker=ROOT+"/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"
        check(cr["command"]==[lean,"-j1","-s262144","-DwarningAsError=true","-o",original+"/module.olean",target],"exact strict command")
        check(cr["compiler_sha256"]==constants["COMPILER_SHA"] and cr["virtual_memory_limit_bytes"]==8589934592 and
              cr["timeout_seconds"]==60 and cr["official_replay"] is False and cr["old_import_build"] is False,"strict tools and caps")
        check(cr["protected_inputs_before"]==cr["protected_inputs_after"]==input_map==ci["protected_before"]==
              cert["compile_protected_inputs"] and cr["protected_inputs_unchanged"] is True,"all strict input maps unchanged")
        check(cr["harness_sha256"]==ci["harness_sha256"]==sha(harness),"actual strict helper pin")
        check(ci["compile_helper_invocations"]==1 and ci["prior_verified_stages"]==i and
              ci["official_helper_invocations"]==ci["old_import_compiles"]==ci["old_import_replays"]==0,"single original compile")
        compile_log=raw(roles[f"{i}_compiler_log"]["logical_path"])
        check(sha(compile_log)==cr["compiler_log_sha256"],"strict compiler log binding")
        compile_audit=audits(compile_log.decode(),endpoints)
        mirrors=role(f"{i}_compile_mirrors")
        check(mirrors["receipt_sha256"]==sha(raw(roles[f"{i}_compile_receipt"]["logical_path"])) and
              all(v["status"]=="MATCH" for v in mirrors["mirrors"].values()),"original mirror status")
        for file in ("receipt.json","compiler.log","source.lean.snapshot","module.olean","mirrors.json"):
            check(raw(original+"/"+file)==raw(sd+"/compile_history/"+name+"/attempt_0001/"+file),"exact original/mirror byte equality")
        attempts={p.split("/attempt_")[1].split("/")[0] for p in members if
             (p.startswith((sd+"/compile_history/"+name+"/").lstrip("/")) or
              p.startswith((stage["staging_directory"]+"/"+name+"/").lstrip("/"))) and "/attempt_" in p}
        check(attempts=={"0001"},"single original strict attempt")
        p=role(f"{i}_official_plan");official=role(f"{i}_official_receipt");wrapper=role(f"{i}_official_invocation")
        closure=dict(accepted);closure[module]={"source":sha(source),"object":sha(object_raw)}
        check(len(closure)==82+i and p["accepted_module_pins"]==accepted and p["closures"]=={name:closure},"actual first official closure")
        check(official["before"]==official["after"]==wrapper["expected_closure"]==cert["closure"]==closure,"same actual object closure")
        check(p["batch_plan_sha256"]==expected["bindings"]["plan_sha256"] and
              p["batch_review_sha256"]==expected["root_execution_review_sha256"] and p["future_stage_object_pins"] is None,
              "authorized actual stage plan")
        values={"__ACTUAL_PLAN_SHA__":sha(raw(sd+"/official_gate/plan.json")),
                "__STAGE_SOURCE_PLAN_SHA256__":sha(raw(sd+"/harness/endpoint_plan.json")),
                "__STAGE_INVENTORY_SHA256__":sha(raw(sd+"/harness/import_inventory.json")),
                "__STAGE_COMPILE_HARNESS_SHA256__":sha(harness),
                "__BATCH_BINDING_GUARD_SHA256__":plan["binding_guard_sha256"]}
        wt=raw(PREP+"/templates/"+name+"/run_first_replay.py.template").decode()
        for token,value in values.items():
            check(token in wt,"exact official binding token");wt=wt.replace(token,value)
        actual_wrapper=raw(sd+"/official_gate/run_first_replay.py")
        check(actual_wrapper.decode()==wt and sha(actual_wrapper)==wrapper["wrapper_sha256"],"actual wrapper exact reviewed binding")
        check(sha(raw(sd+"/official_gate/replay_owned_module.py"))==wrapper["helper_sha256"]==constants["HELPER_SHA"],"unchanged official helper")
        auth=obj(sd+"/official_gate/batch_stage_authorization.json")
        check(auth=={"schema":"p196-fixed-cut-chain-actual-stage-authorization-v1",
              "status":"BOUND_TO_ORIGINAL_ROOT_REVIEWED_FIXED_BATCH","not_an_independent_review":True,"stage_index":i,
              "batch_plan_sha256":expected["bindings"]["plan_sha256"],"batch_review_sha256":expected["root_execution_review_sha256"],
              "stage_plan_sha256":values["__ACTUAL_PLAN_SHA__"],"wrapper_sha256":sha(actual_wrapper),
              "compile_receipt_sha256":sha(raw(original+"/receipt.json")),"helper_sha256":constants["HELPER_SHA"]},
              "generated authorization explicitly non-independent")
        check(official["status"]==wrapper["status"]=="PASS" and official["module"]==wrapper["module"]==module,"actual official success")
        check(official["source_recompile"] is wrapper["source_recompile"] is False and
              official["address_space_limit_bytes"]==8589934592 and official["timeout_per_step"]==1200 and
              official["compiler_sha256"]==constants["COMPILER_SHA"] and official["checker_sha256"]==constants["CHECKER_SHA"] and
              wrapper["official_replays"]==1 and wrapper["fresh_endpoint_audits"]==len(endpoints) and
              wrapper["accepted_import_replays"]==0,"single official invocation and strict caps")
        check(wrapper["plan_sha256"]==values["__ACTUAL_PLAN_SHA__"] and
              wrapper["official_receipt_sha256"]==sha(raw(roles[f"{i}_official_receipt"]["logical_path"])),"original official receipt links")
        check(wrapper["protected_before"]==wrapper["protected_after"],"all official protections unchanged")
        protected=norm(wrapper["protected_before"])
        for path,h in cr["protected_inputs_before"].items():check(protected.get(path)==h,"strict protections retained officially")
        for path,h in protected.items():
            check(path not in union_protected or union_protected[path]==h,"unchanged all-stage protection union")
            union_protected[path]=h
        check(official["endpoints"]==endpoints,"exact original endpoint scope")
        steps=official["steps"]
        check([x["stage"] for x in steps]==["official_kernel_replay","imported_axiom_audit"] and
              all(type(x["returncode"]) is int and x["returncode"]==0 for x in steps),"both original official processes succeed")
        query=raw(roles[f"{i}_audit_query"]["logical_path"])
        expected_query=("import "+module+"\n"+"".join("#print axioms "+e+"\n" for e in endpoints)).encode()
        check(query==expected_query,"fresh exact imported audit query")
        check(steps[0]["command"]==[checker,"--verbose",module] and
              steps[1]["command"]==[lean,"-j1","-s65536","-DwarningAsError=true",roles[f"{i}_audit_query"]["logical_path"]],
              "exact official replay and audit commands")
        kernel=raw(roles[f"{i}_kernel_log"]["logical_path"]);audit=raw(roles[f"{i}_audit_log"]["logical_path"])
        check(kernel==("replaying "+module+"\n").encode() and sha(kernel)==steps[0]["log_sha256"] and
              sha(audit)==steps[1]["log_sha256"],"exact original replay and audit logs")
        observed=audits(audit.decode(),endpoints)
        check(observed==wrapper["ordered_axiom_audit"]==cert["ordered_axiom_audit"]==compile_audit,"original ordered axiom correspondence")
        check(cert["status"]=="PASS_CURRENT_STAGE_COMPILE_REPLAY_AND_AUDITS" and
              cert["independent_acceptance"]=="PENDING_EXTERNAL_ORIGINAL_EVIDENCE_REVIEW" and
              cert["index"]==i and cert["module"]==module and cert["compile_helper_invocations"]==
              cert["official_helper_invocations"]==1 and cert["fresh_endpoint_audits"]==len(endpoints),
              "genuine certificate pending external acceptance")
        for key in ("old_import_compiles","old_import_replays","solver_calls","native_queries"):check(cert[key]==0,"no unrelated stage calls")
        check(cert["compile_receipt_sha256"]==sha(raw(original+"/receipt.json")) and
              cert["official_receipt_sha256"]==sha(raw(roles[f"{i}_official_receipt"]["logical_path"])) and
              cert["invocation_sha256"]==sha(raw(roles[f"{i}_official_invocation"]["logical_path"])),"certificate original receipt chain")
        for row in cert["original_files"]+cert["durable_original_stage_files"]:
            if row["path"].lstrip("/") in members:
                rr=members[row["path"].lstrip("/")]
                check(rr["sha256"]==row["sha256"] and rr["bytes"]==row["bytes"],"retained certificate bytes exact")
            else:check(protected.get(row["path"])==row["sha256"],"unexported accepted input protected")
        prior_file_rows += [(r["path"],r["sha256"]) for r in cert["original_files"]]
        prior_file_rows.append((sd+"/stage_verified.json",sha(raw(sd+"/stage_verified.json"))))
        accepted=closure
        stages.append({"index":i,"name":name,"module":module,"status":"PASS_ORIGINAL_COMPILE_REPLAY_AND_AUDITS",
            "source_sha256":sha(source),"source_bytes":len(source),"object_sha256":sha(object_raw),"object_bytes":len(object_raw),
            "accepted_dependency_count":81+i,"closure_count":82+i,"endpoint_count":len(endpoints),"endpoints":endpoints,
            "compile_protected_entries":len(input_map),"official_protected_keys":len(wrapper["protected_before"]),
            "official_normalized_protected_paths":len(protected),"compile_seconds":cr["wall_seconds"],
            "kernel_seconds":steps[0]["seconds"],"audit_seconds":steps[1]["seconds"],"ordered_axiom_audit":observed,
            "raw_roles":{kind:desc(roles[f"{i}_{kind}"]["logical_path"]) for kind in
              ("source_snapshot","object","compile_receipt","compiler_log","official_plan","official_invocation",
               "official_receipt","kernel_log","audit_log","audit_query","stage_verified")}})
    batch=role("batch_verification")
    check(batch["status"]=="PASS_ALL_THREE_STAGES_PENDING_INDEPENDENT_ORIGINAL_EVIDENCE_REVIEW" and
          batch["module_count"]==batch["strict_compiles"]==batch["same_object_official_replays"]==3 and
          batch["fresh_endpoint_audits"]==11 and batch["runtime_restorations"]==1 and
          batch["independent_acceptance"] is None and batch["P196"]=="UNRESOLVED","original batch summary")
    for key in ("compiler_source_replays","old_import_compiles","old_import_replays","solver_calls","native_queries"):
        check(batch[key]==0,"no repeated or unrelated mathematics")
    for i,row in enumerate(batch["stage_certificates"]):
        check(row["sha256"]==stages[i]["raw_roles"]["stage_verified"]["sha256"] and
              row["bytes"]==stages[i]["raw_roles"]["stage_verified"]["bytes"],"batch original certificate binding")
    result={"schema":"p196-fixed-cut-chain-original-evidence-validation-v1",
        "status":"PASS_ORIGINAL_FIXED_BATCH_EVIDENCE_PENDING_INDEPENDENT_ROOT_ACCEPTANCE",
        "checks":sum(counts.values()),"check_categories":counts,"modules":stages,"module_count":3,"endpoint_count":11,
        "source_commit":expected["source_commit"],"run_id":51819971414,"job_id":160204397440,"attempt":1,
        "accepted_base_dependency_count":81,"full_union_modules":84,"all_stage_normalized_protection_union":len(union_protected),
        "original_artifact_id":17861328355,"original_archive_sha256":"8416a3bb0be50938c77957102efea8c38607f65be52db06b56709321f5533780",
        "original_member_count":324,"original_role_count":58,"present_roles":56,
        "new_archive_reads":0,"new_proof_calls":0,"new_decoder_calls":0,"independent_acceptance":None,"P196":"UNRESOLVED"}
    dump(R/"evidence_validation.json",result)
    print(json.dumps({"status":result["status"],"checks":result["checks"],"modules":3,"endpoints":11,
        "union_protected":len(union_protected),"stages":[{k:v for k,v in s.items() if k not in ("raw_roles","ordered_axiom_audit","endpoints")} for s in stages]}))
try:
    main()
except BaseException as error:
    dump(R/"evidence_validation_failure.json",{"status":"METADATA_VALIDATOR_ERROR","error_type":type(error).__name__,
       "error":str(error),"checks_completed":sum(counts.values()),"categories":counts,"archive_reads":0,"proof_calls":0,
       "original_evidence_unchanged":True})
    raise


