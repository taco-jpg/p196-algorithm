import hashlib,json,re,traceback
from pathlib import Path
R=Path(__file__).resolve().parent
P=R/"preserved"
checks=[]
def ck(n,v):
    if not v: raise AssertionError(n)
    checks.append(n)
def B(p): return (P/p).read_bytes()
def J(p): return json.loads(B(p))
def O(p): return J("original_stdout/"+p+".json")
def H(b): return hashlib.sha256(b).hexdigest()
def main():
    mf=json.loads((R/"custody_manifest.json").read_bytes())
    for r in mf["files"]:
        b=B(r["path"])
        ck("raw:"+r["path"],len(b)==r["bytes"] and H(b)==r["sha256"] and hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()==r["git_blob"])
    ck("custody43",len(mf["files"])==43)
    rec=O("compiler_stage_receipt"); start=O("compiler_stage_started"); inv=O("compile_invocation"); report=O("compiled_only_report"); restored=O("restored_inputs"); installation=O("installation_receipt")
    inputs=J("expected/harness/execution_inputs.json"); imports=J("expected/harness/import_inventory.json"); ep=J("expected/harness/endpoint_plan.json"); contract=J("expected/first_compile_contract.json"); review=J("reference/root_hosted_execution_review.json")
    source=B("expected/ProfileReachLoopCut.lean.txt"); obj=B("original_stdout/compiler_stage_object.olean")
    mod="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut"
    head="714b5048370f5c398219e8b9694756343d82e19f"
    sh="1767052ae9ce89aff2455ccf0497bbbc27c08650adda9a09bafcc9bb114bf69f"
    oh="e2bcac1c221f3f6fd4964c8d52ba0a26aaf540759f19fff02fe516923255b481"
    ck("source/snapshot",H(source)==sh and len(source)==3167 and B("original_stdout/compiler_stage_source_snapshot.lean.txt")==source)
    ck("object",H(obj)==oh and len(obj)==182928 and rec["object_sha256"]==oh and rec["object_bytes"]==182928)
    ck("compile success",rec["status"]=="COMPILER_SUCCESS" and type(rec["returncode"]) is int and rec["returncode"]==0 and rec["module"]==mod and rec["source_sha256"]==sh)
    command=["/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","-j1","-s262144","-DwarningAsError=true","-o","/tmp/p196_profile_reach_loop_cut_first_compile_staging/ProfileReachLoopCut/attempt_0001/module.olean","/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileReachLoopCut.lean"]
    ck("strict command",rec["command"]==command and inv["command"]==contract["command"])
    ck("compiler/limits",rec["compiler_sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and rec["timeout_seconds"]==60 and rec["virtual_memory_limit_bytes"]==8589934592)
    ck("harness",H(B("expected/harness/compile_new_module.py"))==rec["harness_sha256"]==contract["harness_sha256"]==review["harness_sha256"])
    for path,key in [("execution_inputs.json","execution_inputs_sha256"),("import_inventory.json","inventory_sha256"),("endpoint_plan.json","endpoint_plan_sha256")]:
        ck("input pin:"+path,H(B("expected/harness/"+path))==contract[key])
    ck("requirements",H(B("expected/restoration_requirements.json"))==restored["requirements_sha256"]==review["requirements_sha256"])
    ck("report identity",report["source_commit"]==inv["source_commit"]==head and report["run_id"]==51808834293 and report["run_attempt"]==1 and report["module"]==mod and report["source_sha256"]==sh and report["object_sha256"]==oh)
    for field,role in [("compile_receipt_sha256","compiler_stage_receipt.json"),("compile_started_sha256","compiler_stage_started.json"),("compiler_log_sha256","compiler_stage_log.log")]:
        ck("report original:"+field,report[field]==H(B("original_stdout/"+role)))
    ck("hosted plan",report["hosted_plan_sha256"]==review["plan_sha256"])
    ck("one target only",inv["compile_helper_invocations"]==report["compile_helper_invocations"]==report["new_target_compilations"]==1 and rec["official_replay"] is False and rec["old_import_build"] is False)
    for k in ["old_import_compiles","old_proof_replays","official_replays"]:
        ck("zero:"+k,type(inv[k]) is int and inv[k]==0 and type(report[k]) is int and report[k]==0)
    ck("official pending",report["fresh_imported_axiom_audits"]==0 and report["status"]=="COMPILED_ONLY_OFFICIAL_PENDING" and report["full_kernel_acceptance"] is False and report["P196"]=="UNRESOLVED")
    old={r["path"]:r["sha256"] for r in inputs["protected_files"]}
    ck("old1040",len(old)==len(inputs["protected_files"])==len(restored["restored_files"])==len(inv["prior_protected_files"])==1040)
    for p,h in old.items():
        for name,m in [("restored",restored["restored_files"]),("invocation",inv["prior_protected_files"]),("before",rec["protected_inputs_before"]),("after",rec["protected_inputs_after"])]:
            ck(name+":"+p,m.get(p)==h)
    full=dict(old); ck("only new source",command[-1] not in full); full[command[-1]]=sh
    ck("full1041",rec["protected_inputs_before"]==rec["protected_inputs_after"]==full and rec["protected_inputs_unchanged"] is True)
    ck("protection counts",type(report["original_protected_paths"]) is int and report["original_protected_paths"]==1040 and report["actual_compile_protection_entries"]==1041 and report["old_inputs_unchanged"] is True)
    for k,v in start.items():
        if k!="status": ck("started:"+k,rec.get(k)==v)
    ck("started remains original",start["status"]=="RUNNING")
    ck("workspace receipt/log exact",B("original_stdout/compiler_workspace_receipt.json")==B("original_stdout/compiler_stage_receipt.json") and B("original_stdout/compiler_workspace_log.log")==B("original_stdout/compiler_stage_log.log"))
    mirrors=O("compiler_stage_mirrors")
    ck("mirrors",len(mirrors["mirrors"])==5 and all(r["status"]=="MATCH" for r in mirrors["mirrors"].values()) and mirrors["receipt_sha256"]==report["compile_receipt_sha256"])
    names={r["module"] for r in imports["modules"]}; graph={}; closure={}
    ck("80/81 imports",len(names)==len(imports["modules"])==imports["accepted_dependency_modules"]==report["accepted_dependencies"]==80 and imports["prospective_total_module_closure"]==81 and mod not in names)
    for r in imports["modules"]:
        n=r["module"]; graph[n]=r["direct_p196_imports"]; closure[n]={"source":r["source_sha256"],"object":r["object_sha256"]}
        ck("edges:"+n,all(x in names for x in graph[n]))
        for k in ["source","object"]: ck(k+":"+n,full.get("/workspace/scratch/41adaf5a294f/"+r[k])==r[k+"_sha256"])
    direct=re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)\s*$",source.decode(),re.M)
    ck("direct import",direct==imports["direct_imports"]==ep["direct_imports"]==["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth"])
    seen=set(); todo=direct[:]
    while todo:
        n=todo.pop()
        if n not in seen: seen.add(n); todo.extend(graph[n])
    ck("transitive80",seen==names)
    closure[mod]={"source":sh,"object":oh}; ck("actual81 closure",report["complete_closure"]==closure)
    endpoint=ep["namespace"]+"."+ep["endpoints"][0]
    ck("one endpoint",len(ep["endpoints"])==ep["endpoint_count"]==1 and contract["endpoints"]==report["planned_official_endpoints"]==[endpoint])
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]\s*",B("original_stdout/compiler_stage_log.log").decode())
    ck("original ordered standard axioms",m is not None and m.group(1)==endpoint and [x.strip() for x in m.group(2).split(",")]==["propext","Classical.choice","Quot.sound"])
    ck("installation link",inv["installation_receipt_sha256"]==H(B("original_stdout/installation_receipt.json")) and installation["old_protected_rows"]==1040 and installation["old_protected_inputs_unchanged"] is True)
    ck("restoration no proof",restored["p196_compilations"]==restored["p196_replays"]==0 and restored["original_bytes_reconstructed_or_recompiled"] is False and restored["source_object_import_pairs"]==80)
    ready=O("native_runtime_ready")
    ck("READY unchanged",B("original_stdout/native_runtime_ready.json")==B("original_stdout/runtime_restoration_log.log") and ready["lean_sha256"]==rec["compiler_sha256"] and ready["checker_sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9")
    ck("transport trace receipt only",restored["git_blob_transport_maximum_attempts"]==3 and restored["git_blob_transport_http_retries"]==0 and restored["git_blob_transport_log_sha256"]=="68452bf5c73a0d23b195abde12594b136ce7a1f6d2e102b85f5489c3a49dffba" and restored["git_blob_transport_log_bytes"]==258636)
    run=J("provider/original_run.json"); jobs=J("provider/original_jobs_tool_result.json")["jobs"]; artifacts=J("provider/original_artifacts_tool_result.json")["artifacts"]
    ck("provider run",run["id"]==51808834293 and run["head_sha"]==head and run["status"]=="completed" and run["conclusion"]=="success" and run["run_attempt"]==1)
    ck("provider job",len(jobs)==1 and jobs[0]["id"]==160168863006 and jobs[0]["run_id"]==run["id"] and jobs[0]["conclusion"]=="success")
    ck("provider artifact",len(artifacts)==1 and artifacts[0]["id"]==17858035732 and artifacts[0]["size_in_bytes"]==3520269 and artifacts[0]["digest"]=="sha256:8b4c322fec155a66a16e7b70377607b4a18900987d27016c201f1d42fff04816")
    decode=J("metadata/original_decode_invocation.json")
    ck("once-only intake",decode["frames"]==763 and decode["roles"]==23 and decode["exported_bodies"]==20 and decode["original_decodes"]==1 and decode["old_log_redecoded"] is False and decode["artifact_downloads"]==decode["archive_scans"]==decode["proof_calls"]==0)
    ck("log exact",H(B("provider/original_job.log"))==decode["log"]["sha256"])
    ck("reviewed decoder",H(B("reference/decode_owned_stdout.js"))==decode["decoder_sha256"] and H(B("reference/independent_decoder_review.json"))==decode["decoder_review_sha256"])
    failed=J("history/original_zero_compiler_failure_51802359926/coordinator_failure.json")
    ck("old zero-compile history",failed["phase"]=="EXACT_INPUT_RESTORATION" and failed["compile_helper_invocations"]==failed["official_replays"]==failed["old_import_compiles"]==failed["old_proof_replays"]==0 and failed["http_status"] is None)
    return {"status":"PASS_ORIGINAL_COMPILED_ONLY_EVIDENCE_READBACK","run_id":51808834293,"job_id":160168863006,"source_commit":head,"module":mod,"source_sha256":sh,"object_sha256":oh,"object_bytes":len(obj),"compile_receipt_sha256":report["compile_receipt_sha256"],"compiled_only_report_sha256":H(B("original_stdout/compiled_only_report.json")),"accepted_dependency_modules":80,"logical_module_count":81,"original_protected_paths":1040,"actual_protected_paths":1041,"check_count":len(checks),"checks":checks,"original_target_compilations":1,"official_replays":0,"official_gate":"PENDING","root_independent_acceptance":"PENDING","full_kernel_acceptance":False,"transport_trace_body_intaken":False,"transport_trace_retained_artifact":17858035732,"provider_calls_here":0,"original_log_decodes_here":0,"archive_reads_here":0,"compiler_calls_here":0,"proof_calls_here":0,"raw_json_reserialized":False,"P196":"UNRESOLVED"}
try:
    result=main()
except Exception as exc:
    (R/"metadata_validation_failure.json").write_text(json.dumps({"status":"REVIEW_FAILED","passed_checks":len(checks),"error":str(exc),"traceback":traceback.format_exc(),"checks":checks,"subject_mutated":False},indent=2)+"\n")
    raise
else:
    (R/"metadata_validation.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="checks"}))
