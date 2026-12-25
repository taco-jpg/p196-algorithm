function checkGitPreflightRepair(x,U,G){
 const checks=[];const c=(id,ok,detail=null)=>{checks.push({id,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(id);};
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const spans=t=>{
   const ms=[...t.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];
   return Object.fromEntries(ms.map((m,i)=>[m[1],t.slice(m.index,i+1<ms.length?ms[i+1].index:t.indexOf('\nif __name__ == "__main__":'))]));
 };
 c("baseline.controller_identity",JSON.stringify(pin(x.old))===JSON.stringify(x.old_pin));
 c("repair.controller_identity",JSON.stringify(pin(x.source))===JSON.stringify(x.new_pin));
 c("baseline.workflow_identity",JSON.stringify(pin(x.workflow))===JSON.stringify(x.workflow_pin));
 c("delta.exact_three_patches",x.patches.length===3);
 let f=x.old;
 for(const [i,p] of x.patches.entries()){
  c("delta.forward_segment_"+i,f.slice(p.offset,p.offset+p.old.length)===p.old);
  f=f.slice(0,p.offset)+p.new+f.slice(p.offset+p.old.length);
 }
 c("delta.complete_forward",f===x.source);
 let r=x.source;
 for(const [i,p] of [...x.patches].reverse().entries()){
  c("delta.inverse_segment_"+i,r.slice(p.offset,p.offset+p.new.length)===p.new);
  r=r.slice(0,p.offset)+p.old+r.slice(p.offset+p.new.length);
 }
 c("delta.complete_inverse",r===x.old);
 const a=spans(x.old),b=spans(x.source);
 c("definitions.names_and_order",JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)));
 for(const n of Object.keys(a).filter(n=>!["git","main"].includes(n)))c("unchanged."+n,a[n]===b[n],pin(a[n]));
 c("main.only_diagnostic_reference",b.main.replace(', "git_diagnostics": GIT_DIAGNOSTICS','')===a.main);
 c("git.readonly_verbs_unchanged",b.git.includes('args[0] in ("rev-parse", "rev-list", "show", "diff", "merge-base")'));
 c("git.exact_workspace_guard",b.git.includes('need(workspace and Path(workspace).resolve() == ROOT, "GIT_WORKSPACE_ROOT_MISMATCH")'));
 c("git.workspace_guard_precedes_process",b.git.indexOf("GIT_WORKSPACE_ROOT_MISMATCH")<b.git.indexOf("subprocess.run("));
 c("git.one_exact_safe_directory",b.git.includes('["git", "-c", "safe.directory=" + str(ROOT), "-C", str(ROOT), *args]')&&(x.source.match(/safe\.directory=/g)||[]).length===1);
 c("git.no_wildcard_trust",!x.source.includes("safe.directory=*")&&!x.source.includes("safe.directory=/*"));
 const envOld=a.git.slice(a.git.indexOf("    env ="),a.git.indexOf("    result ="));
 const envNew=b.git.slice(b.git.indexOf("    env ="),b.git.indexOf("    diagnostic ="));
 c("git.sanitized_environment_unchanged",envOld===envNew);
 c("git.no_persistent_config_write",!x.source.includes('"config",')&&!x.source.includes('"--global"'));
 c("git.one_subprocess_no_shell",(x.source.match(/subprocess\.run\(/g)||[]).length===1&&!x.source.includes("shell=True"));
 c("git.timeout_capture_unchanged",b.git.includes("stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=remaining(), check=False)"));
 c("git.returncode_still_fatal",b.git.includes('need(result.returncode == 0, "READ_ONLY_GIT_FAILED")'));
 c("git.stdout_unchanged_return",b.git.endsWith("    return result.stdout\n\n"));
 c("diagnostic.fixed_start_fields",b.git.includes('diagnostic = {"call": len(GIT_DIAGNOSTICS) + 1, "verb": args[0],\n        "returncode": None, "classification": "started"}'));
 c("diagnostic.fixed_return_fields",b.git.includes('"returncode": result.returncode, "classification": "ok" if result.returncode == 0')&&b.git.includes('"stderr_bytes": len(result.stderr)'));
 c("diagnostic.sanitized_labels_only",b.git.includes('diagnostic["classification"] = label')&&b.git.includes('diagnostic["classification"] = "not_ancestor"'));
 c("diagnostic.bounded_stderr_classification",b.git.includes("excerpt = result.stderr[:8192].lower()"));
 c("diagnostic.no_raw_stream_print",!b.git.includes("print(result.")&&!b.git.includes("print(excerpt")&&!b.git.includes('diagnostic["stderr"]'));
 c("diagnostic.no_arguments_or_environment_print",!b.git.includes("json.dumps(args")&&!b.git.includes("json.dumps(env")&&!b.git.includes('diagnostic["args"]'));
 c("diagnostic.two_flushed_records_per_returned_call",(b.git.match(/print\("READ_ONLY_GIT_DIAGNOSTIC " \+ json\.dumps\(diagnostic, sort_keys=True\), flush=True\)/g)||[]).length===2);
 c("diagnostic.in_state_same_list",b.main.includes('"git_diagnostics": GIT_DIAGNOSTICS'));
 c("preflight.exact_body",a.preflight===b.preflight);
 c("acquisition.exact_body",a.acquire_failure_zip===b.acquire_failure_zip);
 c("validation.exact_body",a.inspect_zip===b.inspect_zip);
 c("workflow.exact_no_change",x.workflow===x.old_workflow);
 c("workflow.resources_unchanged",x.workflow.includes("ulimit -v 262144")&&x.workflow.includes("ulimit -t 30")&&x.workflow.includes("timeout --signal=TERM --kill-after=5s 120"));
 c("workflow.one_inspection",(x.workflow.match(/inspect_failure\.py --inspect/g)||[]).length===1);
 c("workflow.mandatory_pycompile",x.workflow.includes("python3 -m py_compile"));
 c("history.actual_zero_acquisitions",x.failure.new_failure_wrapper_acquisitions===0&&x.failure.new_original_native_artifact_acquisitions===0&&x.failure.new_native_proofs===0);
 c("history.error_exact",x.failure.original_observed_state.error==="READ_ONLY_GIT_FAILED");
 c("history.ancestry_confirmed_api",x.failure.source_ancestry_api.ahead_by===9&&x.failure.source_ancestry_api.behind_by===0);
 c("history.cause_unresolved",x.failure.diagnosis.includes("Exact failing command and cause are not yet exposed"));
 c("source.only_fixed_failure_endpoint",(x.source.match(/\/actions\/artifacts\//g)||[]).length===1&&!x.source.includes("/artifacts/17855270025"));
 c("source.no_git_mutation_or_proof",!/git\(["'](?:fetch|push|update-ref|commit|reset|checkout|add)/.test(x.source)&&!/\b(?:lean4checker|lake)\b|["']lean["']/.test(x.source));
 return{schema:"p196-r140-classifier-inspector-git-repair-static-v1",status:"STATIC_SOURCE_PASS_RUNTIME_UNATTEMPTED",checks_passed:checks.length,checks_failed:0,checks,controller:pin(x.source),workflow_template:pin(x.workflow),unchanged_definitions:Object.keys(a).filter(n=>!["git","main"].includes(n)),python_syntax_executed:false,git_subprocesses_executed:0,failure_artifact_acquisitions:0,original_artifact_requests:0,native_proof_commands:0,original_failure_cause_established:false};
}
