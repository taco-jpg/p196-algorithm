function checkNative46DataBoundary(I,H){
 const checks=[], c=(name,ok)=>checks.push({name,ok:!!ok}), e=(n,a,b)=>c(n,H.equal(a,b));
 const D=I.documents,m=JSON.parse(D.manifest.raw),s=JSON.parse(D.input.raw),it=JSON.parse(D.interface.raw),old=JSON.parse(D.prior_input.raw),ri=JSON.parse(D.routing_inverse.raw),code=D.controller.raw;
 for(const [n,w]of Object.entries(D))e("whole identity "+n,H.textPin(w.raw),w.pin);
 e("one exact case",s.cases.map(x=>[x.name,x.controller,x.manifest]),[["fresh_native46_full_validation",D.controller.pin,D.manifest.pin]]);
 e("counts",s.cases[0].expected_counts,{copied_providers:225,copied_object_bytes:128749088,new_sources:9,source_bytes:86704,drivers:9,driver_bytes:17299,public_types:29,ordered_audits:29});e("manifest counts",m.counts,s.cases[0].expected_counts);
 c("1177 exclusions",s.cases[0].expected_consumed_count===1177);
 c("634 documents",s.document_count===634&&s.documents.length===634);c("93438409 bytes",s.document_bytes===93438409&&s.documents.reduce((a,r)=>a+r.pin.bytes,0)===93438409);
 const cache=new Map(s.documents.map(r=>[r.pin.git_blob,r.pin]));c("unique catalog",cache.size===634);
 for(const r of old.documents)e("retained document "+r.pin.git_blob,cache.get(r.pin.git_blob),r.pin);
 for(const [n,p]of Object.entries(I.current_authority))e("actual225 cache "+n,cache.get(p.git_blob),p);
 for(const t of m.build_order)for(const [r,p]of Object.entries({source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer}))e("selected cache "+t.index+"/"+r,cache.get(p.git_blob),p);
 e("controller cache",cache.get(D.controller.pin.git_blob),D.controller.pin);e("manifest cache",cache.get(D.manifest.pin.git_blob),D.manifest.pin);
 e("checker retained",D.checker.pin,it.history.prior_complete_checker);
 for(const [n,k]of [["checker","checker"],["input","input"],["controller","controller"],["manifest","manifest"],["workflow","workflow"]])e("interface "+n,D[n].pin,it[k]);
 const names=["require","sha","blobsha","identity","check","save","imports_of","get_blob","select_path","validate_inputs"];e("only ten functions",it.selected_functions,names);
 for(const n of names){const a=code.search(new RegExp("^def "+n+"\\(","m")),b=code.indexOf("\ndef ",a+5);c("anchored "+n,a>=0);e("complete slice "+n,H.textPin(code.slice(a,b<0?undefined:b)),it.raw_selected_function_slices[n]);}
 e("controller manifest constant",JSON.parse(/^MANIFEST_PIN=(.*)$/m.exec(code)[1]),D.manifest.pin);e("controller counts constant",JSON.parse(/^EXPECTED_COUNTS=(.*)$/m.exec(code)[1]),m.counts);c("controller consumed constant",/^CURRENT_CONSUMED_COUNT=1177$/m.test(code));
 for(const r of ri.rows){e("routing before "+r.name,H.textPin(r.full_before_utf8),r.before);e("routing after "+r.name,H.textPin(r.full_after_utf8),r.after);}
 const route=ri.rows.find(r=>r.name==="data_workflow");e("whole data workflow inverse",route.full_after_utf8,D.workflow.raw);e("whole data workflow pin",route.after,D.workflow.pin);
 c("exact workflow pins",D.workflow.raw.includes("CHECKER_PIN = "+JSON.stringify(D.checker.pin))&&D.workflow.raw.includes("INPUT_PIN = "+JSON.stringify(D.input.pin)));
 c("fresh first-run-only path",D.workflow.raw.includes(it.route.activation_path)&&D.workflow.raw.includes('assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&D.workflow.raw.includes('assert os.environ["GITHUB_RUN_NUMBER"] == "1"'));
 c("one bounded helper",D.workflow.raw.includes('timeout=300, env=child_environment')&&D.workflow.raw.includes('"checker_invocations": 1')&&D.workflow.raw.includes('child_environment.pop("GITHUB_TOKEN", None)'));
 c("immutable hydration",D.workflow.raw.includes('path.chmod(0o444)')&&D.workflow.raw.includes('identity(raw) == {k: pin[k] for k in ("git_blob", "bytes", "sha256")}'));
 c("actual success gate",D.workflow.raw.includes('completed.returncode == 0 and result is not None and result["findings"] == []')&&D.workflow.raw.includes('result["status"] == "PASS_COMPLETE_PINNED_VALIDATION"'));
 c("exact restricted selected AST",D.checker.raw.includes('check_function_calls(node)')&&D.checker.raw.includes('module = ast.Module(body=[selected[name] for name in FUNCTIONS]')&&D.checker.raw.includes('assertion(all(name not in env for name in FORBIDDEN_ENTRIES)'));
 c("offline exact cache",D.checker.raw.includes('env["api_json"] = api_json_unavailable')&&D.checker.raw.includes('OFFLINE_ONLY_IMMUTABLE_BLOB_CACHE_MISS'));
 c("index narrow boundary",D.checker.raw.includes('assertion("index" not in ALLOWED_METHODS')&&it.retained_index_guard.index_globally_forbidden===true);e("exact index controls",[it.retained_index_guard.positive_ast_controls,it.retained_index_guard.negative_ast_controls],[4,12]);
 c("all predicate visits required",it.required_actual_result.failed_require_evaluations===0&&it.required_actual_result.unvisited_require_sites===0&&it.required_actual_result.cache_misses===0);
 for(const n of ["controller_main","source_compilers","imported_type_compilers","provider_restore","runtime_install","observer","adopter"])c("no actual "+n,it.execution_scope[n]===0);
 c("no current actual result",it.actual_origin===null&&it.actual_result===null&&it.actual_entries===0&&it.automatic_retry===false);
 return{schema:"P196_NATIVE46_DISTINCT_DATA_BOUNDARY_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),actual_invocations:0};
}
