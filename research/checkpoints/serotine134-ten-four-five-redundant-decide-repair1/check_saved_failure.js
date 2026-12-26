function checkTenFourFiveFailure(input,hash) {
 const checks=[];const C=(id,passed)=>checks.push({id,passed:!!passed});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const err=input.files.find(x=>x.path.endsWith("LEAN_ERRORS.txt")),saved=input.files.find(x=>x.path.endsWith("ORIGINAL_RESULT.json"));
 C("two_saved_texts",input.files.length===2);
 for(const x of input.files) {C("saved_pin_"+x.path.split("/").pop(),same(hash(x.content),x.pin));C("saved_git_"+x.path.split("/").pop(),hash(x.content).git_blob===x.reported_git);}
 const r=JSON.parse(saved.content),m="P196.Actual196NongrowthAdjacency.TenFourFiveAffineIncomingProfile",st=r.stages[0];
 C("evidence_commit",input.evidence_commit==="cc911f8b4490357a76a03e6634c2b5cc1370e597");
 C("run",r.identity.run_id===52015548580);C("job",r.identity.job_id===160827629058);C("attempt",r.identity.run_attempt===1);
 C("head",r.identity.head==="94184bec07439731de23d2394e1cc76213dd6d04");
 C("transcript_valid",r.transcript_valid===true);
 C("parser_75_0",r.checks_passed===75&&r.checks_failed===0);
 C("failed_only_compile",r.stages.length===1&&st.module===m&&st.kind==="compile"&&st.status==="FAILED");
 C("nonzero_return",st.returncode===1);C("no_timeout",st.timed_out===false);C("not_interrupted",st.interrupted===false);C("no_warning",st.warning_seen===false);
 C("failed_source_before",st.source_hashes_before[m]===input.baseline_source_sha256);C("failed_source_after",st.source_hashes_after[m]===input.baseline_source_sha256);
 C("three_object_keys",Object.keys(st.object_hashes_before).length===3&&Object.keys(st.object_hashes_after).length===3);
 C("all_objects_null",Object.values(st.object_hashes_before).every(x=>x===null)&&Object.values(st.object_hashes_after).every(x=>x===null));
 C("accepted_zero",r.accepted.length===0&&r.accepted_module_count===0&&r.accepted_endpoint_count===0);
 C("failed_partition",same(r.partition.failed,[m]));
 C("unattempted_two",same(r.partition.unattempted,["P196.Actual196NongrowthAdjacency.NineFourteenZeroObstruction","P196.Actual196NongrowthAdjacency.TenFourFiveNonzeroGrowingIncomingProfile"]));
 C("terminal_bytes",r.terminal_log_bytes===34496);C("terminal_sha",r.terminal_log_sha256==="1e818efefa06cefe4af14dcc962768ddb0ed2c0d9496a134ab5cf7c8c24dbde7");
 const ds=[...err.content.matchAll(/TenFourFiveAffineIncomingProfile\.lean:(\d+):(\d+): error: (.+)/g)].map(x=>({line:Number(x[1]),column:Number(x[2]),message:x[3]}));
 C("four_diagnostics",ds.length===4);
 C("exact_lines_columns",same(ds.map(x=>[x.line,x.column]),[[234,4],[249,6],[254,6],[259,6]]));
 C("same_diagnostic",ds.every(x=>x.message==="no goals to be solved"));
 C("deleted_only_reported_lines",same(input.deleted_lines.map(x=>x.original_line),ds.map(x=>x.line)));
 C("failed_axiom_diagnostic_retained",(r.stage_record_bindings[0].observed_axioms[m+".actual196_ten_four_five_affine_incoming_profile"]||[]).includes("sorryAx"));
 C("no_current_native_acceptance",input.current_native_acceptance===false);
 C("no_original_endpoint_reads",input.original_endpoint_reads===0);
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-saved-failure-binding-static-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,diagnostics:ds,original_parser_checks_attributed:75,original_parser_rerun:false,current_native_acceptance:false,original_endpoint_reads:0};
}
