function validateOriginalRestorationPinFailure(x,H){
 const checks=[];function need(v,n){if(!v)throw Error(n);checks.push({check:n,pass:true});}
 need(x.run.id===51832451884&&x.run.head_sha==="58561d87adfdb2df658355ddb9b423fb16aa68e4"&&x.run.run_attempt===1&&x.run.conclusion==="failure","Original terminal run");
 need(x.job.id===160244180914&&x.job.run_id===x.run.id&&x.job.conclusion==="failure","Original terminal job");
 const roles=["coordinator_failure","coordinator_context","official_started","restoration_driver_log"];
 need(x.decoded.records.length===25&&x.decoded.frames===46&&JSON.stringify(Object.keys(x.decoded.files))===JSON.stringify(roles),"Exact 25 observations and four original bodies");
 for(const role of roles){const f=x.decoded.files[role],pin=H(f.utf8);need(pin.sha256===f.sha256&&pin.bytes===f.bytes,"Raw identity "+role);}
 need(x.decoded.records.filter(r=>r.status==="ABSENT_FROM_THIS_EXECUTION").length===21,"Other 21 roles absent");
 const fail=JSON.parse(x.decoded.files.coordinator_failure.utf8),ctx=JSON.parse(x.decoded.files.coordinator_context.utf8),start=JSON.parse(x.decoded.files.official_started.utf8);
 need(fail.status==="INCOMPLETE_REQUIRES_EXPLICIT_REVIEW"&&fail.phase==="EXACT_ACCEPTED_AND_COMPILED_BYTE_RESTORATION","Actual phase");
 for(const k of ["target_source_compilations","metadata_freezer_invocations","official_wrapper_invocations","old_import_compiles","old_proof_replays"])need(fail[k]===0,"Observed zero "+k);
 need(ctx.source_commit.sha===x.run.head_sha&&ctx.original_run.id===x.run.id,"Original context source and run");
 need(ctx.independent_review_sha256===H(x.review).sha256,"Current execution review");
 need(ctx.bindings.requirements_sha256===H(x.requirements).sha256&&ctx.bindings.restorer_sha256===H(x.restorer).sha256,"Context original file pins");
 need(ctx.bindings.hosted_plan_sha256===H(x.plan).sha256,"Context hosted plan");
 need(start.source_commit===x.run.head_sha&&start.run_id===x.run.id&&start.hosted_plan_sha256===H(x.plan).sha256,"Original start marker");
 const m=x.restorer.match(/^REQUIREMENTS_SHA = '([0-9a-f]{64})'$/m);
 need(m&&m[1]==="3816a769116965fc4bca8a6fe6161d5b0c9db6b1cb32ddb6b76190e0dc7624d8","Original stale digest literal");
 need(H(x.requirements).sha256==="a598781a8850b928bacaa4366f14987bc0f3c18cee720f1bedfc3ab7ee0aa84c"&&m[1]!==H(x.requirements).sha256,"Actual named file differs");
 const log=x.decoded.files.restoration_driver_log.utf8;
 need(log.includes("line 399, in main")&&log.includes("checked(package / 'requirements.json', REQUIREMENTS_SHA)")&&log.endsWith("OwnedCheckError: Pinned file digest\n"),"Exact original failing statement");
 need(!x.decoded.files.restoration_started&&!x.decoded.files.actual_plan_freeze_log&&!x.decoded.files.official_stage_receipt,"No later stage receipt");
 return {schema:"p196-transition-image-original-restoration-pin-failure-validation-v1",status:"PASS_ORIGINAL_ZERO_PROOF_FAILURE_CUSTODY",source_commit:x.run.head_sha,run_id:x.run.id,job_id:x.job.id,metadata_checks:checks.length,checks,emitted_original_bodies:4,ordered_role_observations:25,original_log_fetches:1,original_decoder_invocations:1,original_artifact_downloads:0,archive_scans:0,compiler_calls:0,checker_calls:0,proof_acceptance:false,observed_target_source_compilations:0,observed_freezer_invocations:0,observed_official_wrapper_invocations:0};
}
