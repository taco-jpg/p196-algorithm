function verifyCacheTraceNewActualPredecodeBinding(input) {
 const {peer,guard,pin,sourcePin,requestReadback,peerReadback,companionReadback}=input;
 const checks=[];const check=(name,ok)=>{checks.push({name,pass:ok===true});if(ok!==true)throw Error(name);};
 check("New independent actual-binding status",peer.status==="PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_FIRST_COMPILE_ACTUAL_ORIGINAL_BINDING");
 check("Exact actual source tuple",peer.actual.source_commit===guard.source_commit&&peer.actual.tree===guard.tree&&peer.actual.operations_parent===guard.operations_parent&&peer.actual.run_id===guard.run_id&&peer.actual.job_id===guard.job_id&&peer.actual.attempt===guard.attempt);
 check("Exact branch event and workflow",peer.actual.branch===guard.branch&&peer.actual.event===guard.event&&peer.actual.workflow_path===guard.workflow_path);
 check("Exact already-published original identity",peer.original_log_sha256===pin.sha256&&peer.original_log_bytes===pin.bytes&&peer.original_log_git_blob===pin.git_blob);
 check("Exact frozen decoder identity",peer.decoder_source_sha256===sourcePin.sha&&peer.decoder_source_bytes===sourcePin.bytes&&peer.decoder.git_blob===sourcePin.blob);
 check("Exact frozen decoder function",peer.decoder_function==="decodeNativeAcceptanceCacheTraceOwnedCompileDiagnostics");
 check("Actual workspace binding",peer.observed_GITHUB_WORKSPACE===guard.actual_observed_workspace&&peer.expected_GITHUB_WORKSPACE===guard.expected_workspace&&peer.actual_workspace_matches_frozen_decoder===true);
 check("Independent closed original ledger",peer.original_intake_closed===true&&peer.original_log_requests===1&&peer.decoder_invocations===0&&peer.original_artifact_reads===0);
 check("Root original ledger remains closed",guard.closed===true&&guard.original_log_requests===1&&guard.decoder_invocations===0&&guard.original_artifact_reads===0);
 check("No fallback or extra original authorization",peer.archive_fallback_authorized===false&&peer.additional_original_request_authorized===false);
 check("103 new comparisons accepted without old replay",peer.total_new_comparisons===103&&peer.all_new_checks_pass===true&&peer.prior_133_comparison_replays===0&&peer.accepted_source_validator_replays===0&&peer.accepted_decoder_validator_replays===0);
 check("No outcome inferred by independent binding",peer.compiler_outcome===null&&peer.failure_cause===null&&peer.proof_acceptance===false&&peer.full_kernel_acceptance===false);
 check("Actual request immutable two-path readback",requestReadback.commit==="4df63084d5c3840207bb5337badcd85cc125253a"&&requestReadback.path_count===2&&requestReadback.status==="EXACT_REMOTE_COMMIT_TREE_AND_PATHS");
 check("Independent addendum immutable seventeen-path readback",peerReadback.commit==="fe335252be36ba948fd878aaf61014bb203dedd8"&&peerReadback.path_count===17&&peerReadback.status==="EXACT_REMOTE_COMMIT_TREE_AND_PATHS");
 check("Independent companion immutable eight-path readback",companionReadback.commit==="e0baa5ce2ad6032c587bf1bd4544ef59f4e2644e"&&companionReadback.path_count===8&&companionReadback.status==="EXACT_REMOTE_COMMIT_TREE_AND_PATHS");
 return {schema:"p196.root.cache_trace.first_compile.new_predecode_binding.v1",status:"PASS_NEW_ACTUAL_ORIGINAL_BINDING_ONLY",checks,passed:checks.length,accepted_prior_peer_comparisons:133,new_peer_comparisons:103,old_validator_replays:0,original_requests:0,decoder_invocations:0,proof_calls:0,P196:"UNRESOLVED"};
}
