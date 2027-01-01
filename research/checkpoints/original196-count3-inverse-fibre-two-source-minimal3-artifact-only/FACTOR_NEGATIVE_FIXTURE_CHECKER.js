// Synthetic semantic negatives rebind only the mutated evidence text hash, to exercise the inner guards.
function checkCarryFactorNegatives(base, check, identityOf) {
 const clone=x=>JSON.parse(JSON.stringify(x)),cases=[
 ["original_second_invocation","native_receipt",x=>x.invocations=2],
 ["original_compile_exit","native_receipt",x=>x.stages.compile.exit_code=1],
 ["original_checker_missing","native_receipt",x=>delete x.stages.official_checker],
 ["original_runtime_changed","native_receipt",x=>x.runtime_integrity_after.lean_sha256="0".repeat(64)],
 ["original_audit_promoted","native_receipt",x=>x.inline_axiom_audit.reports[0].axioms=["sorryAx"]],
 ["original_object_changed","native_receipt",x=>x.object.git_blob="0".repeat(40)],
 ["original_bound_claim_removed","native_receipt",x=>x.root_original_binding_validated=false],
 ["original_provider_rebuild","native_receipt",x=>x.accepted_provider_compiles=1],
 ["original_stream_truncated","native_receipt",x=>x.stages.compile.stdout=x.stages.compile.stdout.slice(1)],
 ["Root_wrong_run","root_adoption",x=>x.run_id++],
 ["Root_wrong_factor_status","root_adoption",x=>x.results[0].status="PASS_SOURCE_ONLY"],
 ["Root_wrong_ordered_audits","root_adoption",x=>x.results[0].ordered_audits.reverse()],
 ["transport_wrong_source","transport_receipt",x=>x.source.git_blob="0".repeat(40)],
 ["transport_wrong_outer","transport_receipt",x=>x.outer_archive.sha256="0".repeat(64)],
 ["transport_wrong_member","transport_receipt",x=>x.extracted_member="object/Other.olean"],
 ["transport_wrong_controller","transport_receipt",x=>x.controller.git_blob="0".repeat(40)],
 ["transport_retry","transport_receipt",x=>x.request_retries=1],
 ["transport_proof_execution","transport_receipt",x=>x.compiler_invocations=1],
 ["transport_original_log_reread","transport_receipt",x=>x.original_job_log_endpoint_reads=1],
 ["transport_extra_GET","transport_receipt",x=>x.requests.push(x.requests[0])],
 ["transport_signed_auth","transport_receipt",x=>x.requests[3].authorization_attached=true],
 ["transport_denied_metadata","transport_receipt",x=>x.requests[1].status=403],
 ["transport_second_attempt","transport_receipt",x=>x.current_attempt=2],
 ["readback_incomplete","full_binary_readback",x=>x.complete_base64_equal=false],
 ["readback_hash_mismatch","full_binary_readback",x=>x.independent_raw_byte_hashes_match=false],
 ["readback_wrong_object","full_binary_readback",x=>x.object.sha256="0".repeat(64)],
 ["readback_wrong_size","full_binary_readback",x=>x.canonical_base64_characters--],
 ["readback_wrong_publication","full_binary_readback",x=>x.publication="0".repeat(40)],
 ["readback_proof_replay","full_binary_readback",x=>x.proof_executions=1],
 ["readback_two_downloads","full_binary_readback",x=>x.original_artifact_downloads=2]
 ];
 const negative=cases.map(([label,role,mutate])=>{
  const x=clone(base),j=JSON.parse(x.evidence[role].full_text);mutate(j);
  const s=JSON.stringify(j,null,2)+"\n";x.evidence[role]={identity:identityOf(s),full_text:s};x.evidence_pins[role]=identityOf(s);
  let rejected=false,error="";try{check(x,identityOf);}catch(e){rejected=true;error=String(e.message);}
  if(!rejected)throw Error("Accepted synthetic semantic mutation "+label);
  return{label,role,rejected,error};
 });
 return{schema:"B581_CARRY_FACTOR_SYNTHETIC_NEGATIVES_V1",negative,negative_count:negative.length,all_rejected:negative.every(x=>x.rejected),native_processes:0,network_calls:0,qualification:"These are static metadata fixtures, not original receipts or execution authority."};
}