function validateOriginalPad14(files, H) {
 const checks=[];
 function check(name, pass){checks.push({name,pass:Boolean(pass)});if(!pass)throw new Error(name);}
 const source=files["RootEightPhaseThirtyFourNineDescent.lean"];
 const result=JSON.parse(files["original_verification/original_result.json"]);
 const receipt=JSON.parse(files["original_verification/receipt.json"]);
 const peer=JSON.parse(files["original_verification/root_peer.json"]);
 const registry=JSON.parse(files["theorem_registry.json"]);
 const priorCore=JSON.parse(files["context/accepted553_core.json"]);
 check("exact_current_source",H.sha256(source)==="7aeae36a37c7e0be561f2371cbcfdc0a435c0f6a16738507777b2154d22e64ef");
 check("same_original_source",files["original_verification/source.lean"]===source);
 check("receipt_full_hash",H.sha256(files["original_verification/receipt.json"])===result.receipt_sha256);
 check("source_pin",receipt.source_sha256===result.source_sha256 && result.source_sha256===H.sha256(source));
 check("same_object_string_pin",receipt.olean_sha256===result.object_sha256);
 check("original_pass_flags",receipt.passed===true && receipt.source_unchanged===true && receipt.axiom_audit_passed===true);
 check("two_original_steps",receipt.steps.length===2 && receipt.steps[0].name==="compile" && receipt.steps[1].name==="official_kernel_replay");
 for(const step of receipt.steps){
  check("step_exit0:"+step.name,step.exit_code===0);
  check("step_log:"+step.name,H.sha256(files["original_verification/"+step.name+".log"])===step.log_sha256);
 }
 check("actual_execution_context559",result.accepted_context.count===559);
 check("accepted_dependency_compiles_zero",result.accepted_context.accepted_compilations===0);
 check("accepted_dependency_replays_zero",result.accepted_context.accepted_replays===0);
 check("no_separate_imported_audit_claim",result.separate_imported_audit_claimed===false);
 check("four_actual_audits",Object.keys(receipt.axioms).length===4);
 for(const endpoint of registry.endpoints){
  const axioms=receipt.axioms[endpoint.name];
  check("actual_audit:"+endpoint.name,Array.isArray(axioms));
  check("allowed_axioms:"+endpoint.name,axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));
  const shortName=endpoint.name.split(".").pop();
  check("peer_complete_header:"+shortName,peer.all_four_complete_headers[shortName]===endpoint.header+" by");
 }
 check("root_peer_complete",peer.complete_source_read===true && peer.unchanged_three_original_headers===true);
 check("root_peer_same_source",peer.source_sha256===result.source_sha256);
 check("root_peer_context559",peer.accepted_context===559);
 for(const tuple of peer.accepted_api_bindings){
  check("root_peer_exact_accepted_tuple:"+tuple.module,JSON.stringify(tuple)===JSON.stringify(priorCore.pairs.find(row=>row.module===tuple.module)));
 }
 check("historical_source_pending_retained",JSON.parse(files["manifest.json"]).status==="SOURCE_COMPLETE_NATIVE_PENDING");
 check("historical_peer_pending_retained",peer.status==="PASS_FULL_SOURCE_MATHEMATICS_AND_API_NATIVE_PENDING");
 check("unexecuted24d_history",H.sha256(files["history/unexecuted_24d9_induction.lean.txt"])===peer.unexecuted_induction_draft_sha256);
 return {schema:"p196-pad14-original-record-validation/v1",status:"PASS_EXACT_ORIGINAL_SOURCE_RECEIPT_LOGS_AND_PEER",execution_context:"CLOUD_V8_TEXT_AND_HASH_ONLY",checks_count:checks.length,checks,new_compiler_calls:0,new_checker_calls:0,object_byte_reads:0,accepted_proof_replays:0,accepted_ledger_extension_claimed:false};
}
