function checkReviewContracts(I,R,reports,H,L) {
 const out={};
 for(const role of ["consumer","provider"]){
  const Q=reports[role],cfg=I.configuration[role],src=I.external_files[role+"_origin_source"],aud=I.external_files[role+"_origin_audit"],T=L.inspectTypes(src.content,aud.content),fq=cfg.module+"."+cfg.endpoint,checks=[];
  const check=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  check("schema",Q.schema==="p196-independent-source-api-review-v1");
  check("status",Q.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("reviewed_actual_source_origin",Q.reviewed_commit===cfg.origin);
  check("module",Q.module===cfg.module);
  check("one_endpoint",eq(Q.endpoints,[fq]));
  check("one_full_imported_type",Q.explicit_imported_types===1);
  check("source_origin_path",Q.source.commit===cfg.origin&&Q.source.path===src.path);
  check("audit_origin_path",Q.audit.commit===cfg.origin&&Q.audit.path===aud.path);
  check("source_three_way_pin",pin(Q.source,H(src.content)));
  check("audit_three_way_pin",pin(Q.audit,H(aud.content)));
  check("source_git_alias",Q.source.git_blob_sha1===Q.source.git_blob);
  check("audit_git_alias",Q.audit.git_blob_sha1===Q.audit.git_blob);
  for(const [name,value]of [["full_public_types",T.publics[0].raw_type.trim()],["full_expanded_types",T.examples[0].raw_type.trim()],["raw_public_types",T.publics[0].raw_type],["raw_expanded_types",T.examples[0].raw_type]])check(name,eq(Object.keys(Q[name]),[fq])&&Q[name][fq]===value);
  check("literal_full_type_flag",Q.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check("literal_raw_type_flag",Q.raw_public_and_audit_byte_identical===true);
  check("full_raw_bytes",Q.public_type_bytes[fq].raw===H(T.publics[0].raw_type).bytes);
  check("full_trimmed_bytes",Q.public_type_bytes[fq].trimmed===H(T.publics[0].raw_type.trim()).bytes);
  check("caller_order",eq(Q.argument_order[fq],cfg.callers));
  check("caller_count",Q.explicit_argument_counts[fq]===cfg.callers.length);
  const imports=[...src.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  check("direct_imports",eq(Q.direct_imports,imports));
  check("import_alias",eq(Q.imports,imports));
  check("source_full_read",Q.source_read_completely===true);
  check("audit_full_read",Q.audit_read_completely===true);
  check("static_pass_count",Q.checks_passed===R[role].checks_passed&&Q.checks_passed>0);
  check("zero_failed_checks",Q.checks_failed===0&&R[role].checks_failed===0);
  check("all_checks_exact",eq(Q.checks,R[role].checks)&&Q.checks.every(x=>x.pass));
  check("no_blockers",eq(Q.blockers,[]));
  check("no_current_source_change_requested",eq(Q.source_corrections_requested,[]));
  check("native_pending",Q.native_acceptance===false);
  check("no_lean_parse_claim",Q.lean_parse_verified===false);
  check("no_invented_axiom_output",Q.observed_native_axioms===null);
  check("allowed_axiom_names",eq(Q.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
  check("source_axiom_name",eq(Q.source_axiom_commands,[fq]));
  check("audit_axiom_name",eq(Q.audit_axiom_commands,[fq]));
  check("reviewer_identity",Q.reviewer===I.contribution_record.reviewer);
  check("author_role",Q.source_author===(role==="consumer"?I.contribution_record.consumer_source_author:I.contribution_record.provider_source_author));
  check("independence_qualified",Q.independence_disclosure.includes("no independent-discovery claim"));
  check("full_findings_count",Q.mathematical_findings_count===Q.mathematical_findings.length&&Q.mathematical_findings_count>0);
  check("unique_findings_ids",new Set(Q.mathematical_findings.map(x=>x.id)).size===Q.mathematical_findings.length);
  check("author_reproduction_exact",Q.author_static_results.exact_returned_text_reproduction===true&&Q.author_static_results.checks_failed===0&&Q.author_static_results.current_count===(role==="consumer"?22:73));
  check("old_lost_draft_not_counted",Q.author_static_results.prior_R126_69_draft.includes("Unpublished"));
  check("actual_author_final",Q.reviewed_author_packet.final===I.author_final);

  check("64_complete_input_versions",Q.full_read_inputs.complete_versions===64&&Q.full_read_inputs.current_files.length===38&&Q.full_read_inputs.external_files.length===19&&Q.full_read_inputs.historical_files.length===7);
  check("accepted_foundation_source",pin(Q.foundation_bindings.source,I.external_files.foundation));
  check("accepted_saved_receipt",pin(Q.foundation_bindings.saved_acceptance,I.external_files.foundation_acceptance));
  check("no_object_payload_read",Q.foundation_bindings.object_payload_read===false);
  check("provider_receiving_origin_not_fictional_pair",Q.publication_qualification.provider_standalone_pair===null&&Q.publication_qualification.provider_receiving_is_actual===true);
  check("failed_plan_attribution_preserved",eq(Q.publication_qualification.failed_provider_standalone_plans.raw_response_held_for,["R134"])&&eq(Q.publication_qualification.failed_provider_standalone_plans.separately_attributed_without_local_raw,["R126","Root95"]));
  check("current_native_scope_unchanged",Q.selected_in_current_native_scope===false&&Q.dependency_integration.current_thirteen_changed===false);
  check("operations_all_zero",eq(Q.operations,I.operation_limits)&&Object.values(Q.operations).every(x=>x===0));
  check("P196_undecided",Q.original196_status==="UNDECIDED");
  if(role==="consumer"){
   check("full_type_reconstruction_attached",Q.public_field_bindings.full_reconstruction===R.public_transport.full_reconstruction);
   check("all_71_field_transports",Q.public_field_bindings.field_transports.length===71&&Q.public_field_bindings.field_transports.every(x=>x.matched));
   check("four_current_public_providers_bound",eq(Object.keys(Q.direct_public_provider_bindings),["off_diagonal","ten_seventeen_four","ten_eight_thirteen","width_five"]));
   check("exact_historical_row_correction",Q.resolved_source_corrections.length===1&&Q.resolved_source_corrections[0].source_occurrences===2&&Q.resolved_source_corrections[0].audit_occurrences===2&&Q.resolved_source_corrections[0].complete_proof_bodies_unchanged===true);
  }else{
   check("four_accepted_public_suppliers",Q.direct_public_provider_bindings.length===4&&Q.direct_public_provider_bindings.every(x=>x.proof_body_copied===false));
   check("audit_async_qualification_explicit",Q.dependency_integration.audit_async_qualification.includes("-DElab.async=false"));
   check("no_new_object_dependency",Q.dependency_integration.new_provider_object_dependencies===0);
   check("no_provider_source_correction",eq(Q.resolved_source_corrections,[]));
  }
  out[role]={checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
 }
 return out;
}
