function validateParentBinding(I,H) {
 const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=(name,pass)=>records.push({name,pass:!!pass});
 c("own_source.byte_identity",eq(H.identity(I.source),I.original_source_identity));
 c("parent_source.reviewed_identity",eq(H.identity(I.parent_source),I.parent_source_identity)&&I.parent_source_identity.bytes===22119);
 const inv=I.inventory,old=I.original_inventory,p=inv.pending_modules[0],api=I.parent_API,prior=I.preliminary;
 c("closure.counts",inv.accepted_import_module_count===31&&inv.pending_import_module_count===1&&inv.all_import_module_count===32&&inv.target_closure_module_count===33);
 c("closure.direct_parent",eq(inv.direct_p196_imports,["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture"]));
 c("closure.rows",inv.modules.length===31&&old.modules.length===31&&I.parent_inventory.modules.length===31);
 for(let n=0;n<31;n++) {
  c("closure.original_row."+n,eq(inv.modules[n],old.modules[n]));
  c("closure.repaired_parent_row."+n,eq(inv.modules[n],I.parent_inventory.modules[n]));
 }
 c("parent.exact_identity",p.source_commit===I.parent_commit&&p.source_sha256===I.parent_source_identity.sha256&&p.source_bytes===22119&&p.source_git_blob===I.parent_source_identity.git_blob);
 c("parent.same_definition_and_statement_API",api.unchanged_definition_count===26&&api.unchanged_theorem_statement_count===20&&api.public_statement_bytes_unchanged===true&&api.public_proof_bodies_unchanged===true);
 for(const[k,v]of Object.entries(I.required_parent_API_fields))c("parent_API."+k,eq(api[k],v));
 c("parent.API_identity",p.source_API_review.commit===I.parent_API_commit&&p.source_API_review.sha256===I.parent_API_identity.sha256);
 c("parent.pending_full",p.pending===true&&p.acceptance_required==="GENUINE_ORIGINAL_FULL_KERNEL_ACCEPTANCE"&&p.full_acceptance===null&&p.object_sha256===null&&p.object_bytes===null&&p.object_git_blob===null&&p.compile_receipt===null&&p.official_receipt===null);
 c("parent.failure_preserved",p.original_failure_custody==="6e7035395102a90f7079499e920bedf7dcc1fc52"&&I.rebinding.original_parent_failure.intake_closed===true&&I.rebinding.original_parent_failure.accepted_object===null);
 c("preliminary.exact_source",prior.source_sha256===I.original_source_identity.sha256&&prior.source_bytes===6763&&prior.endpoint_count===4);
 c("preliminary.expected_parent",prior.corrected_parent_source_commit===I.parent_commit&&prior.corrected_parent_source_sha256===p.source_sha256&&prior.corrected_parent_source_API_adoption===I.parent_API_commit);
 c("preliminary.status_not_upgraded",prior.status==="SOURCE_SEMANTICS_REVIEWED_AUTHOR_READBACK_AND_CORRECTED_PARENT_BINDING_PENDING"&&I.rebinding.preliminary_semantics_review.status===prior.status);
 c("preliminary.no_replay",I.rebinding.root_preliminary_semantics_checks_reexecuted===false&&I.rebinding.original_author_source_checks_reexecuted===false);
 c("proof_API.current_parent",eq(I.proof_API.parent,p));
 c("record.current_parent",I.source_record.lookup_source_commit===I.parent_commit&&I.source_record.lookup_source_sha256===p.source_sha256&&I.source_record.lookup_source_bytes===22119);
 c("record.unchanged_proof",I.source_record.pool_transport_source_unchanged===true&&I.rebinding.source_text_changed===false&&I.rebinding.proof_body_changes===0&&I.rebinding.endpoint_statement_changes===0);
 c("record.honest_parent_change",I.source_record.lookup_source_unchanged===false&&I.source_record.lookup_source_exact_reviewed_repair===true);
 c("endpoint.statements_unchanged",eq(H.identity(I.endpoint_statements),I.original_endpoint_statements));
 c("endpoint.ordered_scope",eq(I.endpoint_plan.endpoints,prior.endpoints)&&I.endpoint_plan.endpoint_count===4&&I.endpoint_plan.lookup_full_acceptance_pending===true);
 c("future.target_uncompiled",inv.target_compiled===false&&inv.actual_object===null&&inv.actual_compile_receipt===null&&inv.actual_official_receipt===null&&inv.full_kernel_acceptance===false);
 c("future.no_execution",I.source_record.target_compiled===false&&I.source_record.execution_authorized===false&&I.source_record.compiler_calls===0&&I.source_record.proof_calls===0&&I.source_record.original_intake_calls===0);
 const failures=records.filter(r=>!r.pass);
 return {schema:"p196-native-lookup-pool-transport-repaired-parent-metadata-checks-v1",status:failures.length?"FAIL_METADATA_BINDING":"PASS_METADATA_ONLY_PARENT_REBINDING",check_count:records.length,failed_checks:failures.length,all_checks_pass:failures.length===0,records,original_91_source_checks_reexecuted:false,root_73_semantics_checks_reexecuted:false,source_evaluations:0,proof_calls:0,compiler_calls:0,original_calls:0};
}
