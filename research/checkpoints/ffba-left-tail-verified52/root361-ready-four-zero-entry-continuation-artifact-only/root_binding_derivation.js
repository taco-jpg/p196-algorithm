function deriveReady4Binding(target,contract,m,manifestIdentity,providers,dynamic){
 const source=target.source_identity;
 const dependency=target.imports.filter(x=>x.startsWith("P196.")).map(module=>{const p=providers.get(module); if(!p)throw Error("Missing copied provider "+module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};});
 const path=m.global_continuation_entry_prefix+"/"+source.git_blob+".json";
 const p=m.zero_entry_continuation_policy;
 return {
 schema:p.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",
 repository:m.repository,branch:m.branch,run_id:dynamic.run_id,run_attempt:1,head:dynamic.head,workflow_id:dynamic.workflow_id,workflow_path:m.workflow_path,job_id:dynamic.job_id,job_name:m.workflow_job_name,
 owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:manifestIdentity,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:target.module,source,ordered_audits:target.exact_ordered_audit_names,verification_scope:target.verification_scope,proof_claim:target.proof_claim,
 max_original_compiler_entries:1,probe_artifact:dynamic.probe_artifact,initial_context_artifact:dynamic.initial_context_artifact,direct_project_dependency_plan:dependency,
 fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path,
 maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:p.original_run_id,run_attempt:1,head:p.original_head,job_id:p.original_job_id,binding_path:contract.original_global_path,binding_identity:contract.original_binding_identity,binding_commit:contract.original_binding_commit,binding_schema:p.original_binding_schema,summary_record:contract.original_summary_record,evidence:p.pins,original_native_entries:0,status:"UNENTERED_BLOCKED"},recursive_continuation:false,original_global_entry_path:contract.original_global_path,continuation_entry_path:path};
}
