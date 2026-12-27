"use strict";
function checkSixBinding(I,H,R){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>R.stable(a)===R.stable(b);
 const a=JSON.parse(I.contract_before),b=JSON.parse(I.contract_after),r=JSON.parse(I.readiness_before),s=JSON.parse(I.readiness_after),scope=JSON.parse(I.scope);
 ck("actual_core_identity",/^[0-9a-f]{40}$/.test(I.core.sha)&&I.core.parents.length===1&&I.core.parents[0].sha===r.data_snapshot);
 ck("only_two_contract_fields",eq({...b,reviewed_commit:null,source_identity_binding_pending:true},a)&&a.reviewed_commit===null&&a.source_identity_binding_pending===true&&b.reviewed_commit===I.core.sha&&b.source_identity_binding_pending===false);
 ck("only_two_readiness_fields",eq({...s,source_commit:null,source_identity_binding_pending:true},r)&&r.source_commit===null&&r.source_identity_binding_pending===true&&s.source_commit===I.core.sha&&s.source_identity_binding_pending===false);
 ck("scope_still_inactive",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("fixed6_full6_18_94",scope.new_module_count===6&&scope.new_endpoint_count===6&&scope.new_native_stages===18&&scope.old_module_count===94&&b.old_module_count===94);
 ck("exact_target_descriptor",H(R.stable(scope.targets)).sha256===I.descriptor&&b.target_descriptor_sha256===I.descriptor);
 ck("24_roles_unchanged",Object.keys(b.roles).length===24&&eq(a.roles,b.roles));
 for(const[role,name]of Object.entries(I.roles)){const p=b.roles[role],q=I.core_file_pins[name];ck("core_role:"+role,!!p&&!!q&&p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===q.git_blob&&p.path.endsWith("/"+name));}
 ck("no_runtime_or_scope_delta",I.delta.program_source_changes===0&&I.delta.source_audit_changes===0&&I.delta.cache_changes===0&&I.delta.scope_changes===0&&I.delta.role_identity_changes===0);
 ck("documentary_changes_excluded_from_executable_list",I.delta.frames.every(f=>!I.executable_files.includes(f.path)));
 ck("core_full_readback",I.core_read_summary.complete_text_reads===159&&I.core_read_summary.cache_count===180&&I.core_read_summary.graft_count===111);
 ck("current_whole_reproduction",I.returned_reproduction.checks_passed===509&&I.returned_reproduction.checks_failed===0&&I.returned_reproduction.generated_files===56);
 ck("control_approvals_still_pending",b.current_approval===false&&s.current_root_control===null&&s.current_independent_control===null&&s.activation_base===null);
 ck("runtime_mode_still_pending",s.extra3_runtime_restoration_performed===false&&s.extra3_intake_performed_by_preparer===false&&s.extra3_production_intake_performed===true);
 ck("same_fixed_schema_allowlist_contract",b.required_literals.source_review_schemas_exact===true&&b.required_literals.base91_restoration_preserved===true&&b.required_literals.received_git3_ready===true);
 return{schema:"p196-six-current-core-binding-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reviewed_commit:I.core.sha,program_changes:0,source_audit_changes:0,python_executions:0,lean_executions:0,original_requests:0,opaque_payload_reads:0,ref_mutations:0};
}
