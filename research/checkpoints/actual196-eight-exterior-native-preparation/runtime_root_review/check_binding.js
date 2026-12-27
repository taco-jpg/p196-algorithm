function reviewBinding(I){
const C=[],ck=(id,p)=>C.push({id,pass:!!p}),s=x=>JSON.stringify(x),expected=JSON.parse(s(I.core_contract));expected.reviewed_commit=I.core.sha;expected.source_identity_binding_pending=false;
ck("binding.actual_parent",I.actual.sha==="4feea76327f96aba3cf84ff822fdecc2e372300f"&&s(I.actual.parents.map(p=>p.sha))===s([I.core.sha]));
ck("binding.contract_only_actual_core",s(I.contract)===s(expected));
const mods=I.delta.filter(d=>d.before),adds=I.delta.filter(d=>!d.before);
ck("binding.exact2plus8",I.delta.length===10&&mods.length===2&&adds.length===8&&s(mods.map(x=>x.path).sort())===s([I.prefix+"/CONTROL_REVIEW_CONTRACT.json",I.prefix+"/READINESS.json"].sort())&&adds.every(x=>x.path.startsWith(I.prefix+"/runtime_namespace_revision/")));
ck("binding.readiness_source",I.readiness.source_commit===I.core.sha&&I.readiness.source_identity_binding_pending===false&&I.readiness.full_endpoints===8&&I.readiness.new_native_stages===24&&I.readiness.providers===93);
ck("binding.actual_partial",s(I.readiness.actual_preceding_nine_result)===s(I.contract.actual_preceding_nine_result)&&I.readiness.retirement_commit===I.retirement.sha);
ck("binding.inactive",I.readiness.activation_base===null&&I.readiness.current_root_control===null&&I.readiness.current_independent_control===null&&I.readiness.accepted_nine_result===null&&I.readiness.ref_mutations===0);
ck("binding.manifest_source",I.manifest.source_core===I.core.sha&&I.manifest.source_tree===I.core.tree.sha&&I.manifest.actual_receiving===I.receiving.sha&&I.manifest.actual_retirement===I.retirement.sha);
ck("binding.no_runtime_or_source_delta",I.manifest.source_audit_changes===0&&I.manifest.runtime_changes_at_binding===0&&I.manifest.scope_status==="PREPARED_INACTIVE"&&I.manifest.current_files.length===162&&I.manifest.self_excluded===true);
return {checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C};}
