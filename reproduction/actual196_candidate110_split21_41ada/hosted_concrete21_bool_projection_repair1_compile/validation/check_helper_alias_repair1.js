function checkConcreteHelperAliasRepair(s,i,H) {
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(id,a,b)=>checks.push({id,pass:same(a,b),actual:a,expected:b});
 const ids=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const parent=Object.fromEntries(i.manifest.files.map(r=>[r.path,r]));
 const unexpected=[];for(const [p,row]of Object.entries(parent))if(!s.changed.includes(p)&&!same(ids(s.files[p]),ids(row)))unexpected.push(p);
 eq("parent.unchanged_file_identities",unexpected,[]);
 for(const p of s.changed)eq("parent.preserved_changed."+p,ids(s.files[s.history+p]),ids(parent[p]));
 eq("math.same_source",ids(s.files["compile_source/Candidate110Concrete21Checkpoint.lean.txt"]),ids(i.failure.source));
 eq("failure.parent",i.failure.actual.parent,i.donorCommit);eq("failure.phase",i.failure.phase,"EXACT_INPUT_RESTORATION");eq("failure.compiler",i.failure.compile_helper_invocations,0);eq("failure.official",i.failure.official_helper_invocations,0);eq("failure.new_target_attempts",i.failure.new_target_compile_attempts,0);eq("failure.object",i.failure.object,null);eq("failure.closed",i.failure.original_and_decoder_closed,true);eq("failure.original",i.failure.original_requests,1);eq("failure.decoder",i.failure.decoder_invocations,1);eq("failure.archive",i.failure.archive_requests,0);
 eq("repair.helper_aliases",s.repair.helper_aliases.length,2);eq("repair.no_added_restoration",s.repair.new_restoration_paths,0);eq("repair.no_Lean_edits",s.repair.new_Lean_edits,0);
 for(const row of s.repair.helper_aliases){eq("helper.alias."+row.path,ids(s.files[row.path]),ids(s.files[row.root_copy.path]));eq("helper.exact_required_path."+row.path,i.restorer.includes("self.package / '"+row.path+"'"),true);eq("helper.required_digest."+row.path,i.restorer.includes(row.sha256),true);eq("helper.regular_mode."+row.path,s.files[row.path].mode,"100644");}
 const retained=["accepted_imports.json","accepted_dependency_projection.json","requirements.json","checkout_payload_index.json","checkout_transport_contract.json","compile_source/harness/execution_inputs.json","compile_source/harness/import_inventory.json","compile_source/harness/endpoint_plan.json","compile_source/first_compile_contract.json","expected_official_protection_shape.json","restore_inputs.py","require_actual_dependencies.py","install_new_source.py","compile_source/harness/compile_new_module.py","official/run_same_object.py","official/replay_owned_module.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js"];
 eq("unchanged_core_identity_set",retained.every(p=>same(ids(s.files[p]),ids(parent[p]))),true);
 for(const k of ["module","source_sha256","source_bytes","source_git_blob","accepted_dependencies","required_dependencies","target_closure","physical_import_paths","protected_paths","distinct_payloads","prospective_compile_protection_entries","prospective_official_protection_entries","checkout_payload_count","checkout_payload_bytes","checkout_maximum_payload_bytes","checkout_payload_tree","first_timeout_seconds","official_timeout_per_step","address_space_limit_bytes","lean_threads","stack_kib","warning_as_error","endpoints","required_review_status","required_compile_status","required_decoder_status","status"])eq("retained.plan."+k,s.plan[k],s.oldPlan[k]);
 for(const k of ["branch","workflow_path"]){eq("current.decoder."+k,s.contract[k],s.plan[k]);eq("current.intake."+k,s.intake[k],s.plan[k]);eq("current.dispatch."+k,s.dispatch[k],s.plan[k]);}
 eq("workflow.branch_present",s.raw["workflow.yml.draft"].includes("branches: ["+s.newBranch+"]"),true);
 eq("workflow.prior_branch_absent",s.raw["workflow.yml.draft"].includes(s.oldPlan.branch),false);
 eq("workflow.package_preserved",s.raw["workflow.yml.draft"].includes("PACKAGE: "+s.oldPlan.package),true);
 eq("workflow.permissions_read_only",s.raw["workflow.yml.draft"].includes("permissions:\n  contents: read\n  actions: read\n"),true);
 eq("coordinator.only_plan_pin_change",s.journals.find(x=>x.path==="run_first_compile.py").operation_count,1);
 eq("coordinator.plan_literal",s.raw["run_first_compile.py"].includes("PLAN_SHA = '"+s.files["plan.json"].sha256+"'"),true);
 eq("coordinator.fresh_root_guard",s.raw["run_first_compile.py"].includes("need(not ROOT.exists() and not ROOT.is_symlink() and not STAGING.exists(),"),true);
 eq("coordinator.all_manifest_files_checked",s.raw["run_first_compile.py"].includes("checked(package / safe_relative(row['path']), row['sha256'], row['bytes'])"),true);
 eq("plan.workflow_identity",s.plan.workflow_sha256,s.files["workflow.yml.draft"].sha256);eq("plan.decoder_contract_identity",s.plan.owned_decoder_contract_sha256,s.files["owned_decoder/binding_contract.json"].sha256);
 eq("current.named_source",s.named.source,{path:"run_first_compile.py",...ids(s.files["run_first_compile.py"])});
 eq("current.dispatch_count",s.dispatch.bindings.length,27);eq("current.named_dispatch",s.named.bindings,s.dispatch.bindings);
 for(const row of s.dispatch.bindings)if(row.identity)eq("dispatch."+row.field,row.identity,ids(s.files[row.path]));
 eq("new.program_derivative_count",s.journals.length,2);eq("new.program_operations",s.journals.reduce((n,x)=>n+x.operation_count,0),5);eq("new.program_substitutions",s.journals.reduce((n,x)=>n+x.substitutions,0),6);
 eq("new.derivations_already_exact",s.journals.every(x=>x.forward_exact&&x.inverse_exact),true);
 eq("new.future_tuple_null",["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"].every(k=>s.plan[k]===null),true);
 eq("new.unchanged_decoder_body",s.files["owned_decoder/decode_owned_original.js"].git_blob,"c2bab00191890d788c5a4eddd0639e258f292016");
 eq("new.protocol_preserved",s.contract.protocol,JSON.parse(i.old["owned_decoder/binding_contract.json"]).protocol);
 return {schema:"p196-concrete21-helper-alias1-new-binding-checks-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:"Only the two newly supplied helper aliases, distinct branch/workflow binding, immediate plan propagation and closed current failure. Prior source/operations/decoder validators are retained without replay.",source_invocations:0,original_calls:0,decoder_calls:0,compiler_calls:0,proof_calls:0,old_validator_replays:0};
}