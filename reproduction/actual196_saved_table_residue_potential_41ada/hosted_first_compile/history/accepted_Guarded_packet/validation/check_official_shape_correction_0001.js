function checkGuardedShapeDelta(input) {
 const {before,after,partial}=input,checks=[];
 const eq=(id,actual,expected)=>checks.push({id,actual,expected,pass:JSON.stringify(actual)===JSON.stringify(expected)});
 const oldShape=JSON.parse(before.raw["expected_official_protection_shape.json"]),newShape=after.official_shape;
 eq("exact_four_changed_row_positions",newShape.original_fixed_files.map((r,i)=>JSON.stringify(r)===JSON.stringify(oldShape.original_fixed_files[i])?null:i).filter(x=>x!==null),after.delta.rows.map(x=>x.index));
 for(const e of after.delta.rows){const r=before.requirements.destinations.find(x=>x.path===e.path);eq("current_requirement_pin."+e.index,{bytes:newShape.original_fixed_files[e.index].bytes,sha256:newShape.original_fixed_files[e.index].sha256},{bytes:r.bytes,sha256:r.sha256});eq("preserved_path."+e.index,newShape.original_fixed_files[e.index].path,e.before.path);}
 const back=JSON.parse(JSON.stringify(newShape));for(const e of after.delta.rows)back.original_fixed_files[e.index]=e.before;
 eq("shape_exact_inverse_without_other_edit",back,oldShape);
 eq("shape_two_fixed_lists_now_agree",newShape.original_fixed_files,newShape.original_fixed_paths);
 const oldPlan=JSON.parse(JSON.stringify(before.plan)),newPlan=JSON.parse(JSON.stringify(after.plan));
 delete oldPlan.expected_official_protection_shape_sha256;delete newPlan.expected_official_protection_shape_sha256;
 eq("plan_only_shape_digest_changed",newPlan,oldPlan);
 eq("plan_current_shape_pin",after.plan.expected_official_protection_shape_sha256,after.files["expected_official_protection_shape.json"].sha256);
 eq("coordinator_single_literal_forward",after.raw["run_first_compile.py"],before.raw["run_first_compile.py"].replace(after.program_edit.before_text,after.program_edit.after_text));
 eq("coordinator_single_literal_inverse",after.raw["run_first_compile.py"].replace(after.program_edit.after_text,after.program_edit.before_text),before.raw["run_first_compile.py"]);
 const dn=JSON.parse(before.raw["metadata/named_dispatch_fields.json"]),an=JSON.parse(after.raw["metadata/named_dispatch_fields.json"]);eq("dispatch_source_digest",an.source_sha256,after.files["run_first_compile.py"].sha256);
 an.source_sha256=dn.source_sha256;eq("named_dispatch_other_fields_exact",an,dn);
 for(const p of ["plan.json","run_first_compile.py"]){const b=after.dispatch_contract.bindings.find(x=>x.path===p);eq("dispatch_current_identity."+p,b.identity,{bytes:after.files[p].bytes,sha256:after.files[p].sha256,git_blob:after.files[p].git_blob});}
 const db=JSON.parse(JSON.stringify(after.dispatch_contract));for(const b of db.bindings)if(["plan.json","run_first_compile.py"].includes(b.path))b.identity=before.dispatch_contract.bindings.find(x=>x.path===b.path).identity;
 eq("other_dispatch_fields_exact",db,before.dispatch_contract);
 const ds=JSON.parse(after.raw["derivations/summary.json"]);eq("cumulative_operations",ds.operation_count,88);eq("cumulative_substitutions",ds.substitution_count,147);eq("unchanged_program_count",ds.program_count,10);
 eq("current_program_edit_count",after.program_edit.count,1);
 eq("unchanged_operational_payloads",["requirements.json","compile_source/harness/execution_inputs.json","compile_source/GuardedHornSeparation0001.lean.txt","official/run_same_object.py","official/replay_owned_module.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","restore_inputs.py","require_actual_dependencies.py","install_new_source.py","workflow.yml.draft","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"].every(p=>after.files[p].git_blob===before.files[p].git_blob),true);
 eq("prior_current_paths_preserved",Object.entries(before.files).every(([p,r])=>after.files[p].git_blob===r.git_blob||after.files["history/official_shape_correction_0001/"+p]?.git_blob===r.git_blob),true);
 eq("Root_partial_subject",partial.reviewed_commit,after.delta.parent_commit);
 eq("Root_227_retained_without_replay",after.delta.retained_Root_comparisons.exact_derivative_passes,227);
 eq("Root_599_retained_without_replay",after.delta.retained_Root_comparisons.current_data_passes,599);
 eq("all_prior_comparisons_unreplayed",after.delta.retained_Root_comparisons.replayed,0);
 eq("execution_stays_inert",[after.delta.compiler_calls,after.delta.decoder_calls,after.delta.original_calls,after.delta.ref_mutations],[0,0,0,0]);
 return {schema:"p196-guarded-horn-shape-delta-comparisons-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,prior_Root_checks_replayed:0,prior_author_checks_replayed:0,subject_calls:0,source_only:true};
}
return {checkGuardedShapeDelta};