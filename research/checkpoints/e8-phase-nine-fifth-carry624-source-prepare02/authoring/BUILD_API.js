function buildFifthSource02ControlAPI(c,H,G,U){
 const a=U.functions(c.baseline_driver.text),b=U.functions(c.driver.text);
 if(a.length!==42||b.length!==42)throw Error("42 full functions");
 const funcs=a.map((before,i)=>{
  const after=b[i];if(before.name!==after.name||before.header!==after.header)throw Error("Unchanged function signature "+before.name);
  return {name:before.name,signature_unchanged:true,whole_unchanged:before.text===after.text,before,after};
 });
 const changed=funcs.filter(x=>!x.whole_unchanged).map(x=>x.name);
 if(!U.eq(changed,["common","validate_primitive_plan"]))throw Error("Narrow current function scope");
 const contracts=JSON.parse(JSON.stringify(c.baseline_api.contracts));
 delete contracts.source_packet_four_key_qualification;
 contracts.source_packet_current_shape={keys:["git_blob","sha256","bytes"],separate_source_path:c.ids.source_path,source:c.source.pin,
   historical_four_key_packet:c.failed_packet.pin,historical_packet_unchanged:true};
 contracts.source_review={source_review:c.review.pin,source_checks:c.review_checks.pin,source_custody:c.review_custody.pin};
 contracts.source_review_scope={own_declarations:8,private_helpers:6,public_endpoints:2,accepted_dependencies:104,pending:0,inherited_aliases:14,new_aliases:0,unchanged_public_types:2,source_inverse_regions:10};
 contracts.legacy_complete104_schema="e8-sixth03-actual-carry624-complete104-v1; inherited container and per_target labels retained byte-exactly; current Fifth closure is recomputed from all complete records.";
 contracts.observed_failed_source={source:c.failed_source.pin,saved_raw:c.saved_failure.pin,strict_log:c.strict_log.pin,strict_exit_code:1,new_accepted_modules:0,review_cannot_infer_execution_success:true};
 contracts.current_source_status={source:c.source.pin,compiled:false,accepted:false,preparation_is_first_source02:true,old_source01_first_ref_is_not_retriggered:true};
 return {schema:"p196.e8-fifth-source02-preparation-control-api.v1",status:"EXACT_EXECUTED_SOURCE01_DERIVATIVE_SOURCE02_UNINVOKED",
 fixed_parent:{commit:c.ids.parent,tree:c.ids.parent_tree},current:{driver:c.driver.pin,workflow:c.workflow.pin,outer:c.outer.pin,descriptor:c.descriptor.pin,proof_plan_template:c.proof_plan.pin,static_inputs:c.static.pin},
 baseline:{head:c.ids.baseline_commit,tree:c.ids.baseline_tree,run_id:c.ids.baseline_run,job_id:c.ids.baseline_job,attempt:1,conclusion:"SUCCESS",driver:c.baseline_driver.pin,workflow:c.baseline_workflow.pin,outer:c.baseline_outer.pin,authority:c.baseline_authority.pin},
 all_function_signatures_unchanged:true,whole_unchanged_function_count:40,changed_function_count:2,functions:funcs,
 span_qualification:"Every span includes its complete top-level definition through the next top-level definition; the final main span also retains the identical module entrypoint and trailing whitespace.",
 contracts,changed_function_review:[{name:"common",scope:"One exact fresh nested-checkout literal."},{name:"validate_primitive_plan",scope:"Exact corrected-source packet/API/inverse and independent peer schema binding; all accepted-input and generic restoration guards are preserved."}],
 target_source:c.source.pin,target_types:c.source_api.json.public_types,input_union:false,pending_providers:0,
 actual_source_commit:null,actual_source_tree:null,actual_source_bundle:null,actual_source_plan:null,actual_source_freeze:null,native_result:null,
 actions:{compiler:0,checker:0,accepted_proof_replay:0,original_requests:0,opaque_reads:0,local_commit_reads:0,ref_writes:0,runtime_calls:0}};
}
