function(S,D,make,H) {
 const {clone,need,check,raw,json}=make(S,D,H),C=S.constants;
 const oldPlan=JSON.parse(D.bodies[D.mapping["plan.json"].git_blob]),oldReq=JSON.parse(D.bodies[D.mapping["requirements.json"].git_blob]);
 const clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),relative=C.root+"/"+C.runtime;
 const physical=(module,extension)=>C.root+"/anchored_successor_normalization/native/lean/"+module.replaceAll(".","/")+extension;
 const sample=S.modules.find(x=>x.module===S.direct[1]);need(!!sample,"Exact accepted SampleUnit import row");
 const rows=[];
 const add=(destination,pin,role,status="KNOWN_IMMUTABLE_IDENTITY_PENDING_FINAL_PACKET")=>rows.push({destination,role,status,pin:pin?clean(pin):null});
 add(physical(S.direct[0],".lean"),S.pending_full.source,"Seeded source","STRICT_COMPILE_ACCEPTED_FULL_PENDING");
 add(physical(S.direct[0],".olean"),{bytes:132912,sha256:"07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26",git_blob:"b5e739155d9f77e4d0353ac473d5f9007f773880"},"Seeded object","STRICT_COMPILE_ACCEPTED_FULL_PENDING");
 add(physical(S.direct[1],".lean"),{bytes:sample.source_bytes,sha256:sample.source_sha256,git_blob:sample.source_git_blob},"SampleUnit source","GENUINE_ROOT_FULL");
 add(physical(S.direct[1],".olean"),{bytes:sample.object_bytes,sha256:sample.object_sha256,git_blob:sample.object_git_blob},"SampleUnit object","GENUINE_ROOT_FULL");
 add(relative+"/accepted_dependencies/seeded_full_acceptance.json",null,"Seeded genuine Root FULL","MISSING_GENUINE_FULL_BODY");
 add(relative+"/accepted_dependencies/sample_unit_full_acceptance.json",S.available_direct_FULL,"SampleUnit genuine Root FULL","GENUINE_ROOT_FULL");
 add(relative+"/accepted_dependencies/import_inventory.json",null,"Current 42-import inventory","PENDING_GENUINE_SEEDED_FULL");
 add(relative+"/accepted_dependencies/endpoint_plan.json",S.endpoint_pin,"Current three endpoints");
 add(relative+"/accepted_dependencies/Root_source_API_adoption.json",S.Root_API_pin,"Current Root source/API");
 add(relative+"/accepted_imports.json",null,"Current 84-path accepted-import receipt","PENDING_GENUINE_SEEDED_FULL");
 add(relative+"/reviewed_input/NativeSeededLearnerTrace.lean.txt",S.source_pin,"Current exact target source","SOURCE_API_ACCEPTED_UNCOMPILED");
 add(relative+"/source_api_review.json",S.api_pin,"Current exact source/API peer","SOURCE_API_ACCEPTED_UNCOMPILED");
 const oldPaths=new Set(oldReq.destinations.map(x=>x.path)),newPaths=rows.map(x=>x.destination);
 check("new_mixed_restoration_addition_layout_no_collision",new Set(newPaths).size===12&&newPaths.every(x=>!oldPaths.has(x)),
   {inherited_paths:oldReq.destinations.length,prospective_new_paths:12,prospective_total_paths:oldReq.destinations.length+12,genuine_Seeded_FULL_still_pending:true});
 const oldKeys=new Set(Object.keys(oldReq.contents)),knownNew=new Map();
 for(const row of rows)if(row.pin&&!oldKeys.has(row.pin.sha256)){
   const previous=knownNew.get(row.pin.sha256);need(!previous||JSON.stringify(previous)===JSON.stringify(row.pin),"Consistent known layout alias");knownNew.set(row.pin.sha256,row.pin);
 }
 const pending=rows.filter(x=>!x.pin).map(x=>x.destination);
 const layout={schema:"p196-mixed-seeded-inert-restoration-addition-layout-v1",status:"PREPARATION_ONLY_WITH_UNBOUND_FULL_AND_DEPENDENT_METADATA",donor_commit:C.donor_commit,
   inherited_requirements:D.mapping["requirements.json"],inherited_paths:oldReq.destinations.length,inherited_contents:Object.keys(oldReq.contents).length,
   additions:rows,prospective_total_paths:oldReq.destinations.length+rows.length,known_new_content_identities:[...knownNew.values()],known_distinct_contents_before_pending:Object.keys(oldReq.contents).length+knownNew.size,
   pending_destination_identities:pending,final_distinct_payload_count:null,final_checkout_payload_count:null,final_checkout_payload_bytes:null,final_checkout_tree:null,
   all_old_destinations_and_locators_will_remain_exact:true,accepted_import_count_now:41,prospective_import_count:42,target_closure:43,
   current_Seeded_genuine_FULL:null,active_requirements:null,execution_authorized:false,subject_calls:0,preparation_complete:false};
 S.pending_restoration_layout_pin=json("metadata/mixed_seeded_pending_restoration_layout.json",layout);
 const plan=clone(oldPlan);
 const rename=x=>typeof x==="string"?S.naming_pairs.reduce((r,[a,b])=>r.split(a).join(b),x):Array.isArray(x)?x.map(rename):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rename(v)])):x;
 for(const key of ["schema","dispatch_schema","compiler_command"])plan[key]=rename(plan[key]);
 Object.assign(plan,{
   status:"INERT_PREPARATION_41_FULL_ONE_PENDING_NO_DISPATCH",package:C.prefix,branch:C.branch,workflow_path:C.workflow,module:C.module,module_count:1,endpoint_count:3,endpoints:S.endpoints,
   source_sha256:S.source_pin.sha256,source_git_blob:S.source_pin.git_blob,source_bytes:S.source_pin.bytes,compile_preparation_commit:C.source_commit,parent_source_prefix:C.source_prefix,parent_source_files:8,parent_source_inventory_sha256:S.parent_inventory_pin.sha256,
   accepted_dependencies:41,required_dependencies:42,pending_full_dependencies:1,target_closure:43,physical_import_paths:84,prospective_imports:42,
   protected_paths:null,prospective_compile_protection_entries:null,prospective_official_protection_entries:null,distinct_payloads:null,
   inherited_protected_paths:123,inherited_payload_locators:120,inherited_checkout_payloads:90,checkout_payload_count:null,checkout_payload_bytes:null,checkout_payload_tree:null,checkout_maximum_payload_bytes:null,
   source_api_review_pending:false,source_api_review_commit:C.source_API_commit,source_api_review_sha256:S.api_pin.sha256,source_preparation_review_sha256:S.api_pin.sha256,
   required_review_status:C.required_ops_status,required_compile_status:C.required_compile_status,required_decoder_status:C.required_decoder_status,
   planned_fresh_endpoint_count:3,restorer_sha256:null,installer_sha256:null,requirements_sha256:null,harness_sha256:null,execution_inputs_sha256:null,
   workflow_sha256:S.mapping["workflow.yml.draft"].sha256,dependency_guard_sha256:null,compile_contract_sha256:null,endpoint_plan_sha256:S.endpoint_pin.sha256,inventory_sha256:null,accepted_import_receipt_sha256:null,
   checkout_payload_index_sha256:null,checkout_transport_contract_sha256:null,restoration_additions_sha256:null,official_wrapper_sha256:null,
   stdout_producer_sha256:S.mapping["print_retained_diagnostics.py"].sha256,owned_decoder_source_sha256:S.mapping["owned_decoder/decode_owned_original.js"].sha256,owned_decoder_contract_sha256:null,
   compile_source_files:null,fresh_imported_audit_query:"import "+C.module+"\n"+S.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n",
   donor_operations:{commit:C.donor_commit,tree:C.donor_tree,prefix:C.donor_prefix,current_donor_target_full_acceptance_inferred:false},
   expected_official_protection_shape_sha256:null,direct_full_acceptance_pending:true,
   source_API_Root_adoption:{commit:C.Root_API_commit,tree:C.Root_API_tree,record:clean(S.Root_API_pin)},
   source_Root_API_adoption_sha256:S.Root_API_pin.sha256,dependency_union_sha256:S.prospective_inventory_pin.sha256,
   seeded_full_acceptance_sha256:null,sample_unit_full_acceptance_sha256:S.available_direct_FULL.sha256,
   historical_dependency_union_source_commit:C.source_commit,current_source_repair:"three_qualified_Closed_binders",
   operations_derivation_parent:{commit:C.donor_commit,tree:C.donor_tree,prefix:C.donor_prefix},
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_log:null,actual_archive:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,
   actual_imported_axiom_receipt:null,actual_full_acceptance:null,independent_hosted_review:null,independent_decoder_review:null,actual_predecode_binding:null,
   source_only:true,execution_authorized:false,preparation_complete:false,active_dispatch:null,current_source_comparisons_replayed:0,current_source_only:true,
   source_only_revision:"CURRENT_MIXED_INERT_TEMPLATE_PENDING_GENUINE_SEEDED_FULL",P196:"UNRESOLVED"
 });
 plan.historical_donor_direct_FULL_fields={...(plan.historical_donor_direct_FULL_fields||{}),constructor_full_acceptance_sha256:oldPlan.constructor_full_acceptance_sha256,finite_trace_full_acceptance_sha256:oldPlan.finite_trace_full_acceptance_sha256};
 delete plan.constructor_full_acceptance_sha256;delete plan.finite_trace_full_acceptance_sha256;
 plan.historical_donor_previous_failed_execution=oldPlan.previous_failed_execution;delete plan.previous_failed_execution;
 S.pending_plan_pin=json("templates/plan.json",plan);
 const programs=[S.pending_coordinator_pin,S.pending_wrapper_pin,S.pending_guard_pin];
 const fields=[...new Set(programs.flatMap(p=>[...S.bodies[p.git_blob].matchAll(/plan\[['"]([^'"]+)['"]\]/g)].map(m=>m[1])))].sort();
 const coverage=fields.map(field=>({field,present:Object.prototype.hasOwnProperty.call(plan,field),resolved:plan[field]!==null,value:plan[field]}));
 check("new_mixed_inert_plan_all_current_consumer_fields_declared",coverage.every(x=>x.present)&&plan.status.startsWith("INERT_")&&plan.direct_full_acceptance_pending===true&&plan.seeded_full_acceptance_sha256===null,
   {current_literal_fields:fields.length,unresolved_current_fields:coverage.filter(x=>!x.resolved).map(x=>x.field),plan:S.pending_plan_pin,not_dispatchable:true});
 S.pending_consumer_coverage_pin=json("metadata/mixed_seeded_pending_plan_consumer_fields.json",{schema:"p196-mixed-seeded-current-inert-plan-consumer-fields-v1",plan:S.pending_plan_pin,programs,fields:coverage,source_only:true,all_subject_calls:0,execution_authorized:false});
 S.completed_stages.push("E_INERT_CURRENT_PLAN_AND_EXACT_PROSPECTIVE_RESTORATION_LAYOUT");
 return S;
}