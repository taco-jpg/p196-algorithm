function(S,F,H,make) {
 const {clone,need,check,json,rename,derive}=make(S,F,H),C=S.constants,N=S.counts;
 const old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]),sourcePin=F.source_pin;
 need(S.completed_stages.at(-1)==="B_GENUINE_SAMPLE_UNIT_FULL_AND_ADDITIVE_RESTORATION","Exact actual direct FULL must precede operation finalization");
 need(S.pending_full===null&&S.fulls.length===1&&N.imports===39&&N.closure===40,"Completed direct dependency and exact current closure");
 S.constructor_data_invocations++;
 S.harness_pin=derive("compile_source/harness/compile_new_module.py",[
  ...S.naming_pairs,["FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_39_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",1],
  ["!=39","!=40",1],["!=38","!=39",2],["!=117","!="+N.protected_paths,2],
  [F.mapping["accepted_imports.json"].sha256,S.accepted_pin.sha256,1],
  [F.mapping["compile_source/harness/execution_inputs.json"].sha256,S.inputs_pin.sha256,1]
 ],{tag:"compile_harness"});
 const contract=JSON.parse(rename(JSON.stringify(old("compile_source/first_compile_contract.json"))));
 delete contract.source_Root_API_adoption_sha256;
 Object.assign(contract,{schema:"p196-native-sample-facts-certificate-new-compile-contract-v1",status:"FROZEN_REVIEWED_SAMPLE_FACTS_CERTIFICATE_SOURCE_ALL_IMPORTS_FULL",
  accepted_dependencies:39,required_dependencies:39,pending_full_dependencies:0,target_closure:40,direct_full_acceptance_pending:false,
  source_boundary_commit:C.source_commit,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,
  source_review_sha256:S.api_pin.sha256,source_review_status:"PASS_NATIVE_SAMPLE_FACTS_CERTIFICATE_SOURCE_API",
  source_Root_API_review_sha256:S.Root_API_pin.sha256,single_independent_Root_source_review:true,
  accepted_import_receipt_sha256:S.accepted_pin.sha256,harness_sha256:S.harness_pin.sha256,
  execution_inputs_sha256:S.inputs_pin.sha256,inventory_sha256:S.inventory_pin.sha256,
  endpoint_plan_sha256:S.endpoint_pin.sha256,requirements_sha256:S.requirements_pin.sha256,
  protected_paths:N.protected_paths,prospective_compile_protection_entries:N.compile_protections,
  endpoint_count:2,endpoints:S.endpoints,subsequent_fresh_imported_endpoint_count:2,
  native_sample_unit_full_acceptance_sha256:S.fulls[0].sha256});
 S.contract=contract;S.contract_pin=json("compile_source/first_compile_contract.json",contract);
 S.installer_pin=derive("install_new_source.py",[
  ...S.naming_pairs,[F.mapping["compile_source/first_compile_contract.json"].sha256,S.contract_pin.sha256,1],
  [sourcePin.sha256,S.source_pin.sha256,1],[F.manifest.source_commit||"3ca2d2cdc471e069bdf6bbb81b9b468cc0498c10",C.source_commit,1],
  ["==117","=="+N.protected_paths,1]
 ],{tag:"installer"});
 const oldIndex=old("checkout_payload_index.json");
 S.restorer_pin=derive("restore_inputs.py",[
  ...S.naming_pairs,[F.mapping["requirements.json"].sha256,S.requirements_pin.sha256,2],
  [F.mapping["checkout_payload_index.json"].sha256,S.index_pin.sha256,1],
  ["CHECKOUT_INDEX_BYTES = "+F.mapping["checkout_payload_index.json"].bytes,"CHECKOUT_INDEX_BYTES = "+S.index_pin.bytes,1],
  [oldIndex.git_tree,S.index.git_tree,1],["== 85","== "+N.checkout_payloads,2],
  ["== 9512217","== "+N.checkout_bytes,1],["int('117')","int('"+N.protected_paths+"')",2],
  ["int('115')","int('"+N.distinct_payloads+"')",1],
  ["requirements['target_closure'] == 39","requirements['target_closure'] == 40",1],
  ["requirements['accepted_dependencies'] == 38","requirements['accepted_dependencies'] == 39",1],
  ["requirements['required_dependencies'] == 38","requirements['required_dependencies'] == 39",1]
 ],{tag:"restorer"});
 const oldNames="['checked_sample_call_exact', 'checked_sample_preserves_same_assignment', 'checked_sample_trace_preserves_same_assignment']";
 const newNames="["+S.endpoints.map(x=>"'"+x.split(".").pop()+"'").join(", ")+"]";
 S.official_wrapper_pin=derive("official/run_same_object.py",[
  ["audit three endpoints","audit two endpoints",1],...S.naming_pairs,[sourcePin.sha256,S.source_pin.sha256,1],
  ["SOURCE_BYTES = 14346","SOURCE_BYTES = "+S.source_pin.bytes,1],
  ["endpoint['endpoint_count'] == 3","endpoint['endpoint_count'] == 2",1],
  ["review['endpoint_count'] == 3","review['endpoint_count'] == 2",1],
  [oldNames,newNames,2],["== 39","== 40"],["== 38","== 39"],
  ["== 117","== "+N.protected_paths,1],["== 118","== "+N.compile_protections,1],
  ["All 117 original inputs","All "+N.protected_paths+" original inputs",1],
  ["== 140","== "+N.official_protections,2],["Exact 117 prior","Exact "+N.protected_paths+" prior",1],
  ["fresh_endpoint_audits=3","fresh_endpoint_audits=2",1],["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 2",1]
 ],{tag:"official_wrapper"});
 S.official_helper_pin=clone(F.mapping["official/replay_owned_module.py"]);
 const shape=old("expected_official_protection_shape.json");
 shape.schema="p196-native-sample-facts-expected-original-verification-protection-shape-v1";
 shape.original_fixed_files=clone(S.execution_inputs.protected_files);
 shape.newly_bound_paths=JSON.parse(rename(JSON.stringify(shape.newly_bound_paths)));
 shape.original_fixed_count=N.protected_paths;shape.newly_bound_count=shape.newly_bound_paths.length;
 shape.expected_complete_count=N.protected_paths+shape.newly_bound_count;
 S.shape_pin=json("expected_official_protection_shape.json",shape);
 check("new_official_shape_is_derived_prior_plus_exact_23",shape.newly_bound_count===23&&shape.expected_complete_count===N.official_protections&&new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(x=>x.path)).size===N.official_protections,{counts:N,shape:S.shape_pin});
 check("new_official_same_object_two_stage_execution_preserved",S.bodies[S.official_wrapper_pin.git_blob].includes("len(steps) == 2")&&S.bodies[S.official_wrapper_pin.git_blob].includes("fresh_endpoint_audits=2"),{kernel_stages:1,fresh_imported_audit_stages:1,endpoints:2});
 S.completed_stages.push("C1_EXACT_CURRENT_OPERATION_SOURCE_DERIVATIVES");return S;
}