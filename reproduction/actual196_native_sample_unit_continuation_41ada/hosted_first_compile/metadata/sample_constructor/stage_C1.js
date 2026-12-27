function(S,F,H,make) {
 const {clone,need,check,json,rename,derive}=make(S,F,H),C=S.constants,N=S.counts,old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]),src=F.manifest.source;
 need(S.completed_stages.at(-1)==="B1_LOCATOR_PROVENANCE_SCOPE_CORRECTED","Stage C1 input");S.constructor_data_invocations++;
 S.harness_pin=derive("compile_source/harness/compile_new_module.py",[...S.naming_pairs,[F.mapping["accepted_imports.json"].sha256,S.accepted_pin.sha256,1],[F.mapping["compile_source/harness/execution_inputs.json"].sha256,S.inputs_pin.sha256,1],["!=111","!="+N.protected_paths,2]],{tag:"compile_harness"});
 const contract=JSON.parse(rename(JSON.stringify(old("compile_source/first_compile_contract.json"))));
 Object.assign(contract,{schema:"p196-native-sample-unit-continuation-new-compile-contract-v1",status:"FROZEN_REVIEWED_SAMPLE_UNIT_CONTINUATION_SOURCE_ALL_IMPORTS_FULL",source_boundary_commit:C.source_commit,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,source_review_sha256:S.api_pin.sha256,source_review_status:"PASS_NATIVE_SAMPLE_UNIT_CONTINUATION_SOURCE_API",source_Root_API_adoption_sha256:S.Root_API_pin.sha256,accepted_import_receipt_sha256:S.accepted_pin.sha256,harness_sha256:S.harness_pin.sha256,execution_inputs_sha256:S.inputs_pin.sha256,inventory_sha256:S.inventory_pin.sha256,endpoint_plan_sha256:S.endpoint_pin.sha256,requirements_sha256:S.requirements_pin.sha256,protected_paths:N.protected_paths,prospective_compile_protection_entries:N.compile_protections,endpoint_count:3,endpoints:S.endpoints,subsequent_fresh_imported_endpoint_count:3});
 S.contract=contract;S.contract_pin=json("compile_source/first_compile_contract.json",contract);
 S.installer_pin=derive("install_new_source.py",[
 ["PASS_NATIVE_FINITE_TRACE_LABEL_SOURCE_API_REVIEW","PASS_NATIVE_SAMPLE_UNIT_CONTINUATION_SOURCE_API",1],
 ["FROZEN_REVIEWED_FINITE_TRACE_LABEL_SOURCE_ALL_IMPORTS_FULL",contract.status,1],
 ...S.naming_pairs,[F.mapping["compile_source/first_compile_contract.json"].sha256,S.contract_pin.sha256,1],[src.sha256,S.source_pin.sha256,1],
 ["889c3003bc3da224aec6933136e1485c6e22f0f5",C.source_commit,1],["==111","=="+N.protected_paths,1]],{tag:"installer"});
 const oldIndex=old("checkout_payload_index.json");
 S.restorer_pin=derive("restore_inputs.py",[...S.naming_pairs,
 [F.mapping["requirements.json"].sha256,S.requirements_pin.sha256,2],[F.mapping["checkout_payload_index.json"].sha256,S.index_pin.sha256,1],
 ["CHECKOUT_INDEX_BYTES = "+F.mapping["checkout_payload_index.json"].bytes,"CHECKOUT_INDEX_BYTES = "+S.index_pin.bytes,1],
 [oldIndex.git_tree,S.index.git_tree,1],["== 79","== "+N.checkout_payloads,2],["== 9421917","== "+N.checkout_bytes,1],
 ["int('111')","int('"+N.protected_paths+"')",2],["int('109')","int('"+N.distinct_payloads+"')",1]],{tag:"restorer"});
 const oldNames="['checked_trace_label_agreement', 'checked_labeled_cache_trace']",newNames="["+S.endpoints.map(x=>"'"+x.split(".").pop()+"'").join(", ")+"]";
 S.official_wrapper_pin=derive("official/run_same_object.py",[
 ["audit two endpoints","audit three endpoints",1],...S.naming_pairs,[src.sha256,S.source_pin.sha256,1],
 ["SOURCE_BYTES = 6464","SOURCE_BYTES = "+S.source_pin.bytes,1],
 ["endpoint['endpoint_count'] == 2","endpoint['endpoint_count'] == 3",1],
 ["review['endpoint_count'] == 2","review['endpoint_count'] == 3",1],[oldNames,newNames,2],
 ["== 111","== "+N.protected_paths,1],["== 112","== "+N.compile_protections,1],
 ["All 111 original inputs","All "+N.protected_paths+" original inputs",1],
 ["== 134","== "+N.official_protections,2],["Exact 111 prior","Exact "+N.protected_paths+" prior",1],
 ["fresh_endpoint_audits=2","fresh_endpoint_audits=3",1],["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 3",1]],{tag:"official_wrapper"});
 S.official_helper_pin=clone(F.mapping["official/replay_owned_module.py"]);
 const wAfter="            "+C.root+"/"+C.runtime+"/prepared_source\n";
 S.workflow_pin=derive("workflow.yml.draft",[...S.naming_pairs,["/source_0001","/source_preparation",2],[wAfter,wAfter+"            "+C.root+"/"+C.runtime+"/reviewed_input\n",1]],{tag:"workflow"});
 S.producer_pin=derive("print_retained_diagnostics.py",S.naming_pairs,{tag:"diagnostic_producer"});
 S.decoder_pin=derive("owned_decoder/decode_owned_original.js",S.naming_pairs,{tag:"owned_decoder"});
 const shape=old("expected_official_protection_shape.json");shape.schema="p196-native-sample-unit-expected-original-verification-protection-shape-v1";shape.original_fixed_files=clone(S.execution_inputs.protected_files);shape.newly_bound_paths=JSON.parse(rename(JSON.stringify(shape.newly_bound_paths)));shape.original_fixed_count=N.protected_paths;shape.newly_bound_count=shape.newly_bound_paths.length;shape.expected_complete_count=N.protected_paths+shape.newly_bound_count;
 S.shape_pin=json("expected_official_protection_shape.json",shape);
 check("new_official_shape_has_117_plus_23",shape.original_fixed_count===117&&shape.newly_bound_count===23&&shape.expected_complete_count===140&&new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(x=>x.path)).size===140,{counts:N,shape:S.shape_pin});
 check("new_official_two_stage_execution_preserved",S.bodies[S.official_wrapper_pin.git_blob].includes("len(steps) == 2")&&S.bodies[S.official_wrapper_pin.git_blob].includes("fresh_endpoint_audits=3"),{kernel_stages:1,fresh_imported_audit_stages:1,endpoints:3});
 S.completed_stages.push("C1_EXACT_OPERATION_SOURCE_DERIVATIVES");return S;
}