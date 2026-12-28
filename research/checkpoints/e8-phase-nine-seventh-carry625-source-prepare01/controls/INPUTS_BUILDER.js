(async function buildInputs(){
 const P="seventh_carry625_source_prepare01_",save=eval("("+load(P+"save_function")+")"),G=eval(load("RootRecoveryGitUtilitiesSource"));
 const cfg=load(P+"configuration"),api=load(P+"source_api"),old=load(P+"baseline_target_descriptor"),src=load(P+"source_pin"),required=load(P+"required105_names");
 const target={module:cfg.module,path:cfg.source_path,...src,imports:api.imports,endpoints:api.public_endpoints.map(x=>x.name),print_order:api.public_endpoints.map(x=>x.name.split(".").at(-1)),namespace:api.namespace,classification:"NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",definition_only:false,options:api.options,new_mathematical_credit:true,object_path:"lib/"+cfg.module.replaceAll(".","/")+".olean",actual_acceptance:false,required_project_dependency_names:required,required_project_dependency_count:105,pending_same_cohort:[],
 intended_types:api.public_endpoints.map(x=>({endpoint:x.name,name:x.name.split(".").at(-1),source_header:x.header+" :=",statement:x.header,statement_pin:x.header_pin,start_utf16:x.start_utf16,type_end_utf16:x.type_end_utf16}))};
 const scope={target_count:1,endpoint_count:2,endpoint_counts:[2],same_cohort_imports:[],union_dependency_count:105,original_dependency_count:102,accepted_tail_count:1,accepted_carry_count:1,accepted_sixth_count:1,pending_external_source_dependencies:[],all_original_hypotheses_preserved:true,accepted_tail_is_not_target:true,accepted_carry_is_not_target:true,accepted_sixth_is_not_target:true};
 const descriptor={schema:"e8-phase-nine-seventh-carry625-closed-source-descriptor-v1",status:"EXACT_SOURCE_AND_GENUINE_REVIEW_CLOSED_UNCOMPILED",target_order:[cfg.module],targets:[target],scope,source_packet:load(P+"source_packet_pin"),source_api:load(P+"source_api_pin"),source_dependencies:load(P+"source_dependencies_pin"),current_source_review:load(P+"source_genuine_pin"),current_source_checks:load(P+"source_genuine_checks_pin"),source_author_custody:load(P+"source_author_custody_pin"),root_admission:load(P+"actual625_admission_pin"),complete105:load(P+"current_required105_pin"),historical_runtime_obligation_resolved_by:load(P+"actual625_admission_pin"),source_peer_final_custody_locator:null,source_peer_final_custody_qualification:"Not retained in the root recovery cache; exact full independent report and all 2156 check records are selected. No invented custody pin.",actual_source_freeze:null,native_result:null};
 await save("target_descriptor",JSON.stringify(descriptor,null,2)+"\n");
 const specs=[
 ["source","source/"+cfg.module.replaceAll(".","/")+".lean","new source"],
 ["source_packet","history/SEVENTH_SOURCE_PACKET.json","historical exact source packet"],
 ["source_api","history/SEVENTH_SOURCE_API.json","complete exact source API"],
 ["source_dependencies","history/SEVENTH_SOURCE_DEPENDENCIES.json","historical exact logical dependency document"],
 ["source_genuine","reviews/SEVENTH_SOURCE_PEER.json","complete genuine source review"],
 ["source_genuine_checks","reviews/SEVENTH_SOURCE_CHECKS.json","complete genuine source checks"],
 ["source_author_custody","reviews/SEVENTH_AUTHOR_CUSTODY.json","historical complete author custody"],
 ["actual625_admission","reviews/SIXTH_CARRY625_ROOT_ADMISSION.json","current actual625 admission"],
 ["Carry624_admission","reviews/CARRY624_ROOT_ADMISSION.json","unchanged parent624 authority"],
 ["Sixth_root_proof","reviews/SIXTH_ROOT_PROOF_ACCEPTANCE.json","accepted Sixth source/object authority"],
 ["Carry_root_proof","reviews/CARRY_ROOT_PROOF_ACCEPTANCE.json","accepted Carry source/object authority"],
 ["Tail_root_proof","reviews/TAIL_ROOT_PROOF_ACCEPTANCE.json","accepted Tail source/object authority"],
 ["current_required105","dependencies/COMPLETE_ACCEPTED105.json","complete105 prerequisite records"],
 ["current_input_bindings","component/CURRENT_INPUT_BINDINGS.json","actual625 and transport bindings"],
 ["target_descriptor","specification/SEVENTH_TARGET_DESCRIPTOR.json","current exact descriptor"]
 ];
 const rows=specs.map(([key,path,role])=>({key,path:"bundle/"+path,role,...load(P+key+"_pin")}));
 store(P+"bundle_rows_without_plan",rows);
 store(P+"descriptor_scope",scope);
 return {descriptor:load(P+"target_descriptor_pin"),bundle_without_plan_count:rows.length};
})
