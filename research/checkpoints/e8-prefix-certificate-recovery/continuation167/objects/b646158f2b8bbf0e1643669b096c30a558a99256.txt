function deriveHeadsMetadata(I, textPin) {
 const clone=x=>JSON.parse(JSON.stringify(x)), C=I.config, P=I.pins, old=I.baseline_plan, BO=I.baseline_outer;
 const target=clone(I.descriptor.targets[0]), module=C.target;
 const targetFields=Object.keys(old.modules[module]);
 const targetBinding=Object.fromEntries(targetFields.map(k=>[k,target[k]]));
 const controls=clone(BO.staging.source_control_bindings.slice(0,6));
 controls.push({role:"current_seam625_input_and_future_result_intake",path:old.intake_path,control_path:C.controls+"/fixed_input/intake_after_scalar_moving622_v1.py",sha256:P.current_validator.sha256,bytes:P.current_validator.bytes});
 controls.push({role:"unchanged_historical_after622_c458",path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py",control_path:C.controls+"/fixed_input/intake_after_scalar_moving622_c458_history.py",sha256:P.historical_c458.sha256,bytes:P.historical_c458.bytes});
 controls.push({role:"unchanged_prior_df79_provider",path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_df79_history.py",control_path:C.controls+"/fixed_input/intake_after_scalar_moving622_df79_history.py",sha256:P.historical_df79.sha256,bytes:P.historical_df79.bytes});
 const rows=[
 ["heads_source","source/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.lean","current_source"],
 ["source_packet","history/CURRENT_SOURCE_PACKET.json","current_source_packet"],
 ["source_api","specification/CURRENT_SOURCE_API.json","current_source_API"],
 ["source_dependencies","dependencies/SOURCE_DEPENDENCIES.json","current_source_dependencies"],
 ["source_review","reviews/CURRENT_SOURCE_GENUINE.json","current_genuine"],
 ["source_review_checks","reviews/CURRENT_SOURCE_CHECKS.json","source_genuine_checks"],
 ["source_author_manifest","reviews/SOURCE_AUTHOR_MANIFEST.json","source_author_manifest"],
 ["source_author_custody","reviews/SOURCE_AUTHOR_CUSTODY.json","source_author_custody"],
 ["source_inverse","history/EXACT_SOURCE_INVERSE.json","source_inverse"],
 ["historical_source_descriptor","history/HISTORICAL_SOURCE_DESCRIPTOR.json","current_target_descriptor"],
 ["root_admission","reviews/ACTUAL_SEAM625_ROOT_ADMISSION.json","actual_seam625_admission"],
 ["seam_root","reviews/SEAM_NATIVE_ACCEPTANCE.json","seam_native_root"],
 ["complete102_binding","dependencies/CURRENT_REQUIRED102.json","required102"],
 ["parent624_authority","dependencies/ORIGINAL_LEFT624_MODULES.json","parent624_map"],
 ["input_bindings","component/CURRENT_INPUT_CONTRACT.json","input_contract"],
 ["closed_source_descriptor","specification/HEADS_TARGET_DESCRIPTOR.json","runtime_descriptor"]];
 const references=Object.fromEntries(rows.map(([key,path,pkey])=>[key,{path,...P[pkey]}]));
 const copies=rows.slice(1).map(([key,path,pkey])=>({bundle_path:path,path:C.evidence_prefix+"/"+path.replaceAll("/","__"),sha256:P[pkey].sha256,bytes:P[pkey].bytes}));
 const actual=[["source_pins.json","actual_plan"],["intake_receipt.json","actual_receipt"],["modules.json","actual_map"]].map(([filename,key])=>({filename,path:C.evidence_prefix+"/actual_input__"+filename,sha256:P[key].sha256,bytes:P[key].bytes}));
 const scope=clone(old.scope);Object.assign(scope,{reused_pairs:625,proof_modules:1,printed_endpoints:3,endpoint_counts:[3],accepted_dependency_count:102,per_source_dependency_counts:{[module]:102},same_cohort_imports:[],accepted_Seam_dependency_count:1,requires_accepted_Seam:true,actual_seam625_bound:true});delete scope.actual_left624_bound;
 const plan=clone(old);
 Object.assign(plan,{branch:C.local_branch,target_order:[module],modules:{[module]:targetBinding},native_input:I.accepted,intake_sha256:P.current_validator.sha256,
  required_result_intake:{path:old.intake_path,sha256:P.current_validator.sha256,bytes:P.current_validator.bytes},
  target_counts:{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:3,restored_endpoints:0,new_endpoints:3},scope,
  actual_intake_control:{status:I.actual_receipt.status,pairs:625,intake_source_sha256:P.current_validator.sha256,source_plan_sha256:P.actual_plan.sha256,intake_receipt_sha256:P.actual_receipt.sha256,modules_sha256:P.actual_map.sha256,compiler_calls:0,checker_calls:0,graph_queries:0}});
 plan.evidence=old.evidence.slice(0,465).concat([...copies,...actual].map(({path,sha256,bytes})=>({path,sha256,bytes})));
 plan.support_files=old.support_files.slice(0,21).concat(controls.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 plan.source_restoration_policy.reused_input_pairs=625;delete plan.source_restoration_policy.distinct_LEFT624_only;
 plan.source_restoration_policy.distinct_Seam625_only=true;plan.source_restoration_policy.accepted_Seam_never_target=true;
 const oldStage=old.seam_heads_left624_staging;delete plan.seam_heads_left624_staging;
 plan.heads_source02_seam625_staging={status:"SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_SEAM625_BOUND",original_source_commit:oldStage.original_source_commit,original_source_tree:oldStage.original_source_tree,original_source_plan_sha256:oldStage.original_source_plan_sha256,
 accepted_dependency_modules_sha256:P.actual_map.sha256,accepted_dependency_count:102,accepted_dependency_names:Object.keys(I.required.records).sort(),original_dependency_count:100,accepted_crop_count:0,accepted_LEFT_count:1,accepted_Seam_count:1,
 actual_metadata:actual,pending_external_source_dependencies:[],same_cohort_imports:[],endpoint_counts:[3],source_control_installations:controls,all102_required_imports_must_equal_actual_restored_map:true,no_accepted_proof_repetition:true,all_public_types_preserved:true,current_source_review:references.source_review,current_source_API:references.source_api,actual_input_admission:references.root_admission};
 const planText=JSON.stringify(plan,null,2)+"\n", planPin=textPin(planText);
 const bundle=rows.map(([role,path,key])=>({role,path:C.checkpoint+"/bundle/"+path,pin:P[key],key}));
 bundle.push({role:"proof_plan",path:C.checkpoint+"/bundle/proof_plan.json",pin:planPin,key:"proof_plan"});
 const bundleBindings=bundle.map(({path,pin})=>({path:path.slice(C.checkpoint.length+1),sha256:pin.sha256,bytes:pin.bytes}));
 const staticFiles={schema:"e8-heads-source02-seam625-hosted-static-input-files-v1",status:"EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED",input_checkpoint_prefix:C.checkpoint,bundle_file_count:bundleBindings.length,bundle_bytes:bundleBindings.reduce((a,r)=>a+r.bytes,0),bundle_files:bundleBindings,maintenance_files:clone(I.baseline_static.maintenance_files),helper_invocations:0,proof_invocations:0};
 const staticText=JSON.stringify(staticFiles,null,2)+"\n",staticPin=textPin(staticText);
 const staging={input_checkpoint_prefix:C.checkpoint,static_inputs:{path:C.controls+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes},source_branch:C.local_branch,source_plan_path:C.source_plan_path,proof_plan:{path:C.checkpoint+"/bundle/proof_plan.json",sha256:planPin.sha256,bytes:planPin.bytes},evidence_copies:copies,actual_metadata:actual,required_project_dependency_count:102,required_project_dependency_names:Object.keys(I.required.records).sort(),accepted_parent_module:BO.staging.accepted_parent_module,accepted_parent_source_sha256:BO.staging.accepted_parent_source_sha256,accepted_LEFT_module:BO.staging.accepted_LEFT_module,accepted_LEFT_input_only:true,accepted_Seam_module:I.admission.actual.added_module,accepted_Seam_input_only:true,context_only_Crop_module:BO.staging.context_only_Crop_module,target_count:1,printed_endpoints:3,original_bundle_members:17,fresh_data_write_count:20,fresh_write_count:29,original_intake_main_invocations:0,tools_tree:BO.staging.tools_tree,maintenance_tests:BO.staging.maintenance_tests,source_modules:[module],target_order:[module],endpoint_counts:[3],same_cohort_imports:[],same_batch_predecessors_require_successful_strict_gates:true,per_source_project_dependency_counts:{[module]:102},source_control_bindings:controls,native_result_intake:plan.required_result_intake,...references};
 if(bundle.length!==17||copies.length!==15||controls.length!==9||plan.evidence.length!==483||plan.support_files.length!==30)throw Error("exact metadata scope");
 return {plan,planText,planPin,staticFiles,staticText,staticPin,bundle,bundleBindings,staging,controls,targetBinding,scope};
}
