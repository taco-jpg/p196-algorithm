function deriveSeventhOuter(beforeText,C,R,K,G){
 const o=JSON.parse(beforeText), old=JSON.parse(beforeText),clone=x=>JSON.parse(JSON.stringify(x));
 o.schema="e8-hosted-native-fixed-carry625-phase-nine-seventh-wrapper-plan-v1";
 o.branch=C.branch;o.workflow_path=C.workflow;o.cohort_id=C.cohort_id;
 o.wrapper={path:C.ci+"/run_native.py",sha256:K.wrapper.sha256,bytes:K.wrapper.bytes};
 o.helpers.content_transport={path:C.ci+"/restore_sixth_carry625.py",sha256:K.transport.sha256,bytes:K.transport.bytes};
 o.helpers.delta_parts_reconstruction={path:C.ci+"/reassemble_sixth_carry625.py",sha256:K.assembler.sha256,bytes:K.assembler.bytes};
 o.helpers.packer={path:C.ci+"/pack_native.py",sha256:K.packer.sha256,bytes:K.packer.bytes};
 o.accepted_input=clone(C.accepted_input);
 o.intake_transport.delta_archive={path:C.input_archive.path,sha256:C.input_archive.sha256,bytes:C.input_archive.bytes};
 o.intake_transport.delta_manifest_sha256=C.input_archive_manifest_sha256;
 o.intake_transport.delta_parts_manifest={path:C.input_parts_dir+"/PARTS.json",sha256:C.parts_manifest.sha256,bytes:C.parts_manifest.bytes};
 o.intake_transport.original_delta_pack_receipt={path:C.input_original_prefix+"/original_output/packed/PACK_RECEIPT.json",sha256:C.pack_receipt.sha256,bytes:C.pack_receipt.bytes};
 Object.assign(o.proof,{accepted_input_pairs:625,intake_sha256:C.current_validator.sha256,plan_bytes:C.source_plan.bytes,plan_path:C.source_plan_path,plan_sha256:C.source_plan.sha256,
 source_bundle:{path:C.ci+"/assets/phase_nine_seventh_carry625_source.bundle",sha256:C.bundle.sha256,bytes:C.bundle.bytes},source_commit:C.source_commit,source_tree:C.source_tree,target_order:clone(C.target_order),target_count:1,endpoint_count:2,endpoint_counts:[2]});
 const aliases=[
 {path:o.proof.source_bundle.path,pin:{git_blob:C.bundle.git_blob,sha256:C.bundle.sha256,bytes:C.bundle.bytes},origin_path:C.bundle.origin_path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},
 {path:C.ci+"/assets/FREEZE_RECEIPT.json",pin:C.freeze,origin_path:C.original_graft.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}];
 o.scope={
 P196_verdict:"UNDECIDED",new_source_frozen:true,new_targets_verified:0,new_gate_invoked:false,new_mathematical_acceptance:false,source_only_until_actual_native_gates:true,
 accepted_input_kind:"ACTUAL_SIXTH_ON_CARRY625",accepted_input_pairs:625,accepted_sources_recompiled:false,accepted_objects_replayed:false,
 original624_complete_records_unchanged:true,accepted_Tail_Carry_and_Sixth_are_unselected_inputs:true,other_distinct_input_maps_not_merged:true,
 actual_input_root_acceptance:R.accepted_root.pin,actual_input_contract:clone(C.accepted_input),actual_input_map:R.accepted_map.pin,actual_input_intake:R.accepted_receipt.pin,actual_input_plan:R.accepted_plan.pin,
 actual_input_pack_receipt:C.pack_receipt,actual_input_parts_manifest:C.parts_manifest,
 current_input_validator:{...C.current_validator,path:R.plan.json.intake_path},mandatory_adjacent_historical_validators:clone(R.input_bindings.json.mandatory_adjacent_providers),
 matching_transport:C.current_transport,current_input_helper_control_review:K.input_control_review,current_input_helper_consumption_contract:K.helper_contract,
 target_order:clone(C.target_order),endpoint_counts:[2],target_count:1,endpoint_count:2,
 mathematical_sources:[{...clone(R.plan.json.modules[C.target_order[0]]),git_blob:C.source.git_blob,source_status:"SOURCE_REVIEWED_UNCOMPILED"}],
 source_options:[{module:C.target_order[0],options:clone(R.plan.json.modules[C.target_order[0]].options)}],same_cohort_edges:[],required_pending_predecessors:{[C.target_order[0]]:[]},
 accepted_dependency_count:105,original_dependency_count:102,accepted_tail_dependency_count:1,accepted_carry_dependency_count:1,accepted_sixth_dependency_count:1,
 required_project_dependency_names:clone(R.required105.json.ordered_required_modules),
 complete_required_accepted_records:{path:C.checkpoint+"/input/REQUIRED_105_RECORDS.json",...C.required105},
 current_required_accepted_records:{path:C.checkpoint+"/input/REQUIRED_105_RECORDS.json",...C.required105},required_record_order_qualification:"Retained ordered_required_modules is an exact deterministic record order; independent dependency traversal verifies the complete105 closure.",
 logical_closure_including_targets:106,native_prefix:"e8-native-fixed-carry625-phase_nine_seventh-",native_context:null,actual_native_result:null,independent_current_control_review:null,
 actual_source_semantic_review:C.source_root,source_root_binding:C.source_root,
 original_freeze_receipt:C.freeze,actual_source_original_receipt:C.publication,complete_original_source_subtree:clone(C.original_graft),prepared_source_plan:C.source_plan,
 source_bundle_only:{git_blob:C.bundle.git_blob,sha256:C.bundle.sha256,bytes:C.bundle.bytes,path:C.bundle.origin_path,source_commit:C.source_commit,source_tree:C.source_tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false},
 original_preparation:clone(R.root_source_admission.json.source_preparation),
 original_source_archives:Object.fromEntries(C.source_original_guards.originals.map(id=>[String(id),"CONSUMED_FOREVER"])),
 source_collector:{run:C.source_original_guards.collector_run,job:C.source_original_guards.collector_job,own_log:"CONSUMED_FOREVER",own_receipt:clone(C.source_original_guards.collector_ownreceipt)},
 source_producer_ownlog:"UNREQUESTED_UNNECESSARY",
 source_review_roles:[{module:C.target_order[0],review:C.source_genuine,source_API:C.source_API,status:"SOURCE_REVIEWED_UNCOMPILED"}],
 source_staging:{changed_files:R.changes.pin,staging:R.staging.pin,source_validation:R.validation.pin,original_commit_record:R.commit_record.pin},
 resource_limits_unchanged:true,source_helper_invocations_by_author:0,compiler_invocations_by_author:0,checker_invocations_by_author:0,original_acquisitions_by_author:0,
 inherited_executed_baseline:{candidate:C.baseline.execution.candidate,tree:C.baseline.execution.tree,run:C.baseline.execution.run,root160_state:C.baseline.state,root_adoption:C.baseline.root_adoption,activation:C.baseline.activation,
 qualification:"Executed Fifth native03 controls are the immediate byte baseline. ROOT160 records that run in progress; no terminal or proof success is inferred. The prior Native02 controls completed restoration before their source proof failed.",
 packet:C.baseline.packet,author_handoff:C.baseline.author_handoff,genuine_handoff:C.baseline.genuine_handoff,prior_completed_restore_baseline:C.baseline.qualified_prior_executed_baseline},
 actual_assembler_supplier:{head:R.root_source_admission.json.source_preparation.head,run:R.root_source_admission.json.source_preparation.run,job:R.root_source_admission.json.source_preparation.job,attempt:1,conclusion:"success",preparation_root:R.preparer_root.pin,assembler:C.current_assembler,transport:C.current_transport},
 diagnostic_display:{source:K.diagnostic,original_bytes_only:true,byte_identical_to_executed_sixth03:true},
 dispatch:{branch:C.branch,workflow:C.workflow,attempt:1,activation_owner:"ROOT"},
 historical_identifier_CROP_INPUT_bound_to_exact_Sixth625_contract:true,
 runtime_source_materialization:{aliases,original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false},
 no_source_proof_replay_or_companion_targets:true,
 historical_source_dependency_qualification:"The source unit records an unconstructed625 obligation as history. It is resolved here only by the exact admitted625 root and unchanged105 records; no historical source/API/peer body is rewritten.",
 source_original_guard:R.effective_guard.pin,source_actual_review:K.actual_source_review,
 current_native_run:null,current_native_originals:"NOT_CREATED_ROOT_EXCLUSIVE",current_native_ownlog:"NOT_CREATED_ROOT_EXCLUSIVE"
 };
 if(JSON.stringify(o.limits)!==JSON.stringify(old.limits)||JSON.stringify(o.runtime_artifact)!==JSON.stringify(old.runtime_artifact))throw Error("Changed runtime caps");
 return {text:JSON.stringify(o,null,2)+"\n",aliases};
}
