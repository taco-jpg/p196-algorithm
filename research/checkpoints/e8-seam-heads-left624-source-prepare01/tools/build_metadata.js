function buildSeamMetadata(X,G){
  const cp=x=>JSON.parse(JSON.stringify(x)),pin=k=>X[k].pin,j=k=>X[k].json,c=X.config.json;
  const input={intake_receipt_sha256:pin("actual_input_receipt").sha256,modules_sha256:pin("actual_input_map").sha256,pairs:624,source_plan_sha256:pin("actual_input_plan").sha256};
  const contract={
    schema:"p196.e8.seam-heads-left624-current-input-contract.v1",status:"ACTUAL_INPUT_ADMITTED_TARGET_PAIR_UNCOMPILED",
    input,actual_admission:pin("actual_left_admission"),required101:pin("required101"),
    parent_map:pin("parent623_map"),accepted_LEFT_root:pin("accepted_left_root"),
    accepted_LEFT_module:c.accepted_left,accepted_LEFT_source:j("accepted_left_root").source,
    accepted_LEFT_object:j("accepted_left_root").object,accepted_LEFT_complete_record:j("actual_input_map")[c.accepted_left],
    original_required100_count:100,required_accepted_count:101,context_only_Crop:c.context_only_crop,
    current_required_Crop_count:0,full_input_Crop_preserved:true,
    target_order:c.target_order,endpoint_counts:[3,3],endpoint_count:6,
    no_input_union:true,no_accepted_proof_repetition:true,
    historical_source_packet_preserved:pin("source_packet"),historical_pending_LEFT_fields_are_not_current_runtime_authority:true,
    source_pair_review:pin("source_review"),source_pair_API:pin("source_api"),
    actual_new_source_commit:null,actual_new_source_tree:null,actual_new_source_plan:null,
    actual_new_source_bundle:null,actual_new_source_freeze:null,actual_native_result:null,
    preservation:{original_input_publication:pin("original_publication"),original_subtree:c.original_output_subtree,
      original_prefix:c.original_output_prefix,original_file_count:150,complete_original_whole_audit:pin("original_whole"),
      parts_manifest:pin("parts_manifest"),part_count:66,opaque_member_bytes:j("parts_manifest").original_member_bytes,
      opaque_member_sha256:j("parts_manifest").original_member_sha256,
      whole_git_object_created:false,whole_git_object_fetch_forbidden:true},
    actions:{compiler_calls:0,proof_replays:0,original_requests:0,opaque_reads:0,local_source_gets:0,ref_writes:0}
  };
  const descriptor=cp(j("source_descriptor"));
  descriptor.schema="p196.e8.seam-heads-left624-runtime-source-descriptor.v1";
  descriptor.status="EXACT_SOURCE_GENUINE_REUSED_ACTUAL_LEFT624_BOUND_UNCOMPILED";
  descriptor.historical_source_descriptor=pin("source_descriptor");
  descriptor.source_packet=pin("source_packet");descriptor.source_api=pin("source_api");descriptor.source_dependencies=pin("source_dependencies");
  descriptor.current_source_review=pin("source_review");
  descriptor.root_admission=pin("actual_left_admission");descriptor.required101=pin("required101");
  descriptor.targets.forEach(t=>{t.required_project_dependency_names=Object.keys(j("required101").records).sort();t.required_project_dependency_count=101;});
  Object.assign(descriptor.scope,{union_dependency_count:101,accepted_LEFT_count:1,required_external_logical_count:101,
    pending_external_source_dependencies:[],current_LEFT462_is_accepted_input:true});
  descriptor.required_LEFT_reuse={module:c.accepted_left,source:j("accepted_left_root").source,object:j("accepted_left_root").object,
    root_native_acceptance:pin("accepted_left_root"),complete_accepted_record:j("actual_input_map")[c.accepted_left],
    selected_as_compile_target:false,compile_requested:false,replay_requested:false,status:"ACCEPTED_INPUT_ONLY"};
  descriptor.runtime_input_admission=pin("actual_left_admission");descriptor.runtime_input_map=pin("actual_input_map");
  descriptor.runtime_controls={input_validator:pin("input_validator"),historical_provider:pin("historical_validator"),
    transport:pin("restore_helper"),source_plan:null,source_bundle:null,source_commit:null,source_tree:null};
  const authority={
    schema:"p196.e8.seam-heads-left624-executed-baseline-authority.v1",
    current_fixed_parent:{commit:c.parent,tree:c.parent_tree},
    immediate_executed:{head:c.baseline_commit,tree:c.baseline_tree,run_id:c.baseline_run,job_id:c.baseline_job,attempt:1,
      conclusion:c.baseline_conclusion,source_preparation_reached:false,diagnosis:pin("postlate_observed_failure"),
      author_handoff:pin("postlate_baseline_handoff"),genuine:pin("baseline_genuine"),
      driver:pin("baseline_driver"),outer:pin("baseline_outer"),workflow:pin("baseline_workflow"),
      static:pin("baseline_static"),proof_plan:pin("baseline_proof_plan"),assembler:pin("baseline_assembler")},
    narrow_uninvoked_repair_intermediate:{handoff:pin("postlate_repair_handoff"),packet:pin("postlate_repair_packet"),
      driver:pin("repair_driver"),outer:pin("repair_outer"),workflow:pin("repair_workflow"),
      static:pin("repair_static"),proof_plan:pin("repair_proof_plan"),executed:false,
      specific_change:"Install exact c458 historical sibling before df79 original_recovered; preserve its mandatory guard and all transitive providers."},
    source_authority:{packet:pin("source_packet"),API:pin("source_api"),review:pin("source_review"),checks:pin("source_review_checks"),
      source_edits:0,mathematical_review_repeated:false},
    actual_input_authority:pin("actual_left_admission"),
    current_runtime_targets:c.target_order,endpoint_counts:[3,3],required_accepted_records:101,
    source_compilation_authorized_in_this_preparation:false,actual_source_freeze:null,
    actions:{original_requests:0,opaque_reads:0,local_source_gets:0,ref_writes:0,runtime_calls:0}
  };
  return {contract,descriptor,authority,input};
}
