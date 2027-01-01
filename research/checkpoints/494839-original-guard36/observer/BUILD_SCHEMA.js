function buildGuard36ReaderSchema(parent,planPin,plan){
 const s=JSON.parse(JSON.stringify(parent));
 s.schema="P196_GUARD36_ORIGINAL_RESULT_READER_CONTRACT_V1";
 s.entry_point="observeOriginalGuard36(planRaw, input, readMember)";
 s.expected_plan=planPin;s.input.schema="P196_GUARD36_ORIGINAL_RESULT_INPUT_V1";
 s.output.schema="P196_GUARD36_RESULT_OBSERVER_REPORT_V1";
 s.output.historical35_failures=["MISSING_HISTORICAL35_PRE_ENTRY_RECORD_NO_ADOPTION","HISTORICAL35_PRE_ENTRY_RECORD_MISMATCH_NO_ADOPTION"];
 s.unchanged_scope.all58_readers="BYTE_LITERAL";
 s.historical_original35_scope={
  classification:"PRE_ENTRY_FAILURE",snapshot:plan.guard35_pre_entry_snapshot,
  root_closed_record_schema:"P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1",
  root_closed_record_status:"CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY",
  retained_paths:plan.historical_guard35_pre_entry_failure.paths,
  snapshot_native_paths:["MANIFEST.json","AUTHORITY.json","INPUTS_VERIFIED.json"],
  not_added_to_batch_or_cache_snapshot_fields:true,
  full_original_record_bytes_required:true,source_result_partition_complete:false,
  source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],
  new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0,
  current_consumption_context:plan.current_consumption_context,
  unchanged_qualified_pool:plan.historical_guard35_pre_entry_failure.qualified_pool,
  same_unentered_source_and_driver_rows:19,extra_provider_copy_helpers:0,
  qualification:"Root's historical zero-entry closure is not an admission or complete source partition. It preserves current19 eligibility and adds no prior provider scope. Current36 admission still requires complete current source/type/object and BATCH/cache evidence."};
 s.execution={native_controller_or_source_or_type:0,archive_or_original_endpoint_requests:0,
  ref_or_ledger_writes:0,actual_result_observer_calls_by_author:0,synthetic_case_reruns:0};
 return s;
}
