function buildGuard35ReaderSchema(parent,planPin,plan,component){
 const s=JSON.parse(JSON.stringify(parent));
 s.schema="P196_GUARD35_ORIGINAL_RESULT_READER_CONTRACT_V1";
 s.entry_point="observeOriginalGuard35(planRaw, input, readMember)";
 s.expected_plan=planPin;s.input.schema="P196_GUARD35_ORIGINAL_RESULT_INPUT_V1";
 s.input.omission_markers="Exactly the authenticated original38 carrier markers, only in omission mode. No original25/26/27/28/30/31/32/34, affine, current source/type or new object payload may be omitted.";
 s.output.schema="P196_GUARD35_RESULT_OBSERVER_REPORT_V1";
 s.unchanged_scope.composite_provider_count=58;
 s.unchanged_scope.all_prior54_readers="BYTE_LITERAL";
 s.inherited_original33_scope=s.added_scope;
 s.added_scope={
  actual34_history:"Closed original34 partition: four complete source/type admissions at original indices0,1,15,16; one whole-source rejection at2; five consumed identities; fourteen explicit uninvoked sources remain unconsumed.",
  snapshot:plan.guard34_consumption_snapshot,current_consumption_context:plan.current_consumption_context,
  excluded_source_count:960,admitted34_descriptor:plan.adopted_guard34.descriptor,
  admitted34_helper:plan.adopted_guard34.helper,copy_component_peer:component,
  admitted34_result_path:plan.adopted_guard34.result_path,
  admitted34_result_schema:"P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1",
  fully_emitted_added_objects:4,fully_emitted_added_object_bytes:1188328,
  original_full_public_types_retained:12,original_ordered_audits_retained:11,
  new_type_or_audit_credit:0,
  current_input_record:"Exact current INPUTS_VERIFIED.json with original34 snapshot, four-copy descriptor,960 exclusions and fixed58/19/75/61 scope.",
  current_snapshot_paths:["MANIFEST.json","AUTHORITY.json","INPUTS_VERIFIED.json","BATCH_RECEIPT.json","FRESH_CACHE_MANIFEST.json"],
  original34_authority_documents_emitted:["adoption","custody","inventory","batch","cache","runtime"],
  original34_source_and_driver_texts_emitted:4,original34_source_type_evidence_files_emitted:40,
  original_source_indices:[0,1,15,16],admission_and_type_positions:[0,1,2,3],
  final_retention_field:"adopted_guard34_saved_objects"
 };
 s.current_scope={providers:58,object_bytes:38653904,native_qualified_providers:33,external_original_providers:25,
  targets:19,full_public_types:75,ordered_audits:61,source_bytes:plan.counts.source_bytes,
  driver_bytes:plan.counts.driver_bytes,excluded_source_ids:960,
  old38_omission_payloads:38,additional_fully_emitted_saved_objects:20,additional_fully_emitted_object_bytes:8976464};
 s.execution={native_controller_or_source_or_type:0,archive_or_original_endpoint_requests:0,
  ref_or_ledger_writes:0,actual_result_observer_calls_by_author:0};
 return s;
}