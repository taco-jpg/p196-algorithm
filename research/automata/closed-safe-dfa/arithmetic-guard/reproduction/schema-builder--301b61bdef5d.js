function buildObserver37Schema(parent,sourcePin,planPin,plan,added,componentPeer){
 const S=JSON.parse(JSON.stringify(parent));
 S.schema="P196_GUARD37_ORIGINAL_RESULT_READER_CONTRACT_V1";
 S.entry_point="observeOriginalGuard37(planRaw,input,readMember)";
 S.expected_plan=planPin;
 S.input.schema="P196_GUARD37_ORIGINAL_RESULT_INPUT_V1";
 S.input.omission_markers="Exactly the authenticated original38 carrier markers, only in omission mode. No original25/26/27/28/30/31/32/34/36, affine, current source/type or new object payload may be omitted.";
 S.output.schema="P196_GUARD37_RESULT_OBSERVER_REPORT_V1";
 S.unchanged_scope.composite_provider_count=59;
 S.unchanged_scope.all58_readers="BYTE_LITERAL";
 S.unchanged_scope.historical35_reader="LITERAL_EXCEPT_EXPLICIT_HISTORICAL19_AND960_PLAN_FIELDS";
 S.inherited_original34_scope=S.added_scope;
 S.added_scope={actual36_history:"Closed original36 partition: one complete source/type admission at original index0; one whole-source rejection at1; two consumed identities; seventeen explicit uninvoked identities.",snapshot:plan.guard36_consumption_snapshot,current_consumption_context:plan.current_consumption_context,excluded_source_count:962,admitted36_descriptor:added.descriptor,admitted36_helper:added.helper,copy_component_peer:componentPeer,admitted36_result_path:added.result_path,admitted36_result_schema:"P196_GUARD37_ADOPTED_GUARD36_COPY_RESULT_V1",fully_emitted_added_objects:1,fully_emitted_added_object_bytes:278872,original_full_public_types_retained:5,original_ordered_audits_retained:4,new_type_or_audit_credit:0,current_input_record:"Exact current INPUTS_VERIFIED.json with original36 all-eight authority snapshot, one-copy descriptor,962 exclusions and fixed59/18/70/57 scope.",current_snapshot_paths:["MANIFEST.json","AUTHORITY.json","INPUTS_VERIFIED.json","BATCH_RECEIPT.json","FRESH_CACHE_MANIFEST.json"],original36_authority_documents_emitted:["adoption","custody","inventory","batch","cache","runtime"],original36_source_and_driver_texts_emitted:1,original36_source_type_evidence_files_emitted:10,original_source_indices:[0],admission_and_type_positions:[0],restoration_indices:[58],final_retention_field:"adopted_guard36_saved_objects",final_retention_shape:{objects:[{path:added.providers[0].retained_path,pin:added.providers[0].object,retained:true,fully_emitted:true}],copy_result:"Exact actual copy-result byte identity",complete:true}};
 S.current_scope={providers:59,object_bytes:38932776,native_qualified_providers:34,external_original_providers:25,targets:18,full_public_types:70,ordered_audits:57,source_bytes:222415,driver_bytes:93577,excluded_source_ids:962,old38_omission_payloads:38,additional_fully_emitted_saved_objects:21,additional_fully_emitted_object_bytes:9255336};
 S.current_declaration_schema_adapters=plan.declaration_schema_adapters;
 S.historical_original35_scope.qualification="Root's historical original35 zero-entry closure remains fixed at its19-target/960-context boundary. Actual36 consumed identities and current37's18-target/962-context requirements are separate. No old BATCH/cache or complete source partition is inferred.";
 S.historical_original35_scope.historical_plan_fields=["historical_guard35_pre_entry_failure.current_consumption_context","historical_guard35_pre_entry_failure.unentered_selected_sources"];
 S.historical_original35_scope.unentered_selected_sources=plan.historical_guard35_pre_entry_failure.unentered_selected_sources;
 S.historical_original36_manifest={pin:plan.historical_original36_manifest,locations:["MANIFEST.json","AUTHORITY.json","INPUTS_VERIFIED.json"],meaning:"Executed original36 manifest, retaining historical35 exact19 identities and960 context; current37 scope remains18 identities and962 exclusions."};
 S.current_source=sourcePin;
 return S;
}
