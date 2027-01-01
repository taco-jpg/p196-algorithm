function buildGuard25ObserverSchema(parentSchema,sourcePin,planPin){
 const S=JSON.parse(JSON.stringify(parentSchema));
 S.schema="P196_GUARD25_RESULT_OBSERVER_INPUT_SCHEMA_V1";S.observer=sourcePin;S.expected_plan=planPin;
 S.exported_function="observeOriginalGuard25(planRaw, input, readMember)";S.input.schema="P196_GUARD25_ORIGINAL_RESULT_INPUT_V1";
 S.fixed_scope.normalize.current25_acquisitions=0;delete S.fixed_scope.normalize.current24_acquisitions;
 S.fixed_scope.fresh.source_bytes=97821;
 S.required_result_paths.subset="RESTORED_GUARD23_SUBSET.json";
 S.required_result_paths.subset_schema="P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1";
 S.required_result_paths.current_batch_schema="P196_ORIGINAL_GUARD25_COMPLETE_BATCH_V1";
 S.required_result_paths.current_cache_schema="P196_ORIGINAL_GUARD25_FRESH_CACHE_V1";
 S.required_result_paths.snapshots={guard23_snapshot:"Unchanged original provider qualification anchor",guard24_consumption_snapshot:"Exact separately bound latest24 consumption snapshot in BATCH and cache"};
 S.evidence_cautions=S.evidence_cautions.map(t=>t.replace("current24","current25"));
 S.evidence_cautions.push("Saved38 restoration output path and schema remain literal Guard24. Do not relabel the restoration receipt to25. Current BATCH/cache and omission-inventory schemas are25.");
 S.execution={actual_evidence:0,native:0,endpoints:0,refs:0};
 return S;
}
