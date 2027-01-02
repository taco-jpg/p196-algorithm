function stage33MixedEvidenceNegativeChecks(input, checker, hash, sourceChecker, sourceInput) {
 const copy=x=>JSON.parse(JSON.stringify(x)),fixtures=[];
 const alterText=(d,key,change)=>{const pin=d.policy.pins[key],v=JSON.parse(d.texts[pin.git_blob]);change(v);d.texts[pin.git_blob]=JSON.stringify(v,null,2)+"\n";};
 const cases=[
 ["wrong_old_index_map",d=>d.policy.source_contracts[1].original_target_index=3],
 ["wrong_current_index_map",d=>d.policy.source_contracts[3].current_target_index=6],
 ["old_run_numeric_instead_of_string",d=>d.policy.original_run_id=53228515945],
 ["old_job_string_instead_of_number",d=>d.policy.original_job_id="164835776800"],
 ["recursive_continuation",d=>d.policy.recursive_continuation=true],
 ["old_run_retry",d=>d.policy.old_run_retry=true],
 ["old_global_overwrite",d=>d.policy.old_global_file_overwrites=1],
 ["second_total_native_entry",d=>d.policy.maximum_total_compiler_entries_per_source=2],
 ["held_source_changed",d=>d.catalog.sources[1].full_source_utf8+="\n"],
 ["held_imported_driver_changed",d=>d.catalog.sources[2].imported_audit_source_utf8+="\n"],
 ["held_zero_audit_count_changed",d=>d.catalog.sources[4].expected_audit_count=1],
 ["held_future_parent_object_injected",d=>d.policy.source_contracts[0].current_dependency_plan[0].object=d.words.object],
 ["original_binding_boolean_attempt",d=>d.policy.source_contracts[0].original_binding.run_attempt=true],
 ["original_binding_numeric_run",d=>d.policy.source_contracts[0].original_binding.run_id=53228515945],
 ["original_binding_extra_field",d=>d.policy.source_contracts[0].original_binding.new_authority=true],
 ["old_path_as_continuation",d=>d.policy.source_contracts[2].proposed_once_only_continuation_path=d.policy.source_contracts[2].original_global_path],
 ["current_parent_old_consumed_source",d=>d.policy.current_same_run_edges[0].source=d.policy.selected_parent_overlays[0].original_source],
 ["word_copy_removed",d=>d.providers.compiled_proof_providers.pop()],
 ["word_source_recompile_selected",d=>d.catalog.sources[0].source_identity=d.words.source],
 ["original22_row_changed",d=>d.providers.accepted_pairs[0].source.sha256="0".repeat(64)],
 ["word_object_changed",d=>d.words.object.git_blob="0".repeat(40)],
 ["word_physical_flag_false",d=>d.words.physical_copy_available=false],
 ["word_no_replay_false",d=>d.words.no_replay=false],
 ["word_new_status",d=>d.words.status="SOURCE_ONLY"],
 ["word_transport_pending",d=>d.words.transport.kind="PENDING"],
 ["wrong_old_status",d=>alterText(d,"terminal_summary",v=>v.targets[1].status="UNENTERED_INFRASTRUCTURE_STOP")],
 ["old_native_entry_one",d=>alterText(d,"terminal_summary",v=>v.targets[1].invocations=1)],
 ["old_native_entry_boolean",d=>alterText(d,"terminal_summary",v=>v.targets[1].invocations=false)],
 ["old_native_entry_string",d=>alterText(d,"terminal_summary",v=>v.targets[1].invocations="0")],
 ["old_native_receipt_invented",d=>alterText(d,"terminal_summary",v=>v.targets[1].object=d.words.object)],
 ["old_original_entry_nonnull",d=>alterText(d,"terminal_summary",v=>v.targets[1].original_entry={})],
 ["unrelated_terminal_run",d=>alterText(d,"terminal_summary",v=>v.run_id="53228515946")],
 ["wrong_original_supported_response",d=>alterText(d,"original_target_4_custody",v=>v.original_response.structuredContent={sha:v.full_creation_commit.sha})],
 ["create_file_SHA_overwrite",d=>alterText(d,"original_target_5_custody",v=>v.arguments.sha="0".repeat(40))],
 ["original_commit_modified_instead_of_added",d=>alterText(d,"original_target_6_custody",v=>v.full_creation_commit.files[0].status="modified")],
 ["root_disposition_unlike_schema",d=>alterText(d,"adoption",v=>v.unentered=[{}])],
 ["original_failed_parent_PASS",d=>alterText(d,"original_failed_parent_receipt",v=>v.status="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS")],
 ["words_receipt_second_invocation",d=>alterText(d,"accepted_words_receipt",v=>v.invocations=2)],
 ["words_receipt_checker_missing",d=>alterText(d,"accepted_words_receipt",v=>delete v.stages.official_checker)],
 ["words_receipt_source_changed",d=>alterText(d,"accepted_words_receipt",v=>v.exact_source_utf8+="\n")],
 ["words_transport_object_mismatch",d=>{const p=d.wordsPins.transport,v=JSON.parse(d.texts[p.git_blob]);v.object.git_blob="0".repeat(40);d.texts[p.git_blob]=JSON.stringify(v)+"\n";}],
 ["words_physical_false",d=>{const p=d.wordsPins.physical,v=JSON.parse(d.texts[p.git_blob]);v.full_base64_equal=false;d.texts[p.git_blob]=JSON.stringify(v)+"\n";}],
 ["words_materialization_future",d=>{const p=d.wordsPins.materialization,v=JSON.parse(d.texts[p.git_blob]);v.status="PENDING";d.texts[p.git_blob]=JSON.stringify(v)+"\n";}],
 ["fresh_994a_as_original_held",d=>d.catalog.sources[0].entry_kind="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"],
 ["current_copy_count22",d=>d.providers.count=22],
 ["same_run_edge_skipped",d=>d.catalog.selected_target_dependencies.splice(1,1)]
 ];
 for(const [name,mutate] of cases){
  const d={...input,policy:copy(input.policy),catalog:copy(input.catalog),providers:copy(input.providers),manifest:copy(input.manifest),words:copy(input.words),wordsPins:copy(input.wordsPins),texts:{...input.texts}};
  mutate(d);
  let failed=[],exception=null;
  try{failed=checker(d,hash).failed;const sourceFailures=sourceChecker({...sourceInput,manifest:d.manifest,catalog:d.catalog,providers:d.providers},hash).failed;failed=failed.concat(sourceFailures);}catch(e){exception=String(e);}
  const rejected=failed.length>0||exception!==null;
  fixtures.push({name,rejected,failed_checks:failed.length,first_failure:failed[0]||null,exception});
 }
 return {schema:"P196_STAGE33_MIXED_AUTHORITY_NEGATIVE_FIXTURES_V1",fixture_count:fixtures.length,all_rejected:fixtures.every(x=>x.rejected),fixtures,qualification:"Pure JavaScript typed and pinned-evidence mutations only. No authority granted and no controller/native execution."};
}
