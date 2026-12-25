"use strict";
function verifyChunkOnlyPreparation(X,U,G){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id,status:p===true?"PASS":"FAIL"});
 const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 C("exact_baseline_main_pin",eq(pin(X.before),{bytes:19398,sha256:"345033e23aa7ad7a4fba9cc8014c490e66ccaf7e43f94b0ed7ee5bc1b5532167",git_blob:"edeec89e278a6905e89f3998df1a04afb5d2a5f2"}));
 C("exact_two_main_storage_patches",X.patches.length===2);
 let forward=X.before;
 for(const p of X.patches){C("forward_unique:"+p.id,forward.indexOf(p.before)===p.offset_before&&forward.indexOf(p.before,p.offset_before+1)===-1);C("forward_exact:"+p.id,forward.slice(p.offset_before,p.offset_before+p.before.length)===p.before);forward=forward.slice(0,p.offset_before)+p.after+forward.slice(p.offset_before+p.before.length);}
 C("whole_forward",forward===X.after);
 let inverse=X.after;
 for(const p of X.patches.slice().reverse()){C("inverse_exact:"+p.id,inverse.slice(p.offset_before,p.offset_before+p.after.length)===p.after);inverse=inverse.slice(0,p.offset_before)+p.before+inverse.slice(p.offset_before+p.after.length);}
 C("whole_inverse",inverse===X.before);
 C("same_native_entry",X.before.includes("function reviewBoundary3Original(I,U){")&&X.after.includes("function reviewBoundary3Original(I,U){"));
 C("one_new_storage_call",X.after.split("const storage=reviewBoundary3ChunkStorage(I,U);checks.push(...storage.checks);").length===2);
 C("all_original_named_checks_retained",eq(Array.from(X.before.matchAll(/\bC\("([^"]+)"/g),m=>m[1]),Array.from(X.after.matchAll(/\bC\("([^"]+)"/g),m=>m[1])));
 const mark=' C("actual_complete_directory_and_manifest"';
 const beforeTail=X.before.slice(X.before.indexOf(mark)),afterTail=X.after.slice(X.after.indexOf(mark));
 C("all_directory_manifest_native_receipt_checks_unchanged",beforeTail===afterTail);
 C("exact_17490_byte_protected_tail",eq(pin(beforeTail),{bytes:17490,sha256:"3ab8505903eb31884550262403e03c5dcfa7c7424388084750f9aebbbbc9685f",git_blob:"146f015cfb862663595a7f05333e260280a6cf66"}));
 C("no_network_native_or_dynamic_eval_in_storage_adapter",!/\b(fetch|XMLHttpRequest|require|eval|spawn|exec|subprocess)\s*\(|https?:\/\//.test(X.helper));
 C("metadata_adapter_checks_absent_vs_computed",X.helper.includes('v.original_zip_git_blob===null&&v.original_zip_path===null&&v.original_zip_git_blob_status==="ABSENT"')&&X.helper.includes('v.computed_original_zip_git_blob===I.zip.git_blob&&v.computed_original_zip_git_blob_status==="COMPUTED_ONLY"'));
 C("adapter_requires_original_acquisitions_1_1_2",X.helper.includes('const acquisitions={prior:1,current:1,total:2};')&&X.helper.includes('eq(v.original_artifact_acquisitions,acquisitions)&&eq(v.recovery_provenance,S.recovery_provenance)'));
 C("adapter_retains_pre_ref_receipt_chronology",X.helper.includes('R.ref_update_status==="NOT_ATTEMPTED"')&&X.helper.includes('R.carrier_commit_identity==="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"'));
 C("adapter_hashes_all_raw_metadata",X.helper.includes("f.sha256===U.sha256(b)&&f.git_blob===git(b)&&f.api_git_blob===f.git_blob")&&X.helper.includes("eq(K,I.chunks)&&eq(F,I.fileManifest)&&eq(R,I.transportReceipt)&&eq(M,I.map)"));
 C("adapter_separates_map_file_identity",X.helper.includes("mapPin.bytes!==54681896&&mapPin.sha256!==SHA&&mapPin.git_blob!==I.zip.git_blob"));
 C("adapter_exact_27_chunks",X.helper.includes("K.chunk_count===27")&&X.helper.includes("p.offset===i*2097152")&&X.helper.includes("p.bytes===(i===26?155944:2097152)"));
 C("adapter_preserves_296_carrier_bound",X.helper.includes("Object.keys(F.files).length+2<=296"));
 C("adapter_preserves_255_member_bound",X.helper.includes("M.member_count<=255"));
 for(const name of X.unchanged_names){
  C("unchanged_file_body:"+name,X.files[name]===X.baseline_files[name]);
  C("unchanged_file_sha:"+name,pin(X.files[name]).sha256===X.baseline_pins[name].sha256);
  C("unchanged_file_git:"+name,pin(X.files[name]).git_blob===X.baseline_pins[name].git_blob);
 }
 C("range_reader_original_64_256_255_2_limits",X.files["bounded_zip_boundary3.js"].includes("MAX_ARCHIVE=64*1024*1024,MAX_TOTAL=256*1024*1024,MAX_MEMBERS=255,PART=2*1024*1024"));
 C("expected_native_case_unchanged",eq(X.contract.original,X.baseline_contract.original));
 C("65_required_members_unchanged",X.contract.required_member_paths.length===65&&eq(X.contract.required_member_paths,X.baseline_contract.required_member_paths));
 C("required_absent_paths_unchanged",eq(X.contract.required_absent_paths,X.baseline_contract.required_absent_paths));
 C("saved_original_native_metadata_unchanged",eq(X.contract.required_original_metadata,X.baseline_contract.required_original_metadata));
 C("producer_contract_exact_bytes",eq(pin(X.storage_contract_body),{bytes:7132,sha256:"036dbbce8814084aaa4b7c07f76567916c3f5dc98e94249095c641a25944479d",git_blob:"ba0bcfe1d96be51ce62ed3e07b3e0c773a4824ed"}));
 C("producer_controller_exact_pin",eq(pin(X.producer),{bytes:39499,sha256:"29521e77a8e10aec1699fffec65be33e1a42aa7de4b8c7f0218abe2fccd5a49a",git_blob:"2898a06ceb67af75632ef02506bfae2dd218219b"}));
 const recovery=JSON.parse(X.producer.slice(X.producer.indexOf("RECOVERY=")+9,X.producer.indexOf("\n\nclass Stop")).replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null"));
 C("producer_recovery_is_exact_storage_contract",eq(recovery,JSON.parse(X.storage_contract_body).recovery_provenance));
 C("producer_inventory_actual_dictionary",X.producer.includes('"files":dict(self.entries)'));
 C("producer_emits_v2_chunks_manifest_receipt",["p196-exact-consecutive-zip-chunks-v2","p196-carrier-file-inventory-v2","p196-original-byte-carrier-receipt-v2"].every(s=>X.producer.includes(s)&&X.helper.includes(s)));
 C("producer_computed_identity_without_whole_blob_post",X.producer.includes("computed_whole=git_blob(raw)")&&!X.producer.includes('self.blob("original-artifact.zip"'));
 C("producer_chunk_map_has_separate_stored_pin",X.producer.includes('"path":"archive_parts/CHUNKS.json","bytes":len(manifest_raw)')&&X.producer.includes('"sha256":sha(manifest_raw),"git_blob":manifest_blob'));
 C("pending_carrier_is_null",X.contract.carrier.commit===null&&X.contract.carrier.transport_receipt===null&&X.contract.carrier.file_manifest===null&&X.contract.carrier.chunk_map===null);
 C("no_whole_blob_pending_claim",X.contract.carrier.actual_zip_git_blob===null&&X.contract.carrier.actual_zip_path===null&&X.contract.carrier.whole_blob_status==="ABSENT");
 C("no_actual_intake_or_reusable_descriptor_claim",X.contract.actual_intake_result===null&&X.contract.actual_reusable_descriptors===null);
 C("no_original_body_log_requests",X.contract.read_plan.original_artifact_endpoint_requests===0&&X.contract.read_plan.original_job_log_endpoint_requests===0);
 C("bounded_sequential_read_plan",X.contract.read_plan.existing_carrier_chunk_reads===27&&X.contract.read_plan.sequential===true&&X.contract.read_plan.whole_archive_buffer_in_v8===false&&X.contract.read_plan.selected_member_max_bytes===2097152);
 C("core_invocation_still_zero",X.contract.once_only.original_core_invocations===0&&X.fixtures.original_core_validator_invocations===0);
 C("actual_directory_count_unobserved",X.contract.read_plan.actual_directory_count===null&&X.contract.read_plan.original_uploader_observation===255);
 C("all_62_synthetic_metadata_cases_pass",X.fixtures.status==="PASS"&&X.fixtures.checks===62&&X.fixtures.passed===62&&X.fixtures.failed===0&&X.fixtures.results.every(x=>x.passed));
 C("one_valid_61_rejected_metadata_fixtures",X.fixtures.results.filter(x=>x.expected==="ACCEPT_METADATA_ONLY").length===1&&X.fixtures.results.filter(x=>x.expected==="REJECT").length===61);
 C("no_native_artifact_or_old_validator_in_fixtures",X.fixtures.original_artifact_requests===0&&X.fixtures.original_job_log_requests===0&&X.fixtures.new_native_calls===0&&X.fixtures.old_validator_reexecutions===0);
 C("three_descriptor_templates_only",X.templates.descriptors.length===3&&X.templates.status===X.baseline_templates.status);
 for(let i=0;i<3;i++){
  const a=X.templates.descriptors[i],b=X.baseline_templates.descriptors[i];
  C("expected_module_dictionary_unchanged:"+i,eq(a.expected,b.expected));
  C("all_original_observations_and_pending_fields_unchanged:"+i,eq(a,b));
  C("genuine_null_trace_key:"+i,a.trace===null&&a.canonical_replay_key===null);
  C("descriptor_no_old_native:"+i,a.old_builds===0&&a.old_replays===0);
 }
 C("boundary_Foundation_only",eq(X.templates.descriptors[0].expected.imports,["P196.Foundations.LychrelDigitSums"]));
 C("finite1_Std_truthful",eq(X.templates.descriptors[2].expected.imports,["Std"])&&eq(X.templates.descriptors[2].expected.source_imports,["Std"])&&X.templates.descriptors[2].consumer_limitations[0].legacy_project_only_reader_compatible===false);
 const a=X.templates.archive_storage_template;
 C("archive_template_no_invented_whole_blob",a.commit===null&&a.path===null&&a.git_blob===null&&a.computed_git_blob===null&&a.whole_blob_status==="ABSENT");
 C("archive_template_full_original_identity",a.bytes===54681896&&a.sha256==="3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa");
 C("archive_local_name_only_for_reconstruction",a.local_file==="original-boundary-forward17-finite1-artifact.zip"&&a.local_file_role==="RECONSTRUCTED_EVIDENCE_NAME_ONLY");
 C("archive_metadata_bindings_pending",a.chunks_manifest===null&&a.file_manifest===null&&a.transport_receipt===null);
 C("standard_original_descriptor_schema_preserved",X.templates.future_schema===X.baseline_templates.future_schema&&X.templates.future_status_only_after_success===X.baseline_templates.future_status_only_after_success);
 const failed=checks.filter(c=>c.status!=="PASS");
 return {schema:"p196-boundary3-chunk-intake-author-static-checks-v1",status:failed.length?"FAILED":"AUTHOR_STATIC_PASS_ORIGINAL_INTAKE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.id),synthetic_storage_fixtures:X.fixtures.checks,original_core_validator_invocations:0,original_artifact_requests:0,original_job_log_requests:0,new_native_calls:0,actual_carrier:null,actual_intake:null};
}
