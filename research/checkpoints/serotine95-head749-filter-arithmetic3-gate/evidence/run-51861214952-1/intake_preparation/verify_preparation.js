function verifyWidth19IntakePreparation(I,U,D){
 const checks=[],C=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const H=s=>{const b=U.utf8encode(s),g=D.gitCreate(b.length);D.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
 function inverse(label,before,after,record){
  C(label+"_baseline_pin",eq(H(before),record.baseline));C(label+"_result_pin",eq(H(after),record.result));C(label+"_count",record.patch_count===record.patches.length);
  let x=before;
  for(const p of record.patches){const at=x.indexOf(p.before);C(label+"_forward_"+p.sequence,at===p.offset_utf16&&at>=0&&x.indexOf(p.before,at+1)<0);if(at>=0)x=x.slice(0,at)+p.after+x.slice(at+p.before.length);}
  C(label+"_whole_forward",x===after);
  for(const p of [...record.patches].reverse()){const at=x.indexOf(p.after);C(label+"_inverse_"+p.sequence,at===p.offset_utf16&&at>=0&&x.indexOf(p.after,at+1)<0);if(at>=0)x=x.slice(0,at)+p.before+x.slice(at+p.after.length);}
  C(label+"_whole_inverse",x===before);
 }
 inverse("core",I.baselineCore,I.core,I.delta.core);
 inverse("range",I.baselineRange,I.range,I.delta.range);
 C("storage_whole_before",I.delta.storage.complete_before===I.baselineStorage&&eq(H(I.baselineStorage),I.delta.storage.baseline));
 C("storage_whole_after",I.delta.storage.complete_after===I.storage&&eq(H(I.storage),I.delta.storage.result));
 C("stream_complete_pin",eq(H(I.stream),I.delta.stream.result));
 for(const [key,text]of [["evidence_utilities",I.utilities],["streaming_digests",I.digests],["pako_inflate",I.pako]])C("unchanged_helper_"+key,eq(H(text),I.delta.unchanged_helpers[key]));
 for(const [name,body,f]of [["core",I.core,"reviewWidth19Original"],["storage",I.storage,"reviewWidth19WholeZipStorage"],["range",I.range,"makeBoundedWidth19ZipReader"],["stream",I.stream,"makeWidth19ArchiveStream"]]){
  let parsed=false;try{parsed=typeof Function(body+";return "+f+";")()==="function";}catch(e){}C("parse_only_"+name,parsed);
 }
 const start=I.baselineCore.indexOf("  const receiptPins=[];"),end=I.baselineCore.indexOf('  C("cohort_slice_receipts',start);
 C("original_native_receipt_validation_body_unchanged",I.core.includes(I.baselineCore.slice(start,end)));
 const selectors=["strict_original_stage:","started_matches_original:","unchanged_limits:","strict_threads_and_context:","original_serial_stage_order:","all_target_sources_unchanged:","same_target_object:","other_target_objects_unchanged:","same_original_dependency_context:","original_log_hash_and_no_warning:","exact_strict_command:","official_replay_log:","exact_observed_axioms:","original_receipt_digest:"];
 for(const marker of selectors)C("protected_receipt_check_"+marker,I.core.includes(marker)&&I.baselineCore.includes(marker));
 C("fixed_core_identity",I.core.includes('E.run===51861214952&&E.job===160336400045&&E.head==="8ea031deef3098ca62434be9bf831b03abeea616"')&&I.core.includes("E.archiveBytes===7974468"));
 C("fixed_whole_storage_identity",I.storage.includes('whole.bytes===7974468&&whole.sha256===SHA&&whole.git_blob===I.zip.git_blob')&&I.storage.includes('K.schema==="p196-exact-consecutive-zip-chunks-v1"'));
 C("unchanged_archive_member_aggregate_caps",I.range.includes("MAX_ARCHIVE=64*1024*1024,MAX_TOTAL=256*1024*1024")&&I.range.includes("length<=MAX_ARCHIVE")&&I.storage.includes("p.bytes<=67108864"));
 C("historical_240_280_caps",I.range.includes("MAX_MEMBERS=240")&&I.storage.includes("Object.keys(F.files).length+2<=280"));
 C("selected_member_cap",I.range.includes("e.bytes<=PART")&&I.range.includes("PART=2*1024*1024")&&I.contract.bounds.selected_member===2097152);
 C("four_chunks_exact",I.stream.includes("PART=2097152,COUNT=4")&&I.stream.includes("i===3?1683012:PART")&&3*2097152+1683012===7974468);
 C("single_whole_storage_call",I.core.split("reviewWidth19WholeZipStorage(I,U)").length-1===1);
 C("no_old_core_call",!I.core.includes("reviewBoundary3Original(")&&!I.storage.includes("reviewBoundary3ChunkStorage("));
 C("core_has_no_network_or_native_side_effect",![I.core,I.storage,I.range,I.stream].some(t=>/\bfetch\s*\(|\btools\.|subprocess|execFile|require\(/.test(t)));
 C("expected_bytes_and_hash",H(I.expectedText).bytes===30687&&H(I.expectedText).sha256==="538b12e5d00a4a95529b4a04fd28c0e1e8c439124759496b7baa50424bb9a07e"&&I.storage.includes(H(I.expectedText).sha256));
 C("exact_expected_object",eq(JSON.parse(I.expectedText),I.expected));
 C("same_expected_consumer_dictionary",eq(I.consumerExpected,I.contract.descriptor_contract.expected));
 C("one_two_three_seven",I.expected.selected.length===1&&I.expected.selected[0].endpoints.length===2&&I.expected.selected[0].members.stages.length===3&&I.expected.old_project_modules.length===7);
 C("same_saved_stage_observations",eq(I.expected.selected[0].original_stage_observations,I.acceptance.stages)&&eq(I.expected.selected[0].original_accepted_observation,I.acceptance.accepted_modules[0]));
 C("original_native_identity",I.acceptance.run_id===I.expected.run&&I.acceptance.job_id===I.expected.job&&I.acceptance.head===I.expected.head&&I.acceptance.source_snapshot===I.expected.source_snapshot);
 C("original_accepted_object",eq(I.expected.selected[0].object,I.acceptance.accepted_modules[0].object)&&I.expected.selected[0].object.bytes===311424);
 C("whole_project_imports",eq(I.consumerExpected.imports,["P196.Foundations.LychrelDigitSums"])&&eq(I.consumerExpected.source_imports,I.consumerExpected.imports));
 C("target_source",eq(H(I.source),I.consumerExpected.source));
 C("target_audit",eq(H(I.audit),I.consumerExpected.audit));
 const examples=[...I.audit.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(x=>x[1].trim());
 C("two_complete_expanded_examples",examples.length===2);
 for(let i=0;i<I.consumerExpected.endpoints.length;i++){
  const fqn=I.consumerExpected.endpoints[i],name=fqn.split(".").pop(),marker="theorem "+name,at=I.source.indexOf(marker),end=I.source.indexOf(":=",at),type=I.source.slice(at+marker.length,end).trim();
  C("full_type_"+name,type===examples[i]&&type===I.expected.selected[0].full_public_types[fqn]&&H(type).bytes===I.expected.selected[0].full_type_pins[fqn].bytes&&H(type).sha256===I.expected.selected[0].full_type_pins[fqn].sha256);
 }
 C("selected_member_count",I.expected.required_members.length===36&&new Set(I.expected.required_members).size===36&&eq(I.expected.required_members,I.contract.required_selected_members));
 C("actual_directory_still_unobserved",I.expected.actual_directory_count===null&&I.contract.actual_zip_directory_count===null&&I.expected.observed_uploader_file_count===133);
 C("no_original_root_report_fabricated_as_member",!I.expected.required_members.includes("controls/ROOT_CONTROL_REVIEW.json")&&I.core.includes("const rc=I.rootReviewReference"));
 C("root_reference_matches_frozen_scope",eq(I.expected.root_control_review,I.expected.scope_expected.root_control_review));
 C("peer_reference_matches_frozen_scope",eq(I.expected.peer_control_review,I.expected.scope_expected.independent_control_review));
 C("original_preflight_reviews_bound",I.core.includes('"original_preflight_genuine_reviews"')&&I.core.includes('"original_toolchain_matches_fixed_closure"'));
 for(const [path,pin]of Object.entries(I.expected.control_pins))C("actual_original_control_"+path,eq(H(I.originalControls[path.replace(/^controls\//,"")].content),pin));
 C("descriptor_raw_bytes_status_pending",I.contract.descriptor_contract.planned_original_artifact_metadata.raw_payload_status===null&&I.contract.descriptor_contract.raw_payload_status_only_after_success==="VERIFIED_ORIGINAL_BYTES");
 C("descriptor_null_trace_key",I.contract.descriptor_contract.trace===null&&I.contract.descriptor_contract.canonical_replay_key===null);
 C("carrier_pending",I.contract.carrier_commit===null&&I.contract.carrier_whole_zip_git_blob===null&&I.contract.descriptor_contract.actual_archive===null&&I.contract.descriptor_contract.actual_intake_review===null);
 C("standard_report_contract",I.core.includes('schema:"p196-width19-original-byte-intake-review-v1"')&&I.core.includes('"ORIGINAL_BYTES_AND_THREE_NATIVE_RECEIPTS_VERIFIED"')&&I.contract.review_contract.required_zero_failure_fields.checks_failed===0&&I.contract.review_contract.required_zero_failure_fields.blockers.length===0);
 C("synthetic_fixture_record",I.fixtures.status==="PASS"&&I.fixtures.checks_total===30&&I.fixtures.accepted===2&&I.fixtures.rejected===28&&I.fixtures.checks_failed===0);
 C("core_and_storage_uninvoked",I.contract.current_execution.core_validator_invocations===0&&I.contract.current_execution.whole_storage_validator_invocations===0&&I.fixtures.original_core_validator_invocations===0&&I.fixtures.whole_storage_validator_invocations===0);
 C("no_original_reads_or_native",I.contract.current_execution.original_artifact_requests===0&&I.contract.current_execution.original_log_endpoint_requests===0&&I.contract.current_execution.original_member_reads===0&&I.contract.current_execution.native_calls===0);
 return{schema:"p196-width19-original-intake-preparation-checks-v1",status:checks.every(x=>x.pass)?"SOURCE_PREPARATION_PASS_CORE_UNINVOKED":"SOURCE_PREPARATION_FAILED",checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,metadata_fixtures:{accepted:2,rejected:28,failed:I.fixtures.checks_failed},original_core_invocations:0,original_storage_validator_invocations:0,original_payload_reads:0,original_log_requests:0,native_calls:0};
}

