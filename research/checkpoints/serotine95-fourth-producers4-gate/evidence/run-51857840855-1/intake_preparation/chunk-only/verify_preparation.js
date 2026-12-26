
function verifyBound385cIntakePreparation(I,U,D){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id,status:p===true?"PASS":"FAIL"});
 const H=s=>{const b=U.utf8encode(s),g=D.gitCreate(b.length);D.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
 const f=I.files,E=I.expected,O=I.observation,K=I.contract,T=I.descriptor,B=I.baseline;
 C("exact_original_identity",E.run===51857840855&&E.job===160325600517&&E.head==="ceaae934209136d085852bcdb626d093d3f97d5a"&&E.artifact===17876905939&&E.archiveBytes===54774022&&E.archiveSHA==="46ad41f8cec4df4c6240c5627ebb11a7c54eecde393f5238325087662c83ec08");
 C("saved_original_record_keys",O.head===E.head&&O.run_id===E.run&&O.job_id===E.job&&O.run_attempt===1&&O.source_snapshot===E.original_snapshot&&O.native_cohort_acceptance===false);
 C("saved_original_scope_parent",E.scope_expected.activation_base===O.activation_base&&E.scope_expected.source_commit===O.source_snapshot);
 C("original_partition",E.selected.length===1&&E.selected[0].endpoints.length===2&&O.accepted_modules.length===1&&O.stage_receipts.length===4&&O.unaccepted_modules.length===2);
 C("saved_original_accepted_module",eq(E.selected[0].original_accepted_observation,O.accepted_modules[0]));
 C("saved_three_original_pass_stages",eq(E.selected[0].original_stage_observations,O.stage_receipts.slice(0,3))&&E.selected[0].original_stage_observations.every(x=>x.status==="PASS"&&x.returncode===0&&x.failure===null));
 C("saved_failed_second_compile",eq(E.failed_target.original_stage_observation,O.stage_receipts[3])&&E.failed_target.original_stage_observation.name==="02-compile"&&E.failed_target.original_stage_observation.status==="FAILED"&&E.failed_target.object===null);
 C("saved_unattempted_q9",eq(E.unattempted_target.original_observation,O.unaccepted_modules[1])&&E.unattempted_target.original_observation.status==="NOT_ATTEMPTED_AFTER_PRIOR_FAILURE"&&E.unattempted_target.object===null);
 C("original_cohort_remains_failed",E.original_cohort_status==="FAILED"&&T.original_cohort_status==="FAILED"&&T.cohort_receipt===null&&T.partial_cohort_evidence.full_cohort_acceptance===null);
 C("original_stage_wrapper_removal_only",f["review_bound385c_original.js"].includes("delete projected.name")&&f["review_bound385c_original.js"].includes("delete savedFailure.name")&&f["review_bound385c_original.js"].includes('!Object.prototype.hasOwnProperty.call(r,"name")'));
 C("exact_expected_module_dictionary",eq(T.expected,I.expected_module));
 C("accepted_bound_object_observation",T.expected_object_from_original_acceptance.bytes===1640208&&T.expected_object_from_original_acceptance.sha256==="baa931c10fa75bb971ee7af150b36cc6177c202d7025eeac37d76fdf225e4c71");
 C("nine_original_modules",E.old_project_modules.length===9&&E.scope_expected.selected_old_modules.length===9);
 C("original_scope_counts",E.scope_expected.new_module_count===3&&E.scope_expected.new_endpoint_count===6&&E.scope_expected.new_native_stage_count===9&&E.scope_expected.old_module_count===9);
 C("current_intake_selects_only_bound",T.expected.target_index===1&&T.expected.module===E.selected[0].module&&T.expected.imports.length===2&&!T.expected.imports.includes("Std"));
 C("required_selected_48",E.required_members.length===48&&new Set(E.required_members).size===48&&eq(K.required_member_paths,E.required_members));
 C("required_absent_23",E.required_absent_members.length===23&&new Set(E.required_absent_members).size===23&&eq(K.required_absent_paths,E.required_absent_members));
 C("no_absent_selected_overlap",E.required_members.every(p=>!E.required_absent_members.includes(p)));
 C("no_unrelated_old_object_payload_selection",E.required_members.filter(p=>p.endsWith(".olean")).length===1&&E.required_members.includes(E.selected[0].members.object));
 C("original_bound_object_under_selected_cap",T.expected_object_from_original_acceptance.bytes<=2097152);
 C("all_three_target_sources_retained",Object.keys(E.all_target_sources).length===3&&Object.keys(E.all_target_sources).every(n=>E.scope_expected.targets.some(t=>t.module===n&&t.source_sha256===E.all_target_sources[n])));
 C("original_controller_pin",E.control_pins["controls/prepare_fourth_producers4_gate.py"].bytes===105575&&E.control_pins["controls/prepare_fourth_producers4_gate.py"].git_blob==="f92f128bfbb14262ddac78d2e08db7e7fdb293b9"&&E.control_pins["controls/prepare_fourth_producers4_gate.py"].sha256==="4ac20aeede99c46f93e9e0e5ab151ae039500f8b1ec0b135c87a79ab8d6a1698");
 C("root_control_original_schema",E.root_control_review_data.source_snapshot===E.original_snapshot&&E.root_control_review_data.status==="PASS"&&E.root_control_review_data.checks_failed===0&&E.root_control_review_data.blockers.length===0);
 C("boundary_dependency_control_retained",E.control_pins["controls/BOUNDARY_INTAKE.json"].bytes===10045&&f["review_bound385c_original.js"].includes('["BOUNDARY_INTAKE.json","boundary_intake_sha256"]'));
 for(const [p,pin] of Object.entries(E.control_pins))C("original_control_selected:"+p,E.required_members.includes(p)&&Number.isSafeInteger(pin.bytes)&&pin.bytes>0&&/^[0-9a-f]{64}$/.test(pin.sha256)&&/^[0-9a-f]{40}$/.test(pin.git_blob));
 for(const t of E.selected)for(const endpoint of t.endpoints){
  const text=t.full_public_types[endpoint],pin=t.full_type_pins[endpoint];
  C("full_type_pin:"+endpoint,eq(H(text),pin));
  C("source_audit_type_equality:"+endpoint,E.scope_expected.targets[t.target_index-1].expanded_audit_types[endpoint]===text&&E.scope_expected.targets[t.target_index-1].public_source_types[endpoint].slice(E.scope_expected.targets[t.target_index-1].public_source_types[endpoint].indexOf("\n")+1).trim()===text);
  C("actual_observed_axioms:"+endpoint,eq(t.original_accepted_observation.observed_axioms[endpoint],["Classical.choice","Quot.sound","propext"]));
 }
 C("original_imported_type_count",E.selected[0].original_accepted_observation.explicit_imported_types===2);
 C("trace_and_key_null",T.trace===null&&T.canonical_replay_key===null&&E.selected[0].original_accepted_observation.trace===null&&E.selected[0].original_accepted_observation.canonical_replay_key===null);
 C("zero_old_credit",T.old_builds===0&&T.old_replays===0&&O.old_module_builds===0&&O.old_module_replays===0);
 C("actual_custody_and_intake_unclaimed",T.status==="PENDING_ORIGINAL_BYTE_INTAKE"&&T.object===null&&T.accepted_module===null&&T.intake_review===null&&K.actual_intake_result===null&&K.actual_reusable_descriptors===null);
 C("truthful_raw_payload_pending",T.original_artifact_metadata.raw_payload_status===null&&Object.keys(T.original_artifact_metadata).length===7);
 C("chunk_only_stored_whole_absent",T.archive.path===null&&T.archive.git_blob===null&&T.archive.whole_blob_status==="ABSENT"&&T.archive.computed_git_blob===null);
 C("future_metadata_bindings_null",["chunks_manifest","file_manifest","transport_receipt","transport_controls"].every(k=>T.archive[k]===null));
 C("unchanged_agreed_bundle_local_name",K.consumer_archive_layout.transport_controls_local_file==="original-bound385c-transport-controls.json"&&K.consumer_archive_layout.transport_controls_carrier_path.endsWith("/transport/CONTROL_BUNDLE.json"));
 C("unchanged_agreed_descriptor_local_name",K.consumer_archive_layout.descriptor_local_file==="original_intake_descriptors/BOUND385C_INTAKE_BOUND.json");
 C("original_64MiB_archive_limit",K.read_plan.archive_limit===67108864&&E.archiveBytes<67108864&&I.storage.caps.archive_bytes===67108864);
 C("fixed_27_part_extent",K.read_plan.existing_carrier_chunk_reads===27&&K.read_plan.chunk_bytes===2097152&&K.read_plan.last_chunk_bytes===248070&&26*2097152+248070===E.archiveBytes);
 C("original_size_and_member_safety",K.read_plan.per_member_limit===67108864&&K.read_plan.total_expanded_limit===268435456&&K.read_plan.member_count_cap===263&&K.read_plan.carrier_file_cap===300&&K.read_plan.API_response_cap===16777216);
 C("selected_compressed_bound_explicit",K.read_plan.selected_compressed_member_max_bytes===2097152&&f["bounded_zip_bound385c.js"].includes("map.members[p].compressed_bytes<=PART"));
 C("actual_directory_still_pending",E.actual_directory_count===null&&E.actual_manifest_pin_count===null&&K.read_plan.complete_directory_members===null&&K.read_plan.manifest_pins===null&&E.observed_uploader_file_count===263);
 C("no_whole_archive_v8_buffer",K.read_plan.whole_archive_buffer_in_v8===false&&K.read_plan.sequential===true&&K.read_plan.checkpoint_after_each_chunk===true);
 C("original_endpoints_forbidden",K.read_plan.original_artifact_endpoint_requests===0&&K.read_plan.original_job_log_endpoint_requests===0);
 C("first_acquisition_contract",eq(I.storage.shared_storage_fields.original_artifact_acquisitions,{prior:0,current:1,total:1})&&eq(E.transport_request_template.original_artifact_acquisitions,{prior:0,current:1,total:1}));
 C("no_original_production_invocations",K.once_only.original_core_invocations===0&&K.once_only.storage_validator_invocations===0&&K.once_only.range_reader_original_invocations===0&&K.once_only.original_chunk_reads===0&&K.once_only.selected_original_inflations===0&&K.once_only.new_native_calls===0);
 for(const item of I.delta.files){
  const original=B[item.baseline_file],current=f[item.current_file];C("baseline_pin:"+item.current_file,eq(H(original),{bytes:item.baseline.bytes,sha256:item.baseline.sha256,git_blob:item.baseline.git_blob})&&item.baseline.api_git_blob===item.baseline.git_blob);
  C("current_pin:"+item.current_file,eq(H(current),item.current));
  let forward=original,inverse=current,forwardOK=true,inverseOK=true;
  for(const p of item.patches){if(forward.slice(p.offset_utf16,p.offset_utf16+p.before.length)!==p.before){forwardOK=false;break;}forward=forward.slice(0,p.offset_utf16)+p.after+forward.slice(p.offset_utf16+p.before.length);}
  for(const p of item.patches.slice().reverse()){if(inverse.slice(p.offset_utf16,p.offset_utf16+p.after.length)!==p.after){inverseOK=false;break;}inverse=inverse.slice(0,p.offset_utf16)+p.before+inverse.slice(p.offset_utf16+p.after.length);}
  C("whole_forward:"+item.current_file,forwardOK&&forward===current);C("whole_inverse:"+item.current_file,inverseOK&&inverse===original);
  let syntax=true;try{Function(current);}catch(_){syntax=false;}C("source_syntax_without_execution:"+item.current_file,syntax);
 }
 const stage=x=>x.slice(x.indexOf("  const receiptPins=[];"),x.indexOf("\n const FT="));
 const outer=x=>x.slice(x.indexOf(" for(const z of Z){"),x.indexOf(" const API="));
 C("unchanged_strict_accepted_stage_body",stage(f["review_bound385c_original.js"])===stage(B["review_physical2_original.js"]));
 C("unchanged_manifest_and_selected_identity_body",outer(f["review_bound385c_original.js"])===outer(B["review_physical2_original.js"]));
 C("unchanged_range_append_finish_inflate_bodies",f["bounded_zip_bound385c.js"].slice(f["bounded_zip_bound385c.js"].indexOf(" function append"))===B["bounded_zip_physical2.js"].slice(B["bounded_zip_physical2.js"].indexOf(" function append")));
 C("unchanged_generic_digest_factory",f["bound385c_archive_stream.js"].includes("const D=makeStreamingDigests();")&&!f["bound385c_archive_stream.js"].includes("makePhysical2StreamingDigests"));
 for(const pin of I.delta.unchanged_helpers)C("unchanged_helper:"+pin.file,eq(H(f[pin.file]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
 C("pako_exact_original_reviewed_identity",H(f["pako_inflate.min.js"]).git_blob==="587fbdd52115bb7d7215e0aeab5398280a4b1fdd");
 C("digest_exact_original_reviewed_identity",H(f["streaming_digests.js"]).git_blob==="61673f54bd6d6a12c1f616daebf82f2fbe972f58");
 C("new_bundle_metadata_fixtures_pass",I.fixtures.status==="PASS"&&I.fixtures.checks_passed===24&&I.fixtures.checks_failed===0&&I.fixtures.accepted_cases===1&&I.fixtures.rejected_cases===23&&I.fixtures.synthetic_metadata_only===true);
 C("fixtures_are_not_original_execution",I.fixtures.original_payload_reads===0&&I.fixtures.original_core_invocations===0&&I.fixtures.original_storage_validator_invocations===0&&I.fixtures.new_native_calls===0);
 const req=JSON.parse(I.activated_request),normalized=JSON.parse(JSON.stringify(req));for(const k of E.transport_request_freeze_fields)normalized[k]=E.transport_request_template[k];
 C("actual_frozen_request_only_allowed_changes",eq(normalized,E.transport_request_template)&&req.status==="FROZEN"&&req.root_control_review==="PASS"&&req.expected_activation_parent_sha==="83889158d9fd49329dc81eeb34fc1c2be4958db1");
 C("actual_root_binding_matches_helper_contract",req.root_control_review_evidence.commit==="b79f6630a980ac646fd71a008f48751770552fe9"&&req.root_control_review_evidence.git_blob==="bb2b1bec70d956f2e15272aa3f5336306917323a");
 C("fixed_planned_result_contract",K.planned_report.schema==="p196-bound385c-original-byte-intake-review-v1"&&K.planned_report.status==="ORIGINAL_BYTES_AND_THREE_NATIVE_RECEIPTS_VERIFIED"&&K.planned_report.checks_failed===0&&K.planned_report.blockers.length===0);
 const failed=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-bound385c-intake-preparation-static-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.id),original_core_invocations:0,original_storage_invocations:0,original_payload_reads:0,original_endpoint_requests:0,new_native_calls:0,qualification:"Static source/binding checks only; actual original byte intake remains uninvoked."};
}
