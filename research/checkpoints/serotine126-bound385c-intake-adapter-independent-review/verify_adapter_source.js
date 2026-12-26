function verifyBound385cAdapterSource(I,H){
 const checks=[],C=(id,p)=>checks.push({id,status:p===true?"PASS":"FAIL"});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),pin=s=>{const p=H.pin(s);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
 const f=I.files,d=I.delta,K=I.contract,E=I.expected,T=I.descriptor,M=I.manifest,F=I.fixtures;
 const core=f["review_bound385c_original.js"],storage=f["review_bound385c_chunk_storage.js"],range=f["bounded_zip_bound385c.js"],stream=f["bound385c_archive_stream.js"];
 C("four_exact_delta_cardinalities",eq(d.files.map(x=>x.patch_count),[78,33,7,17]));
 for(const x of d.files){
  const old=I.baseline[x.baseline_file],copy=f["baseline/"+x.baseline_file],current=f[x.current_file];
  C("baseline_origin_pin:"+x.current_file,eq(pin(old),{bytes:x.baseline.bytes,sha256:x.baseline.sha256,git_blob:x.baseline.git_blob}));
  C("baseline_local_copy:"+x.current_file,old===copy);
  C("current_complete_pin:"+x.current_file,eq(pin(current),x.current));
  C("patch_count:"+x.current_file,x.patches.length===x.patch_count);
  let fw=old,iv=current;
  for(const p of x.patches){C("forward_patch:"+x.current_file+":"+p.id,fw.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before);fw=fw.slice(0,p.offset_utf16)+p.after+fw.slice(p.offset_utf16+p.before.length);}
  C("whole_forward:"+x.current_file,fw===current);
  for(const p of x.patches.slice().reverse()){C("inverse_patch:"+x.current_file+":"+p.id,iv.slice(p.offset_utf16,p.offset_utf16+p.after.length)===p.after);iv=iv.slice(0,p.offset_utf16)+p.before+iv.slice(p.offset_utf16+p.after.length);}
  C("whole_inverse:"+x.current_file,iv===old);
  let ok=true;try{new Function(current);}catch(_){ok=false;}C("syntax_only_no_invocation:"+x.current_file,ok);
 }
 for(const x of d.unchanged_helpers){
  C("unchanged_helper_origin:"+x.file,f[x.file]===I.baseline[x.file]);
  C("unchanged_helper_full_pin:"+x.file,eq(pin(f[x.file]),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));
 }
 for(const x of M.files){
  const text=f[x.file],b=I.bindings[x.file];
  C("manifest_complete_file:"+x.file,typeof text==="string"&&eq(pin(text),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));
  C("manifest_api_git:"+x.file,b&&b.api_git_blob===x.git_blob&&b.git_blob_sha1===x.git_blob&&x.api_git_blob===x.git_blob&&x.commit===I.snapshot);
 }
 C("source_final_only_three_documentary_additions",I.sourceFinal.status==="ahead"&&I.sourceFinal.files.length===3&&I.sourceFinal.files.every(x=>x.status==="added")&&eq(I.sourceFinal.files.map(x=>x.filename.split("/").pop()).sort(),["CHECKPOINT.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json"]));
 C("source_snapshot_exact",I.snapshot==="bf756cce3f7cd74f0649666bac539e3624ae4872"&&M.source_snapshot===I.snapshot);
 const between=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);return i>=0&&j>i?s.slice(i,j):null;};
 const original=I.baseline["review_physical2_original.js"];
 for(const [name,a,b] of [
 ["strict_accepted_stage_loop","  const receiptPins=[];","\n const FT="],
 ["complete_manifest_and_selected_inflation_join"," for(const z of Z){"," const API="]
 ]){
  const x=between(core,a,b),y=between(original,a,b);C("nonempty_preserved_region:"+name,x!==null&&y!==null&&x.length>500);C("byte_exact_preserved_region:"+name,x===y);
 }
 const suffix=(s,m)=>{const n=s.indexOf(m);return n<0?null:s.slice(n);};
 const a=suffix(range," function append"),b=suffix(I.baseline["bounded_zip_physical2.js"]," function append");
 C("range_append_finish_inflate_nonempty",a!==null&&b!==null&&a.length>7000);
 C("range_append_finish_inflate_exact",a===b);
 C("single_storage_call_inside_core",(core.match(/reviewBound385cChunkStorage\(I,U\)/g)||[]).length===1);
 C("single_control_helper_call_inside_storage",(storage.match(/const controlReview=reviewBound385cTransportControls\(I,U,S,F,R\)/g)||[]).length===1);
 C("synthetic_fixture_calls_only_metadata_helper",!f["verify_transport_control_fixtures.js"].includes("reviewBound385cOriginalPartial(")&&!f["verify_transport_control_fixtures.js"].includes("reviewBound385cChunkStorage("));
 C("original_identity_fixed",E.run===51857840855&&E.attempt===1&&E.job===160325600517&&E.head==="ceaae934209136d085852bcdb626d093d3f97d5a"&&E.artifact===17876905939&&E.archiveBytes===54774022&&E.archiveSHA==="46ad41f8cec4df4c6240c5627ebb11a7c54eecde393f5238325087662c83ec08");
 C("saved_original_record_not_refetched",E.original_evidence.commit==="f3f065aa9a913bd7a76ad2c43a4441e46ba1f23d"&&E.original_evidence.path.endsWith("/run-51857840855-1/ORIGINAL_PARTIAL_ACCEPTANCE.json")&&core.includes("immutable_original_observation_file")&&core.includes("OE.api_git_blob===E.original_evidence.git_blob"));
 C("correct_original_record_fields",core.includes("I.originalAcceptance.head===E.head")&&core.includes("I.originalAcceptance.run_attempt===1")&&core.includes("S.source_commit===I.originalAcceptance.source_snapshot"));
 C("original_scope_three_six_nine",E.scope_expected.targets.length===3&&E.scope_expected.new_module_count===3&&E.scope_expected.new_endpoint_count===6&&E.scope_expected.new_native_stage_count===9);
 C("only_bound_accepted_partition",E.selected.length===1&&E.accepted_module_count===1&&E.accepted_endpoint_count===2&&E.completed_successful_stages===3&&E.failed_stage_count===1&&E.unattempted_module_count===1&&E.original_cohort_status==="FAILED");
 C("native_four_receipt_partition_guard",core.includes('N.receipts.length===4&&N.receipts.slice(0,3).every(x=>x.status==="PASS")')&&core.includes("N.receipts[3]"));
 C("selected_bound_module_index",E.selected[0].target_index===1&&E.selected[0].module==="P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts"&&E.selected[0].endpoints.length===2);
 C("failed_forward_exact_index",E.failed_target.target_index===2&&E.failed_target.target.module==="P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure"&&E.failed_target.original_stage_observation.name==="02-compile"&&E.failed_target.original_stage_observation.returncode===1);
 C("unattempted_q9_exact_index",E.unattempted_target.target_index===3&&E.unattempted_target.target.module==="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNinePhysical"&&E.unattempted_target.original_observation.status==="NOT_ATTEMPTED_AFTER_PRIOR_FAILURE");
 C("failed_forward_no_object_replay_audit",["object","accepted_module","replay","audit"].every(k=>E.failed_target[k]===null));
 C("unattempted_q9_no_native_credit",["object","accepted_module","compile","replay","audit"].every(k=>E.unattempted_target[k]===null));
 C("failed_original_diagnostic_only",core.includes('fl.content.includes("unused variable \x60ha\x60")')&&core.includes('fl.content.includes("maximum number of heartbeats (4000000)")')&&core.includes('!fl.content.includes("INTERNAL PANIC: out of memory")'));
 C("failed_forward_log_digest_fixed",E.failed_target.original_stage_observation.log_sha256==="8a2d5f0a6a109b985128c3cb989ca4daedfac8c0143ffe80f2f2625e66970fa5");
 C("no_later_accepted_forward_q9_substitution",E.all_target_sources[E.failed_target.target.module]==="bcce7fcbb3cb3e14cd2635ea475c38eca045ab47cac8cb60764ad3e0a54795b3"&&E.all_target_sources[E.unattempted_target.target.module]==="af525a4969fbf704d7de63046f2e468726bd84e17172b3d768bccfdd91327dc7");
 C("required48_unique_exact",E.required_members.length===48&&new Set(E.required_members).size===48&&eq(E.required_members,K.required_member_paths));
 C("required_absent23_unique_exact",E.required_absent_members.length===23&&new Set(E.required_absent_members).size===23&&eq(E.required_absent_members,K.required_absent_paths));
 C("no_required_absent_overlap",E.required_members.every(p=>!E.required_absent_members.includes(p)));
 C("only_bound_binary_selected",E.required_members.filter(p=>p.endsWith(".olean")).length===1&&E.required_members.includes(E.selected[0].members.object));
 C("all_three_original_inputs_preserved",Object.keys(E.all_target_sources).length===3&&E.scope_expected.targets.every(t=>E.all_target_sources[t.module]===t.source_sha256));
 C("nine_original_modules_eighteen_files",E.old_project_modules.length===9&&E.scope_expected.selected_old_modules.length===9&&core.includes("D.source_object_files===18"));
 C("original_boundary_context_retained",E.old_project_modules.some(x=>x.module.endsWith(".GrowingNineUpperCutBoundary")&&x.object.sha256==="402d712d3aad4bda63c12d561de637c77b34454b4a38b80392608b2d4b3d9853")&&core.includes('["BOUNDARY_INTAKE.json","boundary_intake_sha256"]'));
 for(const [path,p]of Object.entries(E.control_pins))C("control_pin_selected:"+path,E.required_members.includes(path)&&Number.isSafeInteger(p.bytes)&&p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256)&&/^[0-9a-f]{40}$/.test(p.git_blob));
 const t=E.selected[0],accepted=t.original_accepted_observation,target=E.scope_expected.targets[0];
 C("accepted_object_expected_pin",t.object.bytes===1640208&&t.object.sha256==="baa931c10fa75bb971ee7af150b36cc6177c202d7025eeac37d76fdf225e4c71"&&eq(T.expected_object_from_original_acceptance,t.object)&&t.object.bytes<=2097152);
 C("native_head_vs_source_packet_vs_author_origin",accepted.source_commit===E.head&&accepted.original_source_packet_commit===E.original_snapshot&&E.original_snapshot==="c196d5490dce687e6aec215b09433d13973da474"&&t.source.origin_commit==="385c708518f2f16b23a414b3a678b5b298a2a1a7");
 C("original_bound_source_audit_pins",eq({bytes:t.source.bytes,sha256:t.source.sha256,git_blob:t.source.git_blob},T.expected.source)&&eq({bytes:t.audit.bytes,sha256:t.audit.sha256,git_blob:t.audit.git_blob},T.expected.audit));
 C("genuine_prior_math_review_copied_exact",t.original_source_api_review.commit==="35cf034b8ec984af49e07406922f2ded15846efb"&&["bytes","sha256","git_blob"].every(k=>t.original_source_api_review[k]===t.source_api_review[k]));
 C("descriptor_module_expected_exact",eq(T.expected,JSON.parse(f["EXPECTED_MODULE_BINDING.json"])));
 for(const ep of t.endpoints){
  C("full_type_pin:"+ep,eq(pin(t.full_public_types[ep]),t.full_type_pins[ep]));
  C("full_type_source_audit_preserved:"+ep,target.public_source_types[ep].slice(target.public_source_types[ep].indexOf("\n")+1).trim()===t.full_public_types[ep]&&target.expanded_audit_types[ep]===t.full_public_types[ep]&&T.expected_full_public_types[ep]===t.full_public_types[ep]);
  C("original_endpoint_axiom_set:"+ep,eq(accepted.observed_axioms[ep],["Classical.choice","Quot.sound","propext"]));
 }
 C("null_trace_key_no_ledger",accepted.trace===null&&accepted.canonical_replay_key===null&&accepted.ledger_written===false&&T.trace===null&&T.canonical_replay_key===null);
 C("pending_descriptor_honest",T.status==="PENDING_ORIGINAL_BYTE_INTAKE"&&T.object===null&&T.accepted_module===null&&T.intake_review===null&&T.original_artifact_metadata.raw_payload_status===null);
 C("whole_cohort_not_accepted",T.original_cohort_status==="FAILED"&&T.cohort_receipt===null&&T.partial_cohort_evidence.full_cohort_acceptance===null);
 C("whole_zip_not_stored",T.archive.path===null&&T.archive.git_blob===null&&T.archive.whole_blob_status==="ABSENT"&&T.archive.computed_git_blob===null&&T.archive.local_file_role==="RECONSTRUCTED_EVIDENCE_NAME_ONLY");
 C("future_result_unclaimed",K.actual_intake_result===null&&K.actual_reusable_descriptors===null&&E.actual_carrier===null&&E.actual_intake===null);
 C("chunk_layout_exact",26*2097152+248070===54774022&&K.read_plan.existing_carrier_chunk_reads===27&&K.read_plan.last_chunk_bytes===248070);
 C("historical_bounds_exact",K.read_plan.archive_limit===67108864&&K.read_plan.per_member_limit===67108864&&K.read_plan.total_expanded_limit===268435456&&K.read_plan.member_count_cap===263&&K.read_plan.carrier_file_cap===300&&K.read_plan.API_response_cap===16777216);
 C("selected_compressed_bound_added",range.includes("map.members[p].compressed_bytes<=PART")&&K.read_plan.selected_compressed_member_max_bytes===2097152&&K.read_plan.selected_member_max_bytes===2097152);
 C("stream_checks_each_part_before_global_update",stream.indexOf('need(sha256===pin.sha256&&git_blob===pin.git_blob')<stream.indexOf("D.update(state.sha_state,part)")&&stream.includes("pin.index===i&&pin.offset===i*PART&&pin.bytes===length"));
 C("stream_git_header_and_map_identity",stream.includes('U.utf8encode("blob 54774022\\0")')&&stream.includes("actual.git_blob===state.expected_git_blob")&&stream.includes("actual.sha256===SHA"));
 C("stream_final_count_and_state",stream.includes("!state.finished&&state.bytes===BYTES&&state.next_index===COUNT&&state.receipts.length===COUNT")&&stream.includes("state.finished=true"));
 C("stream_no_full_archive_allocation",!stream.includes("new Uint8Array(BYTES)")&&!stream.includes("indexZip(")&&K.read_plan.whole_archive_buffer_in_v8===false);
 C("bounded_header_tail",range.includes("HEADER=30+65535+65535")&&range.includes("state.tail=Array.from(bytes.subarray(Math.max(0,bytes.length-HEADER)))"));
 C("central_directory_final_part_fail_closed",range.includes('need(central>=base,"CENTRAL_DIRECTORY_NOT_IN_FINAL_BOUNDED_PART")')&&K.read_plan.tail_limitation.includes("no whole archive fallback"));
 C("zip_complete_local_central_join",range.includes('state.cursor.offset===central')&&range.includes('"CENTRAL_LOCAL_JOIN"')&&range.includes('"COMPLETE_DIRECTORY"')&&range.includes('"OVERLAPPING_ZIP_MEMBERS"'));
 C("zip_data_descriptor_checked",range.includes('"DATA_DESCRIPTOR_BINDING"')&&range.includes("state.verified_data_descriptors.push"));
 C("zip_member_types_and_caps",range.includes("[0,0o100000].includes(type)")&&range.includes("length<=MAX_MEMBER")&&range.includes("total<=MAX_TOTAL"));
 C("selected_inflate_is_bounded",range.includes("chunkSize:65536")&&range.includes("count<=e.bytes")&&range.includes("e.bytes<=PART")&&range.includes('"SELECTED_MEMBER_DIGEST"'));
 C("selected_sha_git_crc_all_checked",range.includes("actual.sha256===e.sha256&&actual.git_blob===e.git_blob&&actual.crc32===e.crc32"));
 C("exact_four_bundle_paths",storage.includes('paths.length===4&&eq(Object.keys(B.files).sort(),paths.slice().sort())'));
 C("bundle_canonical_base64_checked",storage.includes('Noncanonical or oversized transport-control content')&&storage.includes('&15)===0')&&storage.includes('&3)===0')&&storage.includes('x.content.length===4*Math.ceil(x.bytes/3)'));
 C("bundle_utf8_and_all_three_pins",storage.includes('decoded[path]=U.utf8decode(raw)')&&storage.includes('raw.length===x.bytes&&U.sha256(raw)===x.sha256&&git(raw)===x.git_blob'));
 C("only_four_freeze_fields",eq(E.transport_request_freeze_fields,["status","root_control_review","root_control_review_evidence","expected_activation_parent_sha"])&&storage.includes('eq(normalized,template)'));
 C("bundle_exact_producer_request_template",eq(E.transport_request_template,I.producerReview.original_request));
 for(const role of ["controller","expected_head_hook","workflow_template"]){const p=I.producerReview.roles[role];C("genuine_producer_control_pin:"+role,eq(E.transport_controls[p.path],{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 C("producer_storage_contract_identity",eq(K.producer.storage_contract,I.producerReview.roles.storage_contract)&&eq(pin(I.storageContract),{bytes:6865,sha256:"1137eaab95f20e7dfaae534af06c059d84b838351ebca82f81c5e5d25411a8ef",git_blob:"d5e6d4ddce62439a7863b86502159dd1211ff47f"}));
 C("producer_module_dictionary_identity",eq(pin(f["EXPECTED_MODULE_BINDING.json"]),{bytes:I.producerReview.roles.expected_module_binding.bytes,sha256:I.producerReview.roles.expected_module_binding.sha256,git_blob:I.producerReview.roles.expected_module_binding.git_blob}));
 C("exact_four_api_records",storage.includes('["activation-commit.json","original-run.json","original-job.json","original-artifact.json"]')&&storage.includes('eq(Object.keys(I.transportApiFiles).sort(),names.slice().sort())'));
 C("activation_parent_bound",storage.includes("activation.parents.length===1&&activation.parents[0].sha===request.expected_activation_parent_sha"));
 C("original_api_failure_partition",storage.includes('run.conclusion==="failure"')&&storage.includes('job.conclusion==="failure"')&&storage.includes("artifact.digest===\"sha256:\"+E.archiveSHA"));
 C("inventory_300_accounting",263+35+2===300&&storage.includes("Object.keys(F.files).length===I.map.member_count+35&&Object.keys(F.files).length+2<=300"));
 C("first_acquisition_exact",eq(E.transport_request_template.original_artifact_acquisitions,{prior:0,current:1,total:1})&&storage.includes("eq(request.original_artifact_acquisitions,{prior:0,current:1,total:1})"));
 C("fixture_record_not_runtime_evidence",F.synthetic_metadata_only===true&&F.original_payload_reads===0&&F.original_core_invocations===0&&F.original_storage_validator_invocations===0&&F.new_native_calls===0);
 C("author_fixture_summary_self_consistent",F.status==="PASS"&&F.checks.length===24&&F.checks_passed===24&&F.checks_failed===0&&F.accepted_cases===1&&F.rejected_cases===23&&F.checks.every(x=>x.status==="PASS"&&x.actual===x.expected));
 for(const x of F.checks)C("fixture_case_present_in_source:"+x.id,f["verify_transport_control_fixtures.js"].includes('["'+x.id+'"')&&((x.expected==="ACCEPT"&&x.failed_checks.length===0&&x.error===null)||(x.expected==="REJECT"&&(x.failed_checks.length>0||typeof x.error==="string"))));
 const author=JSON.parse(f["STATIC_CHECKS.json"]);
 C("author_static_95_not_reexecuted",author.checks_passed===95&&author.checks_failed===0&&author.checks.length===95&&author.checks.every(x=>x.status==="PASS"));
 const rb=JSON.parse(f["PUBLICATION_READBACK.json"]);
 C("author_complete_readbacks_24_recorded",rb.readback_count===24&&rb.complete_readbacks.length===24&&rb.complete_readbacks.every(x=>x.complete_content_equal&&x.git_blob===x.api_git_blob));
 C("author_readback_source_snapshot",rb.source_snapshot===I.snapshot&&rb.comparison.all_added===true&&rb.comparison.no_existing_path_changed===true);
 C("preparation_baseline_not_execution_claim",K.baseline.status==="PHYSICAL2_PREPARATION_UNINVOKED"&&K.baseline.commit===d.baseline.commit);
 C("no_original_calls_in_review_input",I.original_core_invocations===0&&I.original_storage_invocations===0&&I.original_chunk_reads===0&&I.original_payload_reads===0&&I.new_native_calls===0);
 return {schema:"p196-independent-bound385c-adapter-static-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,blockers:checks.filter(x=>x.status!=="PASS").map(x=>x.id),original_core_invocations:0,original_storage_invocations:0,original_chunk_reads:0,original_payload_reads:0,synthetic_validator_invocations:0,new_native_calls:0,qualification:"Independent static source/pin/delta checks only. Candidate validators and fixture functions were not invoked."};
}
