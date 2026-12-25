"use strict";
function verifyPhysical2IntakePreparation(I,U,D){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id,status:p===true?"PASS":"FAIL"});
 const pin=s=>{const b=U.utf8encode(s),g=D.gitCreate(b.length);D.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
 const E=I.expected,K=I.contract,T=I.templates,L=I.delta,F=I.files,O=JSON.parse(I.observation.content),SO=O.original_records.R95_FOURTH_PRODUCERS4_STAGE;
 C("fixed_original",E.run===51839752268&&E.job===160267540075&&E.head==="7084813533708d37413d5c382a9edd5e2855d508"&&E.archiveBytes===77848984&&E.artifact===17870281657&&E.archiveSHA==="a492fb6968a34b740af54a99a093bb80f3e2e56665e30254a6781b13285b4a2f");
 C("complete_saved_observation",eq(pin(I.observation.content),{bytes:316859,sha256:"ac6d9997f87844374aba14eeaef34975716c85fa05aa3bb5a8661423fb2a80e1",git_blob:"c89da14806339f7308503e60a8ff77e6daa7ee15"}));
 C("observation_identity",O.run_id===E.run&&O.job_id===E.job&&O.attempt===1&&O.activation===E.head&&O.source_snapshot===E.original_snapshot);
 C("complete_frozen_scope",eq(E.scope_expected,O.scope));
 C("saved_artifact_metadata",eq(K.required_original_metadata.artifact,O.original_artifact_metadata.artifacts.find(x=>x.id===E.artifact)));
 C("saved_failed_job_metadata",eq(K.required_original_metadata.job,O.terminal_jobs.jobs.find(x=>x.id===E.job))&&K.required_original_metadata.job.conclusion==="failure");
 C("failed_cohort_preserved",K.original.conclusion==="failure"&&E.original_cohort_status==="FAILED"&&K.original_evidence_semantics.whole_cohort==="FAILED");
 C("original_receipt_custody_pending",E.actual_original_receipt_bytes===null&&E.actual_intake===null&&K.actual_intake_result===null&&K.actual_reusable_descriptors===null);
 C("two_selected_targets",E.selected.length===2&&I.moduleExpected.modules.length===2&&T.templates.length===2);
 C("six_success_one_failure",SO.length===7&&SO.slice(0,6).every(x=>x.status==="PASS")&&SO[6].status==="FAILED"&&K.original_evidence_semantics.planned_stages===9);
 C("eight_old_imports",E.old_project_modules.length===8&&eq(E.old_project_modules.map(x=>x.module),E.scope_expected.selected_old_modules));
 for(let i=0;i<2;i++){
  const t=E.selected[i],m=I.moduleExpected.modules[i],a=O.accepted_modules[i],d=T.templates[i],s=O.scope.targets[i];
  C("original_accepted_record:"+i,eq(t.original_accepted_observation,a)&&eq(a,O.original_records.R95_FOURTH_PRODUCERS4_MODULE_ACCEPTED[i]));
  C("original_stages:"+i,eq(t.original_stage_observations,SO.slice(3*i,3*i+3)));
  C("standard_expected_shape:"+i,eq(Object.keys(m).sort(),["module","run_id","run_attempt","source_commit","original_source_packet_commit","target_index","source","audit","imports","source_imports","endpoints"].sort()));
  C("native_identity:"+i,m.module===t.module&&m.run_id===E.run&&m.run_attempt===1&&m.source_commit===E.head&&m.original_source_packet_commit===E.original_snapshot&&m.target_index===i+1);
  C("authored_origins_retained:"+i,t.source.origin_commit===s.source_origin_commit&&t.source.origin_path===s.source_origin_path&&t.source.native_snapshot===E.original_snapshot&&t.audit.origin_commit===s.audit_origin_commit&&t.audit.origin_path===s.audit_origin_path);
  C("source_pin:"+i,eq(m.source,{bytes:t.source.bytes,sha256:t.source.sha256,git_blob:t.source.git_blob}));
  C("audit_pin:"+i,eq(m.audit,{bytes:t.audit.bytes,sha256:t.audit.sha256,git_blob:t.audit.git_blob}));
  C("original_object_expected_not_acquired:"+i,eq(t.object,a.object)&&d.object===null&&eq(d.expected_object_from_original_acceptance,a.object));
  C("imports_endpoints:"+i,eq(m.imports,s.imports)&&eq(m.source_imports,s.source_imports)&&eq(m.endpoints,s.endpoints));
  C("exact_review_descriptor:"+i,eq(t.source_api_review,s.review)&&eq(E.control_pins["controls/"+s.review.local_file],{commit:s.review.commit,path:s.review.path,bytes:s.review.bytes,sha256:s.review.sha256,git_blob:s.review.git_blob}));
  C("trace_key_null:"+i,a.trace===null&&a.canonical_replay_key===null&&d.trace===null&&d.canonical_replay_key===null);
  C("zero_old_native:"+i,a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0);
  C("pending_descriptor:"+i,d.schema==="p196-r95-original-standalone-module-intake-v1"&&d.status==="PENDING_ORIGINAL_BYTE_INTAKE"&&eq(d.expected,m)&&d.original_cohort_status==="FAILED"&&d.cohort_receipt===null);
  C("pending_actual_receipt_fields:"+i,d.original_artifact_metadata.raw_payload_status===null&&["intake_review","accepted_module","stage_receipts","stage_logs","stage_started","manifest","source_member","audit_member","object"].every(k=>d[k]===null));
  C("absent_whole_blob:"+i,d.archive.path===null&&d.archive.git_blob===null&&d.archive.whole_blob_status==="ABSENT"&&d.archive.commit===null&&d.archive.computed_git_blob===null&&d.archive.local_file_role==="RECONSTRUCTED_EVIDENCE_NAME_ONLY");
  C("consumer_incompatibility_disclosed:"+i,d.consumer_limitations[0].legacy_64MiB_reader_compatible===false&&d.consumer_limitations[0].current_Boundary_only_dispatch_compatible===false);
  for(const fqn of t.endpoints){
   C("full_type_pin:"+fqn,eq(pin(t.full_public_types[fqn]),t.full_type_pins[fqn]));
   C("full_type_saved_scope:"+fqn,s.public_source_type.slice(s.public_source_type.indexOf("\n")+1).trim()===t.full_public_types[fqn]&&a.explicit_imported_types===1);
   C("exact_original_axioms:"+fqn,eq(a.observed_axioms[fqn],["Quot.sound","propext"]));
  }
  for(let k=0;k<3;k++)C("receipt_expectation:"+i+":"+k,t.members.stages[k].sha256===a.stage_receipts[k].sha256&&a.stage_receipts[k].name===SO[3*i+k].name&&d.original_receipt_digest_expectations[k].sha256===a.stage_receipts[k].sha256);
 }
 const t0=E.selected[0],t1=E.selected[1],ft=E.failed_target;
 C("same_run_dependency",t1.imports.includes(t0.module)&&t1.original_stage_observations.every(x=>eq(x.direct_dependency_bindings[t0.module],t0.object)));
 C("failed_target_original_scope",eq(ft.target,O.unaccepted_module)&&eq(ft.target,O.scope.targets[2]));
 C("failed_original_stage",eq(ft.original_stage_observation,SO[6])&&SO[6].name==="03-compile"&&SO[6].failure==="integrity: AssertionError: "&&SO[6].log_sha256==="cf6e327209e0b84b54d21e7f94dee3b0dbcb5dc178deaef11d95b6585d4c47e5");
 C("failed_object_and_later_stages_null",["object","accepted_module","replay","audit","original_receipt_file_sha256"].every(k=>ft[k]===null)&&SO[6].object_hashes_before[ft.target.module]===null&&SO[6].object_hashes_after[ft.target.module]===null);
 C("all_original_sources_unchanged",eq(E.all_target_sources,SO[0].source_hashes_before)&&SO.every(x=>eq(x.source_hashes_before,E.all_target_sources)&&eq(x.source_hashes_after,E.all_target_sources)));
 C("57_selected_original_members",E.required_members.length===57&&new Set(E.required_members).size===57&&eq(K.required_member_paths,E.required_members));
 C("12_required_absences",E.required_absent_members.length===12&&new Set(E.required_absent_members).size===12&&eq(K.required_absent_paths,E.required_absent_members));
 C("failure_members_preserved",E.required_members.includes("phase-execute-failure.json")&&E.required_members.includes("stages/03-compile.json")&&E.required_absent_members.includes("accepted-targets.json")&&E.required_absent_members.includes("stages/03-replay.json")&&E.required_absent_members.includes("stages/03-audit.json"));
 C("reported_carrier_known_intake_pending",E.actual_carrier==="5117ae33fb17c08a5c3da2aaebc6108ffb577dc7"&&K.carrier.commit===E.actual_carrier&&K.carrier.status==="ROOT_OBSERVED_PENDING_INDEPENDENT_BYTE_INTAKE");
 C("reported_directory_separate_from_independent",K.carrier.reported_original_member_count===234&&K.carrier.reported_manifest_pin_count===233&&E.observed_uploader_file_count===234&&E.actual_directory_count===null&&K.carrier.independent_complete_directory===null);
 C("explicit_archive_fixed_cap",K.read_plan.archive_limit===77848984&&K.read_plan.archive_limit_mode==="EXACT_FIXED_PHYSICAL2_CASE_ONLY"&&K.producer.caps.archive_bytes===77848984);
 C("unchanged_member_expanded_chunk_caps",K.read_plan.per_member_limit===67108864&&K.read_plan.total_expanded_limit===268435456&&K.read_plan.chunk_bytes===2097152&&K.read_plan.API_response_cap===16777216);
 C("fixed_count_caps",K.read_plan.member_count_cap===240&&K.read_plan.carrier_file_cap===292&&K.producer.caps.zip_members===240&&K.producer.caps.carrier_files===292);
 C("38_part_geometry",37*2097152+254360===77848984&&K.read_plan.existing_carrier_chunk_reads===38&&K.read_plan.last_chunk_bytes===254360);
 C("no_whole_buffer_or_original_endpoints",K.read_plan.whole_archive_buffer_in_v8===false&&K.read_plan.original_artifact_endpoint_requests===0&&K.read_plan.original_job_log_endpoint_requests===0&&K.read_plan.sequential===true);
 C("all_original_invocation_counters_zero",["original_core_invocations","storage_validator_invocations","range_reader_original_invocations","original_chunk_reads","selected_original_inflations","new_native_calls","old_validator_reruns"].every(k=>K.once_only[k]===0));
 C("root_review_activation_pending",K.root_review===null&&K.activation===null);
 for(const [path,p]of Object.entries(K.code_pins)){
  C("complete_code_identity:"+path,eq(pin(F[path]),p));
  let valid=true;try{Function(F[path]);}catch(e){valid=false;}
  C("syntax_only:"+path,valid);
 }
 C("generic_digest_unchanged",pin(F["streaming_digests.js"]).git_blob==="61673f54bd6d6a12c1f616daebf82f2fbe972f58"&&F["streaming_digests.js"].includes("const MAX_INPUT=64*1024*1024+64;"));
 C("utilities_unchanged",pin(F["evidence_utilities.js"]).git_blob==="fb80edaead9cea7cff371536cb92a3496dd10db5");
 C("pako_unchanged",pin(F["pako_inflate.min.js"]).git_blob==="587fbdd52115bb7d7215e0aeab5398280a4b1fdd");
 function seq(role,original,revised,edits){
  let s=original;
  for(const e of edits){const match=s.slice(e.offset_before,e.offset_before+e.before.length)===e.before;C(role+"_forward:"+e.id,match);if(!match)throw Error(role+" forward "+e.id);s=s.slice(0,e.offset_before)+e.after+s.slice(e.offset_before+e.before.length);}
  C(role+"_whole_forward",s===revised);s=revised;
  for(const e of [...edits].reverse()){const match=s.slice(e.offset_before,e.offset_before+e.after.length)===e.after;C(role+"_inverse:"+e.id,match);if(!match)throw Error(role+" inverse "+e.id);s=s.slice(0,e.offset_before)+e.before+s.slice(e.offset_before+e.after.length);}
  C(role+"_whole_inverse",s===original);
 }
 seq("core",I.baseline.core,F["review_physical2_original.js"],L.core.substitutions);
 seq("range",I.baseline.range,F["bounded_zip_physical2.js"],L.range.substitutions);
 seq("fixed_digest",F["streaming_digests.js"],F["physical2_streaming_digests.js"],L.fixed_digest.substitutions);
 let s=I.baseline.storage;
 for(const e of L.storage.substitution_groups){
  C("storage_group:"+e.id,e.positions_before.length===e.count&&s.split(e.before).length-1===e.count);
  for(const [i,p]of e.positions_before.map((p,i)=>[i,p]).reverse()){
   const match=s.slice(p,p+e.before.length)===e.before;C("storage_forward:"+e.id+":"+i,match);if(!match)throw Error("storage forward "+e.id);s=s.slice(0,p)+e.after+s.slice(p+e.before.length);
  }
 }
 C("storage_whole_forward",s===F["review_physical2_chunk_storage.js"]);
 for(const e of [...L.storage.substitution_groups].reverse()){
  for(const [i,p]of e.positions_before.map((p,i)=>[i,p+i*(e.after.length-e.before.length)]).reverse()){
   const match=s.slice(p,p+e.after.length)===e.after;C("storage_inverse:"+e.id+":"+i,match);if(!match)throw Error("storage inverse "+e.id);s=s.slice(0,p)+e.before+s.slice(p+e.after.length);
  }
 }
 C("storage_whole_inverse",s===I.baseline.storage);
 C("exact_delta_counts",L.core.substitutions.length===35&&L.range.substitutions.length===4&&L.fixed_digest.substitutions.length===2&&L.storage.groups===23&&L.storage.total_occurrences===34);
 const stream=F["physical2_archive_stream.js"],reader=F["bounded_zip_physical2.js"],storage=F["review_physical2_chunk_storage.js"],core=F["review_physical2_original.js"];
 C("fixed_cumulative_digest_cap",F["physical2_streaming_digests.js"].includes("const MAX_INPUT=77848984+64;")&&F["physical2_streaming_digests.js"].includes("size<=64*1024*1024"));
 C("fixed_stream_uses_case_factory",stream.includes("const D=makePhysical2StreamingDigests();")&&stream.includes('D.update(git,U.utf8encode("blob 77848984\\0"))')&&stream.includes('const git=D.create("sha1")'));
 C("fixed_stream_full_identity",stream.includes(E.archiveSHA)&&stream.includes("29caebf7f568997c276150498ee38520fa7759f2")&&stream.includes("COUNT=38,LAST=254360"));
 C("fixed_stream_part_identity",stream.includes("D.gitCreate(part.length)")&&stream.includes("sha256===pin.sha256&&git_blob===pin.git_blob")&&stream.includes("state.next_index===COUNT"));
 C("fixed_reader_member_cap_separate",reader.includes("MAX_ARCHIVE=77848984,MAX_MEMBER=64*1024*1024")&&reader.includes("length<=MAX_MEMBER")&&reader.includes("CENTRAL_DIRECTORY_NOT_IN_FINAL_BOUNDED_PART"));
 C("storage_exact_provenance",storage.includes("p196-physical2-chunk-only-storage-v1")&&storage.includes("{prior:0,current:1,total:1}")&&storage.includes("v.storage_provenance,S.storage_provenance"));
 C("core_failed_cohort_strict",core.includes('N.status==="FAILED"')&&core.includes("INTERNAL PANIC: out of memory")&&core.includes('phase.message==="03-compile failed; actual evidence retained"'));
 C("wrapper_name_only_projection",core.includes("delete projected.name")&&core.includes("delete savedFailure.name")&&core.includes('!Object.prototype.hasOwnProperty.call(fr,"name")'));
 C("same_run_dependency_receipts",core.includes("same_run_earlier_accepted_dependency:")&&core.includes("eq(earlierAccepted.stage_receipts,N.receipts.slice"));
 C("failed_target_null_no_new_credit",core.includes("FT.object===null&&FT.accepted_module===null&&FT.replay===null&&FT.audit===null")&&core.includes('original_cohort_status:"FAILED"'));
 const failed=checks.filter(x=>x.status!=="PASS");
 return{schema:"p196-physical2-intake-preparation-static-checks-v1",status:failed.length?"FAILED":"PREPARATION_STATIC_PASS_ORIGINAL_INTAKE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.id),checks,original_core_invocations:0,original_storage_validator_invocations:0,original_payload_reads:0,original_log_endpoint_requests:0,native_calls:0,scope:"Source identities, full deltas, saved native observations, pending descriptor contracts. Syntax parsing only; no original stream, range reader, storage validator, or native validator invocation."};
}

