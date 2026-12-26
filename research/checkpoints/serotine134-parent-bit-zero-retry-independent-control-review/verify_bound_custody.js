function verifyBoundSixZero(I,H){
 const checks=[];const ck=(id,pass,detail={})=>checks.push({id,pass:!!pass,detail});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sig=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.git_blob_sha1});
 const diff=(a,b,path="")=>equal(a,b)?[]:a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)?[...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>diff(a[k],b[k],path+"/"+k)):[{path,before:a,after:b}];
 const apply=(s,p,id)=>{ck(id+"_one_before",s.split(p.before).length===2);const out=s.replace(p.before,p.after);ck(id+"_inverse",out.replace(p.after,p.before)===s);return out;};
 let mid=apply(I.baseline_controller.content,I.carrier_delta.controller_patch,"carrier_INPUT_PINS");
 let fin=apply(mid,I.intake_delta.controller_patch,"genuine_intake_INPUT_PINS");
 ck("two_patch_full_controller_equality",fin===I.controller.content);
 ck("carrier_controller_pin",equal(H(mid),sig(I.intake_delta.controller_before)));
 ck("bound_controller_pin",equal(H(fin),sig(I.intake_delta.controller_after)));
 ck("both_patches_only_input_constants",[I.carrier_delta.controller_patch,I.intake_delta.controller_patch].every(p=>p.before.startsWith("INPUT_PINS={")&&p.after.startsWith("INPUT_PINS={")));
 ck("runtime_regions_unchanged_by_complete_inverse",fin.replace(I.intake_delta.controller_patch.after,I.intake_delta.controller_patch.before).replace(I.carrier_delta.controller_patch.after,I.carrier_delta.controller_patch.before)===I.baseline_controller.content);
 ck("workflow_exact",I.workflow.content===I.baseline_workflow.content);
 for(const [name,r]of Object.entries(I.records)){ck(name+"_full_readback_pin",equal(H(r.content),r.pin)&&r.api_git_blob===r.pin.git_blob);}
 const frames=[...I.carrier_delta.metadata_frames,...I.intake_delta.metadata_frames,...I.final_delta.frames];
 for(let j=0;j<frames.length;j++){
   const f=frames[j];ck("frame_"+j+"_before_hash",equal(H(f.before),sig(f.before_pin)));ck("frame_"+j+"_after_hash",equal(H(f.after),sig(f.after_pin)));
 }
 for(const f of I.intake_delta.metadata_frames){
   const n=f.path.split("/").pop(),r=I.core_records[n];if(r)ck("intake_frame_current_"+n,f.after===r.content);
   const c=I.carrier_delta.metadata_frames.find(x=>x.path.endsWith("/"+f.path));
   if(c)ck("carrier_to_intake_continuity_"+n,c.after===f.before);
 }
 const fd=[];
 for(const f of I.final_delta.frames){
   const n=f.path.split("/").pop(),r=I.final_records[n],b=I.core_records[n];
   ck("final_frame_current_"+n,!!r&&r.content===f.after);if(b)ck("final_frame_before_"+n,b.content===f.before);
   const d=diff(JSON.parse(f.before),JSON.parse(f.after));fd.push(...d.map(x=>({...x,file:n})));
   ck("final_null_to_core_only_"+n,d.every(x=>x.before===null&&x.after===I.core));
 }
 ck("five_files_seven_final_fields",I.final_delta.frames.length===5&&fd.length===7);
 ck("final_delta_core",I.final_delta.parent_core===I.core&&I.final_delta.required_reviewed_commit===I.core);
 const S=I.spec,R=I.report,M=R.modules[0],Map=I.chunks,Mem=I.members;
 ck("actual_intake_report_authenticated",equal(H(I.report_record.content),{bytes:67398,sha256:"d5950b766096be9b220cb3aa3e021aae3b7c91ac3aadc5cd0cb5469037586633",git_blob:"7f2a4e61cfec51d3c349919fc32abf1dd25312ff"}));
 ck("exact_report_copy",I.report_record.content===I.local_report_record.content);
 ck("genuine_report_locator",S.genuine_intake_review.commit==="204ac49b4f464469433b0e5868c3a4099f56745f"&&equal(sig(S.genuine_intake_review),I.report_record.pin));
 ck("actual_438_pass_zero_fail",R.checks_passed===438&&R.checks_failed===0&&R.checks.length===438&&R.checks.every(c=>c.status==="PASS")&&equal(R.blockers,[]));
 ck("actual_intake_schema_status",R.schema==="p196-six-zero-original-byte-intake-review-v1"&&R.status==="ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED");
 ck("one_intake_invocation_no_proof",R.core_invocation.core_invocation===1&&R.new_native_calls===0&&R.accepted_proof_reexecutions===0);
 ck("partial_cohort_truth",R.original.conclusion==="failure"&&R.accepted_module_count===1&&R.accepted_endpoint_count===2&&R.modules.length===1&&R.cohort_receipt===null&&R.failed_second_compile.native_acceptance===false);
 ck("fixed_original_run_job_head",S.original_identity.run_id===R.original.run_id&&S.original_identity.job_id===R.original.job_id&&S.original_identity.run_attempt===R.original.run_attempt&&S.original_identity.head===R.original.head_sha&&R.original.run_id===51911750729&&R.original.job_id===160498405748&&R.original.head_sha==="1b6d757bfd291259a65a848b28768f67ddc3cf3d");
 ck("fixed_original_artifact",S.artifact.id===R.original.artifact_id&&S.artifact.bytes===R.original.artifact_bytes&&S.artifact.sha256===R.original.artifact_sha256&&S.artifact.id===17897178576&&S.artifact.bytes===6730205);
 ck("fixed_carrier",S.artifact.carrier_commit===R.carrier.commit&&S.artifact.carrier_path===R.carrier.prefix&&R.carrier.commit==="34cf195cd6cf1cb4765e51605b6c910c3ae91612");
 ck("virtual_archive_only",S.artifact.git_blob===R.archive.computed_git_blob&&S.artifact.whole_zip_blob_stored===false&&S.artifact.layout==="FOUR_GIT_CHUNKS_VIRTUAL_WHOLE_ZIP"&&R.archive.path===null&&R.archive.git_blob===null&&R.archive.whole_blob_status==="ABSENT");
 ck("first_original_acquisition_only",S.artifact.original_artifact_acquisitions.prior===0&&S.artifact.original_artifact_acquisitions.current===1&&S.artifact.original_artifact_acquisitions.total===1&&R.archive.original_artifact_acquisitions.prior===0&&R.archive.original_artifact_acquisitions.current===1&&R.archive.original_artifact_acquisitions.total===1);
 ck("whole_sha_and_virtual_git_match",Map.sha256===S.artifact.sha256&&Map.bytes===S.artifact.bytes&&Map.computed_original_zip_git_blob===S.artifact.git_blob&&Map.original_zip_git_blob===null&&Map.original_zip_path===null);
 ck("map_file_distinct_from_zip",equal(sig(S.artifact.chunks_manifest),I.chunk_record.pin)&&S.artifact.chunks_manifest.bytes===3591&&S.artifact.bytes!==S.artifact.chunks_manifest.bytes);
 ck("four_chunks_exact_total",S.artifact.parts.length===4&&Map.chunks.length===4&&S.artifact.parts.reduce((a,p)=>a+p.bytes,0)===6730205);
 for(let j=0;j<4;j++){
   const p=S.artifact.parts[j],m=Map.chunks[j],t=I.chunk_tree.tree.find(x=>x.path===p.file.split("/").pop());
   ck("chunk_"+j+"_map",["index","offset","bytes","sha256","git_blob","path"].every(k=>p[k]===m[k]));
   ck("chunk_"+j+"_origin",p.origin_commit===R.carrier.commit&&p.origin_path===R.carrier.prefix+"/"+m.path);
   ck("chunk_"+j+"_placed_blob_mode",!!t&&t.mode==="100644"&&t.type==="blob"&&t.sha===p.git_blob&&t.size===p.bytes);
   ck("chunk_"+j+"_contiguous",p.index===j&&p.offset===2097152*j&&p.bytes===[2097152,2097152,2097152,438749][j]);
 }
 ck("chunk_tree_not_truncated",I.chunk_tree.truncated===false&&I.chunk_tree.tree.length===5);
 ck("member_manifest_authenticated",equal(sig(S.artifact.members_manifest),I.member_record.pin));
 ck("actual_72_members_71_pins",S.artifact.member_count===72&&Mem.member_count===72&&Mem.manifest_pin_count===71&&Object.keys(Mem.members).length===72);

 for(const role of ["source","audit","object","accepted_module"]){
   const p=S.original_member_pins[role],m=M[role],a=Mem.members[p.member];
   ck("member_"+role+"_report",["member","carrier_commit","carrier_path","bytes","sha256","git_blob","crc32"].every(k=>p[k]===m[k]));
   ck("member_"+role+"_manifest",!!a&&["bytes","sha256","git_blob","crc32","compressed_bytes","compression"].every(k=>p[k]===a[k]));
   ck("member_"+role+"_carrier",p.carrier_commit===R.carrier.commit&&p.carrier_path===R.carrier.prefix+"/"+a.carrier_path);
 }
 for(const role of ["source","audit","object"])ck(role+"_fixed_native_identity",S[role].bytes===M[role].bytes&&S[role].sha256===M[role].sha256);
 ck("source_audit_exact_c18_origins",S.source.commit==="c18c13d7dc7f4c45626d963437ba5e50014aadbb"&&S.audit.commit===S.source.commit);
 ck("accepted_module_identity",M.module===S.module&&M.module==="P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction"&&M.target_index===1&&M.accepted_endpoint_count===2);
 ck("three_original_receipts_logs_starts",M.stage_receipts.length===3&&M.stage_logs.length===3&&M.stage_started.length===3);
 ck("two_full_types_standard_axioms",Object.keys(M.full_public_types).length===2&&Object.values(M.observed_axioms).every(x=>equal([...x].sort(),["Classical.choice","Quot.sound","propext"].sort())));
 ck("null_trace_replay_key",S.trace===null&&S.canonical_replay_key===null&&M.trace===null&&M.canonical_replay_key===null);
 ck("failed_second_preserved",R.failed_second_compile.module==="P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero"&&R.failed_second_compile.stage_receipt.member==="stages/02-compile.json"&&R.failed_second_compile.phase_failure.member==="phase-execute-failure.json");
 ck("no_second_accepted_object_in_members",!Object.keys(Mem.members).some(p=>p.endsWith("TenThirteenFifteenParentBitZero.olean"))&&!Object.keys(Mem.members).some(p=>p==="accepted-modules/P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero.json"));
 const Scope=I.scope,Contract=I.contract;
 ck("custody_ready",S.status==="BOUND_ORIGINAL_SIX_ZERO_BYTES"&&equal(S.blockers,[])&&Scope.accepted_six_zero_custody_ready===true);
 ck("unfrozen_no_approvals",Scope.status==="UNFROZEN"&&Scope.root_control_review===null&&Scope.independent_control_review===null&&Scope.activation_base===null);
 ck("exact_source_snapshot",Scope.source_commit===I.core&&Contract.reviewed_commit===I.core&&Contract.source_snapshot===I.core);
 ck("fixed_1_2_3_2",Scope.new_module_count===1&&Scope.new_endpoint_count===2&&Scope.new_native_stages===3&&Scope.old_module_count===2&&Scope.targets.length===1);
 ck("current_target_unchanged",equal(Scope.targets,I.prior_scope.targets));
 ck("no_old_build_or_replay",Scope.old_builds===0&&Scope.old_replays===0&&Scope.new_tool_builds===0&&I.closure.native_reexecution_of_old===0);
 ck("closure_only_two_originals",I.closure.old_modules.length===2&&I.closure.new_modules.length===1&&I.closure.new_modules[0].module===Scope.targets[0].module);
 ck("foundation_identity_unchanged",equal(I.closure.old_modules[0],I.prior_closure.old_modules[0]));
 ck("old_sixzero_exact_object",I.closure.old_modules[1].object_sha256===M.object.sha256&&I.closure.old_modules[1].object_bytes===M.object.bytes&&I.closure.old_modules[1].original_object_git_blob===M.object.git_blob);
 ck("only_repaired_target",Scope.targets[0].module==="P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero"&&!Scope.targets.some(t=>t.module===M.module));
 ck("source_review_preserved",Scope.targets[0].original_source_review.commit==="c178a6f81f0af1c563d97a35c3249593ea636688"&&Scope.targets[0].source_origin_commit==="a19a7a9ec60cc123aa857f6970fe2249bd77acf5"&&Scope.targets[0].audit_origin_commit===Scope.targets[0].source_origin_commit);
 const roles=Object.entries(Contract.roles);
 ck("eight_role_inventory",roles.length===8);
 for(const [name,p]of roles){
   const base=p.path.split("/").pop(),entry=I.directory.find(x=>x.name===base),record=I.role_records[name];
   ck("role_"+name+"_actual_final_tree",!!entry&&entry.type==="file"&&entry.sha===p.git_blob&&entry.size===p.bytes);
   ck("role_"+name+"_authenticated_text",!!record&&equal(record.pin,sig(p))&&equal(H(record.content),record.pin));
 }
 ck("contract_required_schema",Contract.required_schema==="p196-r95-ten-thirteen-parent-bits-one-repair-control-review-v1"&&Contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("contract_counts_descriptor",Contract.new_module_count===1&&Contract.new_endpoint_count===2&&Contract.new_native_stages===3&&Contract.old_module_count===2&&Contract.target_descriptor_sha256==="2c9359208ac40cefbaad0bb0eb9f2537e760c2769cf6e1b4e047a0e6f0f82938");
 ck("contract_no_current_blockers",equal(Contract.blockers,[])&&Contract.source_api_reviews_preserved===true&&Contract.source_audit_changed===false);
 ck("unchanged_limits",equal(S.limits,{max_zip_bytes:67108864,max_member_bytes:67108864,max_members:133,max_total_uncompressed_bytes:268435456}));
 return {checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,
   reviewed_commit:I.core,final_preparation_commit:I.final,roles:Contract.roles,
   complete_controller_inverse:true,body_changes:0,workflow_changes:0,original_byte_reads:0,intake_invocations:0};
}
