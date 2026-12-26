
function validateOriginalE17R3Native(x,H){
  const checks=[]; const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const D=x.decoded,F=D.files;
  const P="r91-mirrored-seventeen-nine-incoming",R=P+"-run",M=R+"/modules/00-ElevenFiveFourMirroredSeventeenNineIncoming";
  const name="P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming";
  const endpoint=name+".physical_mirrored_seventeen_nine_incoming";
  const src=R+"/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredSeventeenNineIncoming.lean";
  const aud=M+"/ImportedAudit.lean",obj=src.slice(0,-5)+".olean";
  const read=p=>{ck("original_member:"+p,!!F[p]);return F[p];};
  const json=p=>JSON.parse(read(p).text);
  const result=json(R+"/result.json"),module=json(M+"/result.json"),progress=json(R+"/progress.json");
  const control=json(R+"/control.json"),prepared=json(P+"-prepare/packet/control.json");
  const expected=JSON.parse(x.proposal.expected_prepared_control.content);
  const preparation=json(P+"-prepare/preparation.json"),preflight=json(P+"-preflight/result.json");
  const runtime=json(P+"-runtime-receipt.json"),outcomes=json(P+"-job-outcomes.json");
  const foundation=json(P+"-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json");
  const reuse=json(M+"/evidence/dependency-reuse.json");
  ck("actual_candidate",x.providerRun.head_sha===x.candidate);
  ck("original_run",x.providerRun.id===51951524217&&x.providerRun.run_attempt===1);
  ck("terminal_original_job",x.providerJob.id===160624276555&&x.providerJob.status==="completed"&&x.providerJob.conclusion==="success");
  ck("single_original_log_intake",x.intake.log===1&&x.intake.archive===0&&x.intake.run===51951524217&&x.intake.job===160624276555);
  ck("whole_original_remote_readback",x.whole_original_readback_exact===true);
  ck("decoder_complete_31_allowlist",D.footer.members.length===31&&Object.keys(F).length===30);
  ck("sole_absent_trace",eq(Object.keys(D.statuses),[obj.slice(0,-6)+".trace"])&&Object.values(D.statuses)[0].status==="ABSENT");
  ck("prepared_control_exact_text",F[P+"-prepare/packet/control.json"].text===x.proposal.expected_prepared_control.content);
  ck("actual_control_semantics_exact",eq(control,expected)&&eq(prepared,expected));
  ck("prepared_source_binding",preparation.source_commit===x.candidate&&preparation.workflow_run==="51951524217");
  ck("prepared_manifest_control",preparation.control_sha256===x.proposal.expected_prepared_control.sha256&&preparation.payload_manifest_sha256===x.proposal.manifest.sha256);
  ck("preparation_no_native",preparation.native_processes===0&&preparation.dependency_compilations===0&&preparation.dependency_replays===0);
  ck("preflight_no_acceptance",preflight.status==="PREPARED_ONLY"&&preflight.native_processes===0&&preflight.accepted_modules.length===0);
  ck("actual_result_success",result.status==="ONE_MODULE_ONE_ENDPOINT_PASS"&&result.accepted_modules.length===1);
  ck("actual_result_identity",result.source_commit===x.candidate&&result.workflow_run==="51951524217");
  ck("exact_one_endpoint",eq(result.endpoints,[endpoint])&&eq(module.endpoints,[endpoint]));
  ck("module_strict_success",module.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS");
  const accepted={...result.accepted_modules[0]};delete accepted.result_path;delete accepted.result_sha256;
  ck("whole_module_result_retained",eq(accepted,module));
  ck("module_result_hash",result.accepted_modules[0].result_sha256===F[M+"/result.json"].sha256);
  ck("progress_preserves_accepted_prefix",progress.accepted_modules.length===1&&progress.accepted_modules[0].module===name&&progress.native_processes===3);
  ck("source_byte_identity",read(src).text===x.reviewedSource&&F[src].sha256===x.proposal.source_inventory[0].source.sha256);
  ck("prepared_and_compiled_source_same",F[src].text===read(P+"-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredSeventeenNineIncoming.lean").text);
  ck("audit_byte_identity",read(aud).sha256===x.proposal.source_inventory[0].audit.sha256&&F[aud].text===read(P+"-prepare/packet/audits/ElevenFiveFourMirroredSeventeenNineIncoming.lean.txt").text);
  ck("no_holes_or_native_decide",!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(F[src].text));
  ck("sole_project_import",eq(F[src].text.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  ck("source_heartbeat_limit_preserved",/^set_option maxHeartbeats 4000000$/m.test(F[src].text));
  ck("full_statement_audit",module.full_type_examples===1&&module.explicit_type_examples.length===1&&F[aud].text.includes(module.explicit_type_examples[0]));
  ck("full_statement_matches_control",eq(module.explicit_type_examples,expected.modules[0].type_examples));
  ck("source_authority_exact",module.original_source_packet_blob==="bd720d5b91150485dfde5bc30f71874f9edfec89"&&module.independent_source_review_blob==="0ed21f10ee498773f707e94c1e450f9029ed3e26");
  ck("reviewed_control_and_driver",module.control_sha256===x.proposal.expected_prepared_control.sha256&&module.driver_sha256===x.proposal.files[x.proposal.driver].sha256);
  ck("whole_object_bytes_and_hash",read(obj).bytes===x.objectPin.bytes&&F[obj].sha256===x.objectPin.sha256&&module.object_bytes===x.objectPin.bytes&&module.object_sha256===x.objectPin.sha256);
  ck("same_three_new_stages_only",module.records.length===3&&module.native_processes===3&&result.native_processes===3);
  const work="/home/runner/work/_temp/"+R+"/work",tool="/workspace/scratch/ffba608bf883/native_runtime/runtime";
  const commands={
    compile:[tool+"/toolchain/bin/lean","-DwarningAsError=true","-j1","-o",work+"/P196/Direct196Nongrowth/ElevenFiveFourMirroredSeventeenNineIncoming.olean",work+"/P196/Direct196Nongrowth/ElevenFiveFourMirroredSeventeenNineIncoming.lean"],
    replay:[tool+"/checker/.lake/build/bin/lean4checker","-v",name],
    audit:[tool+"/toolchain/bin/lean","-DwarningAsError=true","-j1","/home/runner/work/_temp/"+M+"/ImportedAudit.lean"]
  };
  for(const [i,stage] of ["compile","replay","audit"].entries()){
    const r=module.records[i],standalone=json(M+"/evidence/"+stage+".json"),log=read(M+"/evidence/"+stage+".log");
    ck(stage+":record_exact",eq(r,standalone)&&r.stage===stage);
    ck(stage+":successful_exit",r.exit_code===0&&r.status==="PASS");
    ck(stage+":exact_command",eq(r.command,commands[stage]));
    ck(stage+":exact_work_and_threads",r.cwd===work&&r.LEAN_PATH===work&&r.LEAN_NUM_THREADS==="1");
    ck(stage+":unchanged_limits",eq(r.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&r.seconds>0&&r.seconds<=1200);
    ck(stage+":source_audit_bound",r.source_sha256===F[src].sha256&&r.audit_source_sha256===F[aud].sha256);
    ck(stage+":whole_log_bound",r.log_sha256===log.sha256&&H.sha256(H.utf8(log.text))===log.sha256);
    ck(stage+":same_output_object",r.object_sha256===x.objectPin.sha256&&r.object_bytes===x.objectPin.bytes);
    ck(stage+":dependency_receipt_bound",r.dependency_reuse_sha256===F[M+"/evidence/dependency-reuse.json"].sha256);
    if(stage!=="compile")ck(stage+":same_input_object",r.input_object_sha256===x.objectPin.sha256);
  }
  const wanted="'"+endpoint+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n";
  ck("actual_complete_compile_axioms",F[M+"/evidence/compile.log"].text===wanted);
  ck("actual_complete_imported_audit_axioms",F[M+"/evidence/audit.log"].text===wanted);
  ck("only_allowed_axioms",eq(module.axioms,{[endpoint]:["propext","Classical.choice","Quot.sound"]}));
  ck("independent_checker_replay_output",F[M+"/evidence/replay.log"].text==="replaying "+name+"\n");
  ck("zero_old_native",module.dependency_compilations===0&&module.dependency_replays===0&&result.dependency_compilations===0&&result.dependency_replays===0&&reuse.dependency_compilations===0&&reuse.dependency_replays===0);
  ck("foundation_copy_receipt_exact",F[P+"-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].sha256===x.proposal.expected_foundation_copy_receipt.sha256);
  ck("accepted_foundation_carrier",foundation.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3"&&foundation.native_processes===0);
  ck("sole_foundation_dependency",eq(Object.keys(reuse.original_dependencies),["P196.Foundations.LychrelDigitSums"])&&reuse.accepted_prior_targets.length===0);
  const dep=reuse.original_dependencies["P196.Foundations.LychrelDigitSums"];
  ck("original_foundation_source",dep.source_sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
  ck("original_foundation_object",dep.object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
  ck("original_foundation_trace",dep.trace_sha256==="9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea");
  ck("accepted_runtime_identity",runtime.artifact_id===17786433755&&runtime.bundle_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"&&runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&runtime.export_receipt_sha256==="76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be");
  ck("runtime_did_not_rebuild_or_claim_proofs",runtime.native_processes_launched===0&&runtime.runtime_builds===0&&runtime.p196_compilations===0&&runtime.p196_replays===0&&runtime.proof_acceptance_credit===0);
  ck("historical_runtime_failure_preserved",runtime.source_workflow_catalogue_failure_preserved===true&&runtime.source_workflow_outcomes.outcomes.CATALOG_OUTCOME==="failure");
  ck("job_outcomes_exact_identity",outcomes.source_commit===x.candidate&&outcomes.workflow_run==="51951524217"&&outcomes.workflow_attempt==="1"&&outcomes.repository==="taco-jpg/p196-algorithm");
  ck("all_native_job_outcomes_success",eq(outcomes.outcomes,{PREPARE_OUTCOME:"success",RUNTIME_OUTCOME:"success",NATIVE_OUTCOME:"success"}));
  ck("recorder_did_not_publish_acceptance",outcomes.canonical_acceptance_claimed===false&&outcomes.publisher_executed===false&&outcomes.native_processes_launched_by_this_recorder===0);
  return {schema:"p196-e17-r3-original-native-acceptance-v1",status:"PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AXIOMS",candidate:x.candidate,run:51951524217,job:160624276555,attempt:1,module:name,endpoints:[endpoint],group:module.mathematical_group,checks_count:checks.length,checks,all_checks_pass:true,decoder_checks:D.checks,original_log:x.logPin,original_intake:x.intake,source:x.proposal.source_inventory[0].source,audit:x.proposal.source_inventory[0].audit,object:x.objectPin,trace:{status:"ABSENT",claimed:false},native_records:module.records,full_endpoint_example:module.explicit_type_examples[0],actual_axioms:module.axioms,source_authorities:module.original_source_packet_blob,source_review:module.independent_source_review_blob,controller_review:x.controllerReview,actual_candidate_binding:x.actualBinding,dependency_reuse:reuse,foundation_copy:foundation,runtime_qualification:{declared_records:runtime.records_verified,regular_files:runtime.regular_files_verified,historical_actual_records:5151,original_catalogue_failure_preserved:true},interpretation:{new_accepted_groups:1,old_native_executions:0,current_point:true,public_arguments:33,physical_scope:"E17/A9 incoming with opposite A carry and 010/101 frame; four incoming families and conditional seven Q rows retained.",whole_P196_resolution:false},prior_failures:{r1:"d98927d625282d8a49329ebec7c886810a0fb6eb",r2:"c564fb1a6421a38458389f75999a7eb38b91c5a8",old_originals:"LOG1/archive0 CLOSED; not reacquired"},execution:{current_original_stages:3,root_new_native:0,root_data_validation:true},scope_limit:"This is one conditional local incoming theorem, not a proof of the 196 conjecture."};
}
