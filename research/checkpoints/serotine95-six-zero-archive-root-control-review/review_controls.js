function reviewSixZeroArchive(I,U,P){
 const checks=[],hash=s=>U.sha256(U.utf8encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=(id,ok,detail={})=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const pin=(f,p)=>f.sha===p.git_blob&&U.utf8encode(f.content).length===p.bytes&&hash(f.content)===p.sha256;
 const d=I.delta,r=I.request,b=I.bindings,s=I.storage,p=I.preparation;
 for(const t of d.text_deltas){const old=I.baseline[t.role],cur=I.current[t.role];
  C(t.role+"_old_pin",pin(old,t.baseline),t.baseline);C(t.role+"_new_pin",pin(cur,t.current),t.current);
  let f=old.content;for(const x of t.ordered_replacements){const n=f.split(x.before).length-1;C(t.role+"_"+x.id,n===x.occurrences,{actual:n,expected:x.occurrences});f=f.split(x.before).join(x.after);}
  C(t.role+"_complete_forward",f===cur.content);let inv=cur.content;for(const x of [...t.ordered_replacements].reverse())inv=inv.split(x.after).join(x.before);C(t.role+"_complete_inverse",inv===old.content);
 }
 const before=P(I.baseline.controller.content),after=P(I.current.controller.content),bm=Object.fromEntries(before.map(x=>[x.name,x])),am=Object.fromEntries(after.map(x=>[x.name,x]));
 C("all_region_names",eq(before.map(x=>x.name),after.map(x=>x.name)),{count:after.length});
 C("all_32_callables",after.filter(x=>x.kind==="def").length===32&&d.callable_bindings.length===32);
 for(const f of d.callable_bindings){const a=bm[f.name],z=am[f.name];C("callable_"+f.name,a&&z&&hash(a.body)===f.before.sha256&&hash(z.body)===f.after.sha256&&U.utf8encode(a.body).length===f.before.bytes&&U.utf8encode(z.body).length===f.after.bytes&&(a.body===z.body)===f.byte_identical,{before:f.before.sha256,after:f.after.sha256,identical:f.byte_identical});}
 const changed=after.filter(x=>x.kind==="def"&&x.body!==bm[x.name].body).map(x=>x.name);
 C("only_seven_literal_callables",eq(changed,d.changed_callable_names)&&changed.length===7&&d.byte_identical_callable_count===25,changed);
 for(const n of ["Export.api","Export.blob","Export.git_environment","Export.git","Export.preflight","Export.signed_location","Export.download_once","Export.preserve_members","Export.publish_ref","Export.run","validate_infos"])C("unchanged_guard_"+n,bm[n].body===am[n].body,{sha256:hash(am[n].body)});
 for(const f of d.metadata_frames){C("metadata_before_"+f.name,I.oldMetadata[f.name].content===f.before&&pin(I.oldMetadata[f.name],f.before_pin),f.before_pin);C("metadata_after_"+f.name,I.newMetadata[f.name].content===f.after&&pin(I.newMetadata[f.name],f.after_pin),f.after_pin);}
 C("unfrozen",r.status==="UNFROZEN"&&r.root_control_review===null&&r.root_control_review_evidence===null&&r.expected_activation_parent_sha===null);
 const original={run_id:51911750729,run_attempt:1,job_id:160498405748,head_sha:"1b6d757bfd291259a65a848b28768f67ddc3cf3d",conclusion:"failure",artifact_id:17897178576,artifact_bytes:6730205,artifact_sha256:"093555aeffbf79ceb8dd1d981b4726a4392a9edc9d13a8b019e55068449b9d75",metadata_checkpoint:"16231c4f62ca11448faba77f8a4513aafdae3ffe"};
 C("original_identity",eq(r.original,original)&&eq(p.original,original)&&eq(s.original,original),original);
 C("run_and_job_failure",I.current.controller.content.includes('"conclusion": "failure"')&&I.current.controller.content.includes('job.get("conclusion")=="failure"')&&I.originalJob.status==="completed"&&I.originalJob.conclusion==="failure");
 C("no_prior_payload",I.actualZipRequests===0&&r.storage_provenance.prior_acquisitions_of_this_artifact===0,{actual:I.actualZipRequests});
 C("one_payload_authorized",r.storage_provenance.authorized_current_acquisitions===1&&r.storage_provenance.authorized_total_acquisitions===1&&eq(r.original_artifact_acquisitions,{prior:0,current:1,total:1})&&r.artifact_download_attempts===1);
 C("no_proof_commands",r.proof_native_commands===0&&p.proof_native_commands===0&&p.actual_original_artifact_requests===0);
 C("same_ref_publish",r.publish_mode==="expected-head-nonforce-single-ref"&&r.branch==="research/serotine95-six-zero-archive-20261224"&&p.branch===r.branch&&s.publication.single_branch===r.branch&&s.publication.native_branch_changed===false);
 C("control_pins",r.controller_sha256===hash(I.current.controller.content)&&r.hook_sha256===hash(I.current.hook.content)&&r.workflow_sha256===hash(I.current.workflow.content));
 C("caps_unchanged",eq(s.caps,I.oldStorage.caps),s.caps);
 C("four_exact_chunks",s.expected_chunks.count===4&&s.expected_chunks.full_chunk_bytes===2097152&&s.expected_chunks.last_chunk_bytes===438749&&s.expected_chunks.full_coverage_bytes===6730205&&3*2097152+438749===6730205,s.expected_chunks);
 C("whole_zip_computed_only",s.shared_storage_fields.original_zip_git_blob===null&&s.shared_storage_fields.original_zip_path===null&&s.shared_storage_fields.original_zip_git_blob_status==="ABSENT"&&s.shared_storage_fields.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
 C("artifact_metadata",b.artifact.id===I.originalArtifact.id&&b.artifact.size_in_bytes===I.originalArtifact.size_in_bytes&&b.artifact.digest===I.originalArtifact.digest&&b.artifact.workflow_run.head_sha===original.head_sha);
 C("partial_receipt_pin",b.acceptance_report.git_blob===I.partialPin.git_blob&&b.acceptance_report.sha256===I.partialPin.sha256&&b.acceptance_report.bytes===I.partialPin.bytes);
 const a=b.accepted_modules[0],accepted=I.partial.root_transcript_review.accepted[0];
 C("exact_first_receipt",b.accepted_modules.length===1&&eq(a.original_accepted_receipt,accepted));
 C("only_first_full2",accepted.endpoints.length===2&&accepted.stage_receipts.length===3&&a.trace===null&&a.canonical_replay_key===null&&a.object.bytes===548056&&a.object.sha256==="f933748b593ae883d86da02221c6b1e20146ad6ef04d63147ffb4ca76e62c7d5");
 for(let i=0;i<3;i++)C("pass_receipt_"+i,a.stage_receipt_members[i].member==="stages/"+accepted.stage_receipts[i].name+".json"&&a.stage_receipt_members[i].sha256===accepted.stage_receipts[i].sha256&&a.stage_receipt_members[i].status==="PASS",a.stage_receipt_members[i]);
 C("failed_cohort_rejected",b.cohort_receipt_member===null&&b.rejected_modules.length===1&&b.rejected_modules[0].native_acceptance===false&&b.rejected_modules[0].acceptance_receipt===null&&b.rejected_modules[0].accepted_object===null&&p.original_native_partition.full_cohort_native_acceptance===false);
 C("failure_evidence_retained",["stages/02-compile.json","native-attempt-result.json","phase-execute-failure.json"].every(x=>b.failure_evidence_members.includes(x)));
 C("fixed_source_audit",b.source_pairs.length===1&&b.source_pairs[0].source_commit==="c18c13d7dc7f4c45626d963437ba5e50014aadbb"&&b.source_pairs[0].source_sha256===I.firstSourcePin.sha256&&b.source_pairs[0].audit_sha256===I.firstAuditPin.sha256);
 const failures=checks.filter(x=>x.status==="FAIL");
 return {schema:"p196-r95-six-zero-archive-root-control-review-v1",status:failures.length?"FAIL":"CONTROL_SOURCE_PASS_ORIGINAL_ACQUISITION_PENDING",reviewed_commit:I.core,prepared_final:I.final,reviewer:"Root95",checks_passed:checks.length-failures.length,checks_failed:failures.length,blockers:failures.map(x=>x.id),checks,controller:d.text_deltas[0].current,hook:d.text_deltas[1].current,workflow:d.text_deltas[2].current,original,accepted_module:a.module,accepted_endpoint_count:2,whole_cohort_accepted:false,actual_original_artifact_requests:0,original_native_job_log_requests_in_this_review:0,proof_native_commands:0,original_failed_second_module_accepted:false,limits_and_parsers_changed:false,expected_head_and_single_acquisition_guards_changed:false,P196_status:"UNDECIDED"};
}