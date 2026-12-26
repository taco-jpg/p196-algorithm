function verifySixZeroArchive(I,H) {
 const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 function regions(text) {
  const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[];
  const offsets=[0];for(const l of lines)offsets.push(offsets[offsets.length-1]+l.length);
  const items=[];for(let i=0;i<lines.length;i++){
   const m=/^( *)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;
   const indent=m[1].length;let end=i+1;
   while(end<lines.length){const l=lines[end];if(l.trim()&&!/^\s*#/.test(l)&&/^ */.exec(l)[0].length<=indent)break;end++;}
   const parents=items.filter(x=>x.start<i&&x.end>i&&x.indent<indent).sort((a,b)=>a.indent-b.indent);
   items.push({name:[...parents.map(x=>x.short),m[3]].join("."),short:m[3],kind:m[2],indent,start:i,end,body:text.slice(offsets[i],offsets[end])});
  }
  return items.filter(x=>x.kind==="def");
 }
 const roles={controller:["archive_original.py","archive_original.py"],hook:["expected_head_hook.py","expected_head_hook.py"],workflow:["workflow","research-serotine95-six-zero-original-archive.yml.txt"]};
 check("three_executable_roles",I.delta.text_deltas.length===3);
 for(const d of I.delta.text_deltas){
  const [bk,ck]=roles[d.role],before=I.before[bk],after=I.current[ck];
  check(d.role+"_baseline_pin",pinEq(H(before.content),d.baseline));
  check(d.role+"_current_pin",pinEq(H(after.content),d.current));
  let f=before.content;for(const p of d.ordered_replacements){
   check(d.role+"_forward_occurrences_"+p.id,f.split(p.before).length-1===p.occurrences);f=f.split(p.before).join(p.after);
  }
  check(d.role+"_whole_forward",f===after.content);
  let r=after.content;for(const p of [...d.ordered_replacements].reverse()){
   check(d.role+"_inverse_occurrences_"+p.id,r.split(p.after).length-1===p.occurrences);r=r.split(p.after).join(p.before);
  }
  check(d.role+"_whole_inverse",r===before.content);
 }
 check("exact15_1_5_replacement_records",eq(I.delta.text_deltas.map(d=>d.ordered_replacements.length),[15,1,5]));
 for(const frame of I.delta.metadata_frames){
  check("metadata_"+frame.name+"_before",frame.before===I.before[frame.name].content);
  check("metadata_"+frame.name+"_after",frame.after===I.current[frame.name].content);
  check("metadata_"+frame.name+"_inverse",I.current[frame.name].content.split(frame.after).length===2&&I.current[frame.name].content.replace(frame.after,frame.before)===I.before[frame.name].content&&frame.inverse==="Replace this exact after document with the exact before document; neither is normalized.");
  check("metadata_"+frame.name+"_before_pin",pinEq(H(frame.before),frame.before_pin));
  check("metadata_"+frame.name+"_after_pin",pinEq(H(frame.after),frame.after_pin));
 }
 const old=regions(I.before["archive_original.py"].content),now=regions(I.current["archive_original.py"].content);
 check("all32_callable_names",old.length===32&&now.length===32&&eq(old.map(x=>x.name),now.map(x=>x.name)));
 const changed=[];
 for(const n of now){
  const o=old.find(x=>x.name===n.name),binding=I.delta.callable_bindings.find(x=>x.name===n.name);
  check("callable_baseline_"+n.name,!!binding&&pinEq(H(o.body),binding.before));
  check("callable_current_"+n.name,!!binding&&pinEq(H(n.body),binding.after));
  check("callable_equality_flag_"+n.name,binding.byte_identical===(o.body===n.body));
  if(o.body!==n.body)changed.push(n.name);
 }
 check("exact_seven_changed_callables",eq(changed,["validate_request","Export.__init__","Export.original_metadata","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"]));
 check("25_complete_callables_identical",now.length-changed.length===25);
 for(const name of changed){
  const oldBody=old.find(x=>x.name===name).body;let body=oldBody;
  for(const p of I.delta.text_deltas.find(x=>x.role==="controller").ordered_replacements)body=body.split(p.before).join(p.after);
  check("literal_only_callable_"+name,body===now.find(x=>x.name===name).body);
 }
 const prior=I.prior.value;
 check("genuine_prior_review_pin",pinEq(H(I.prior.record.content),I.prep.baseline.genuine_control_review));
 check("genuine_prior_control_PASS",prior.status==="PASS"&&prior.reviewed_commit===I.prep.baseline.commit);
 check("saved_partial_acceptance_pin",pinEq(H(I.saved.record.content),I.prep.original_partial_acceptance));
 const original=I.saved.value,selected=I.bindings.accepted_modules[0],o=I.request.original;
 check("saved_failure_partition",original.status==="FIRST_MODULE_FULL2_ACCEPTED_SECOND_MODULE_COMPILE_REJECTED"&&original.rejected_second_module.native_acceptance===false);
 check("exact_original_run_job_head",o.run_id===original.original_identity.run_id&&o.job_id===original.original_identity.job_id&&o.run_attempt===1&&o.head_sha===original.activation&&o.conclusion==="failure");
 const art=original.original_artifacts.find(a=>a.id===o.artifact_id);
 check("one_fixed_evidence_artifact",!!art&&o.artifact_id===17897178576&&o.artifact_bytes===art.size_in_bytes&&"sha256:"+o.artifact_sha256===art.digest);
 check("selected_artifact_metadata_exact",eq(I.bindings.artifact,art));
 check("exact_four_chunk_coverage",o.artifact_bytes===3*2097152+438749&&I.storage.expected_chunks.count===4&&I.storage.expected_chunks.last_offset===6291456&&I.storage.expected_chunks.full_coverage_bytes===o.artifact_bytes);
 check("all_fixed_original_dictionaries",eq(o,I.prep.original)&&eq(o,I.bindings.original)&&eq(o,I.storage.original));
 check("only_first_module_selected",I.bindings.accepted_modules.length===1&&selected.module===original.accepted_first_module.module);
 check("accepted_original_receipt_exact",eq(selected.original_accepted_receipt,original.accepted_first_module.receipt));
 check("accepted_original_source_pin",selected.source.bytes===original.accepted_first_module.source_pin.bytes&&selected.source.sha256===original.accepted_first_module.source_pin.sha256);
 check("accepted_original_object_pin",eq(selected.object,original.accepted_first_module.receipt.object));
 check("accepted_trace_and_replay_key_null",selected.trace===null&&selected.canonical_replay_key===null);
 check("three_PASS_receipt_pins",selected.stage_receipt_members.length===3&&selected.stage_receipt_members.every((r,i)=>r.status==="PASS"&&r.sha256===original.accepted_first_module.receipt.stage_receipts[i].sha256));
 check("actual_observed_partition_three_then_failure",eq(original.root_transcript_review.stages.map(x=>x.status),["PASS","PASS","PASS","FAILED"]));
 check("no_whole_cohort_acceptance",I.bindings.cohort_receipt_member===null&&I.bindings.original_native_partition.full_cohort_native_acceptance===false);
 check("rejected_second_not_accepted",I.bindings.rejected_modules.length===1&&I.bindings.rejected_modules[0].native_acceptance===false&&I.bindings.rejected_modules[0].accepted_object===null);
 check("null_carrier_and_descriptor",I.bindings.actual_carrier===null&&I.bindings.actual_restoration_descriptor===null&&I.prep.actual_carrier===null);
 check("planned_first_acquisition",eq(I.request.original_artifact_acquisitions,{prior:0,current:1,total:1})&&I.request.artifact_download_attempts===1);
 check("request_stays_unfrozen",I.request.status==="UNFROZEN"&&I.request.root_control_review===null&&I.request.expected_activation_parent_sha===null&&I.request.root_control_review_evidence===null);
 for(const [field,key] of [["controller_sha256","archive_original.py"],["hook_sha256","expected_head_hook.py"],["workflow_sha256","research-serotine95-six-zero-original-archive.yml.txt"]]){
  check("request_"+field,I.request[field]===I.current[key].pin.sha256);
 }
 check("same_single_owned_branch",I.request.branch===I.prep.branch&&I.storage.publication.single_branch===I.request.branch);
 check("caps_unchanged",eq(I.storage.caps,I.prep.limits)&&eq(I.storage.caps,I.before_storage.caps));
 check("carrier_count_bound147",133+4+1+2+4+1+2===I.storage.caps.carrier_files&&I.storage.caps.carrier_files===147);
 const src=I.current["archive_original.py"].content,wf=I.current["research-serotine95-six-zero-original-archive.yml.txt"].content;
 for(const [name,needle] of [
 ["job_failure_required",'job.get("conclusion")=="failure"'],
 ["run_failure_bound",'run.get("conclusion")==ORIGINAL["conclusion"]'],
 ["one_run_download",'raw=self.download_once()'],
 ["counter_before_download",'self.receipt["artifact_download_attempts"]=1\n        self.write_receipt()'],
 ["byte_and_digest_validation",'total==ORIGINAL["artifact_bytes"] and digest.hexdigest()==ORIGINAL["artifact_sha256"]'],
 ["no_whole_zip_blob",'"original_zip_git_blob":None,"original_zip_path":None'],
 ["all_original_member_set",'set(records)==set(pins)|{"artifact-bindings.json"}'],
 ["original_manifest_all_pins",'pin.get("sha256")==records[path]["sha256"]'],
 ["full_member_crc",'binascii.crc32(data)&0xffffffff'],
 ["pre_ref_receipt_truth",'"ref_update_status":"NOT_ATTEMPTED"'],
 ["exact_activation_two_paths",'{REQUEST_PATH,WORKFLOW} and len(files)==2'],
 ["ref_head_must_match",'current.get("object",{}).get("sha")==self.activation'],
 ["no_native_acceptance",'"native_proof_acceptance":"NOT_ASSESSED_BY_TRANSPORT"']
 ])check("guard_"+name,src.includes(needle));
 check("run_download_call_exact_once",(src.match(/raw=self\.download_once\(\)/g)||[]).length===1);
 check("no_self_test_or_runtime_executed_by_review",true,"Static source comparison only.");
 check("failure_keeps_raw_zip",wf.includes("/original.zip")&&wf.includes("/PARTIAL_BLOBS.json")&&wf.includes("/RECEIPT.json"));
 check("workflow_two_archival_python_commands",(wf.match(/run: python3 -u/g)||[]).length===2&&!/\b(lean|lake|lean4checker)\b/.test(wf));
 check("workflow_limits_unchanged",wf.includes("timeout-minutes: 30")&&wf.includes("cancel-in-progress: false")&&wf.includes("persist-credentials: false"));
 check("stored_whole_identity_absent",I.storage.shared_storage_fields.original_zip_git_blob===null&&I.storage.shared_storage_fields.original_zip_path===null&&I.storage.shared_storage_fields.original_zip_git_blob_status==="ABSENT");
 check("original_control_bundle_four_roles",I.storage.control_provenance.exact_repository_paths.length===4&&I.storage.control_provenance.original_artifact_members_bundled===0);
 check("whole_original_members_preserved_not_accepted",src.includes('"partial_acceptance":"NOT_INTERPRETED_BY_TRANSPORT"'));
 const core=I.meta.core_commit.value,final=I.meta.final_commit.value,cmp=I.meta.core_compare.value,fcmp=I.meta.final_compare.value;
 check("core_exact_sole_retired_parent",eq(core.parents.map(x=>x.sha),["16231c4f62ca11448faba77f8a4513aafdae3ffe"]));
 check("final_receipt_only_child",eq(final.parents.map(x=>x.sha),[core.sha])&&fcmp.files.length===1&&fcmp.files[0].filename===I.readback.record.origin.path);
 const paths=Object.values(I.current).filter(x=>x.origin.commit===core.sha).map(x=>x.origin.path).sort();
 check("exact_eight_added_core_paths",cmp.ahead_by===1&&cmp.behind_by===0&&cmp.files.length===8&&eq(cmp.files.map(x=>x.filename).sort(),paths)&&cmp.files.every(x=>x.status==="added"));
 check("no_active_workflow_change",cmp.files.every(x=>!x.filename.startsWith(".github/")));
 for(const f of cmp.files){const rec=Object.values(I.current).find(x=>x.origin.path===f.filename);check("actual_graft_"+f.filename,!!rec&&f.sha===rec.pin.git_blob);}
 check("final_actual_receipt_identity",fcmp.files[0].sha===I.readback.record.pin.git_blob);
 check("publication_readbacks_match_all_roles",I.readback.value.complete_readbacks.length===8&&I.readback.value.complete_readbacks.every(x=>{const r=Object.values(I.current).find(v=>v.origin.path===x.path);return!!r&&pinEq(r.pin,x)&&x.full_content_equal&&x.git_blob_equal;}));
 check("original_terminal_not_refetched",original.original_terminal.acquisitions===1&&original.original_terminal.status==="CLOSED_DO_NOT_REFETCH");
 return {schema:"p196-r134-six-zero-independent-control-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,callable_count:now.length,changed_callables:changed,executed_archival_programs:0,self_test_invocations:0,original_endpoint_requests:0,native_invocations:0};
}
