function verifyPhysical2ChunkCase(r) {
  const checks=[];
  function check(name,v){checks.push({name,pass:!!v});}
  const before=r.baseline_controller.content,after=r.controller.content,d=r.delta.data,q=r.request.data,k=r.contract.data;
  check("exact_baseline_commit",d.baseline_commit==="424e6fb36a1b281ebbd9683795d4d8e7507bf57d");
  check("exact_nine_controller_edits",d.controller.substitutions.length===9);
  let s=before;
  for(const p of d.controller.substitutions){
    check("forward_site_"+p.name,s.slice(p.offset,p.offset+p.before.length)===p.before);
    s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);
  }
  check("whole_controller_forward",s===after);
  for(const p of [...d.controller.substitutions].reverse()){
    check("inverse_site_"+p.name,s.slice(p.offset,p.offset+p.after.length)===p.after);
    s=s.slice(0,p.offset)+p.before+s.slice(p.offset+p.after.length);
  }
  check("whole_controller_inverse",s===before);
  check("one_workflow_insertion",d.workflow.substitutions.length===1);
  const w=d.workflow.substitutions[0],wb=r.baseline_workflow.content,wa=r.workflow.content;
  const actualWorkflowOffset=wb.indexOf(w.before);
  check("workflow_unique_before_site",actualWorkflowOffset>=0&&wb.indexOf(w.before,actualWorkflowOffset+1)<0);
  check("declared_workflow_offset_matches_actual",w.offset===actualWorkflowOffset);
  check("whole_workflow_forward",wb.slice(0,actualWorkflowOffset)+w.after+wb.slice(actualWorkflowOffset+w.before.length)===wa);
  check("whole_workflow_inverse",wa.slice(0,actualWorkflowOffset)+w.before+wa.slice(actualWorkflowOffset+w.after.length)===wb);
  check("hook_byte_identical",r.hook.content===r.baseline_hook.content);
  function callables(src){
    const lines=src.split("\n");let offset=0,owner="",top="";const decls=[];
    for(const line of lines){
      let m=line.match(/^class ([A-Za-z_][A-Za-z0-9_]*)/);
      if(m){owner=m[1];top="class";}
      m=line.match(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/);
      if(m){owner="";top="function";decls.push({name:m[1],offset,indent:0});}
      else if(top==="class"){
        m=line.match(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/);
        if(m)decls.push({name:owner+"."+m[1],offset,indent:4});
      }
      offset+=line.length+1;
    }
    return Object.fromEntries(decls.map((x,i)=>[x.name,src.slice(x.offset,i+1<decls.length?decls[i+1].offset:src.length)]));
  }
  const b=callables(before),a=callables(after);
  check("callable_inventory_exact",JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)));
  const nested = [
    ["yes", "    def yes(function):", "    def no(function):"],
    ["no", "    def no(function):", '    for path in ("artifact-bindings.json"'],
    ["regular", "    def regular(name):", '    yes(lambda:validate_infos']
  ];
  for (const [name,start,end] of nested) {
    const bs=before.indexOf(start),as=after.indexOf(start),be=before.indexOf(end,bs+start.length),ae=after.indexOf(end,as+start.length);
    check("unchanged_nested_self_test_"+name,bs>=0&&as>=0&&be>bs&&ae>as&&before.slice(bs,be)===after.slice(as,ae));
  }

  const changed=Object.keys(b).filter(n=>a[n]!==b[n]);
  check("six_changed_callable_boundaries",JSON.stringify(changed)===JSON.stringify(["validate_request","Export.__init__","Export.write_receipt","Export.preserve_archive","Export.preserve_controls","self_test"]));
  for(const n of Object.keys(b))if(!changed.includes(n))check("unchanged_"+n,a[n]===b[n]);
  for(const name of ["MAX_ARCHIVE","MAX_MEMBER","MAX_TOTAL","MAX_MEMBERS","MAX_FILES","MAX_API","CHUNK","BUDGET"]){
    const re=new RegExp("^"+name+"=.*$","m");
    check("unchanged_resource_"+name,(before.match(re)||[])[0]===(after.match(re)||[])[0]);
  }
  const constants={MAX_ARCHIVE:"77848984",MAX_MEMBER:"64*1024**2",MAX_TOTAL:"256*1024**2",MAX_MEMBERS:"240",MAX_FILES:"292",MAX_API:"16*1024**2",CHUNK:"2*1024**2",BUDGET:"1200"};
  for(const [key,value]of Object.entries(constants))check("fixed_resource_"+key,after.includes("\n"+key+"="+value+"\n"));
  check("fixed_original_identity_unchanged",JSON.stringify(q.original)===JSON.stringify(r.baseline_request.data.original));
  check("original_metadata_partition_preserved",JSON.stringify(k.original_native_partition)===JSON.stringify(r.baseline_peer.data.original_acceptance_partition));
  check("original_run_failed",q.original.run_id===51839752268&&q.original.job_id===160267540075&&q.original.conclusion==="failure");
  check("exact_original_artifact",q.original.artifact_id===17870281657&&q.original.artifact_bytes===77848984&&q.original.artifact_sha256==="a492fb6968a34b740af54a99a093bb80f3e2e56665e30254a6781b13285b4a2f");
  check("contract_original_exact",JSON.stringify(k.original)===JSON.stringify(q.original));
  check("first_acquisition_count_011",JSON.stringify(q.original_artifact_acquisitions)===JSON.stringify({prior:0,current:1,total:1}));
  check("first_case_not_prior_boundary_failure",q.storage_provenance.prior_acquisitions_of_this_artifact===0&&q.storage_provenance.authorized_total_acquisitions===1&&q.storage_provenance.fixed_artifact_id===17870281657);
  check("contract_request_provenance_equal",JSON.stringify(q.storage_provenance)===JSON.stringify(k.storage_provenance));
  check("contract_request_storage_equal",q.storage_schema===k.storage_schema&&q.storage_schema==="p196-physical2-chunk-only-storage-v1");
  check("request_unfrozen_and_root_null",q.status==="UNFROZEN"&&q.root_control_review===null&&q.expected_activation_parent_sha===null);
  check("no_actual_carrier_or_intake",k.actual_carrier===null&&k.actual_intake===null);
  check("fixed_archive_exact_cap",k.caps.archive_bytes===q.original.artifact_bytes);
  check("consecutive_chunk_arithmetic",37*2097152+254360===77848984&&Math.ceil(77848984/2097152)===38);
  check("contract_full_coverage",k.expected_chunks.count===38&&k.expected_chunks.last_offset===37*2097152&&k.expected_chunks.last_chunk_bytes===254360&&k.expected_chunks.full_coverage_bytes===77848984);
  check("worst_case_files_fit_292",38+1+240+2+4+4+2<=292);
  const guardTexts=[
    'value.get("original")==ORIGINAL','value.get("storage_provenance")==STORAGE_PROVENANCE',
    'value.get("original_artifact_acquisitions")=={"prior":0,"current":1,"total":1}',
    'self.receipt["artifact_download_attempts"]==0','self.receipt["artifact_download_attempts"]=1',
    'need(not request.has_header("Authorization"),"STORAGE_AUTHORIZATION_FORBIDDEN")',
    'raw=self.download_once()','self.preserve_archive(raw)','self.preserve_members(raw)',
    'need("original-artifact.zip" not in self.entries,"WHOLE_ZIP_STORAGE_FORBIDDEN")',
    'computed_whole=git_blob(raw)','"computed_original_zip_git_blob_status":"COMPUTED_ONLY"',
    '"original_zip_git_blob":None,"original_zip_path":None',
    'need(len(chunks)==38 and chunks[-1]["bytes"]==254360,"FIXED_CHUNK_LAYOUT_MISMATCH")',
    '"chunk_bytes":CHUNK,"chunk_count":38',
    '"original_zip_chunk_map":{',
    '"path":"archive_parts/CHUNKS.json","bytes":len(manifest_raw)',
    '"sha256":sha(manifest_raw),"git_blob":manifest_blob',
    'need((binascii.crc32(data)&0xffffffff)==info.CRC,"ZIP_MEMBER_CRC_MISMATCH")',
    'set(records)==set(pins)|{"artifact-bindings.json"}',
    '"ref_update_status":"NOT_ATTEMPTED"',
    '"native_diagnostic":"NOT_INTERPRETED_BY_TRANSPORT"',
    '"partial_acceptance":"NOT_INTERPRETED_BY_TRANSPORT"',
    'need({p["filename"] for p in files}=={REQUEST_PATH,WORKFLOW} and len(files)==2,"ACTIVATION_DIFF_NOT_FROZEN")',
    '"ACTIVATION_PARENT_MISMATCH"',
    'check_update','"REF_MOVED_OR_RETIRED_BEFORE_PUSH"',
    '"FORCED_OR_UNGUARDED_PUSH_FORBIDDEN"',
    '"EXPECTED_HEAD_HOOK_RECEIPT_MISMATCH"',
    '"PUBLIC_CARRIER_RECEIPT_BYTES"',
    '"CARRIER_DIFF_OUTSIDE_OWNED_SCOPE"'
  ];
  for(let i=0;i<guardTexts.length;i++)check("source_guard_"+i,after.includes(guardTexts[i]));
  check("one_original_download_call",after.split("raw=self.download_once()").length===2);
  check("whole_zip_post_removed",!a["Export.preserve_archive"].includes('self.blob("original-artifact.zip"'));
  check("all_members_preserver_exact",a["Export.preserve_members"]===b["Export.preserve_members"]);
  check("failure_retains_zip",wa.includes('/original.zip\n')&&k.failure_retention.raw_original_zip===true);
  check("failure_retention_not_claim_full_unverified_zip",k.failure_retention.must_check_original_zip_verified_before_treating_as_complete===true);
  check("workflow_30_minutes",wa.includes("timeout-minutes: 30"));
  check("workflow_serial_and_no_credential_persistence",wa.includes("cancel-in-progress: false")&&wa.includes("persist-credentials: false"));
  check("workflow_only_explicit_selftest_and_run",(wa.match(/run: /g)||[]).length===2&&wa.includes("archive_original.py --self-test")&&wa.includes("archive_original.py --run"));
  check("workflow_no_proof_command",!/(?:run:|\n\s+)(?:lake|lean|lean4checker)\b/.test(wa));
  check("hook_exact_single_nonforce_ref",r.hook.content.includes('len(lines) != 1')&&r.hook.content.includes('EXPECTED_HEAD_MISMATCH'));
  check("controller_pin_request",q.controller_sha256===r.controller.pin.sha256);
  check("workflow_pin_request",q.workflow_sha256===r.workflow.pin.sha256);
  check("hook_pin_request",q.hook_sha256===r.hook.pin.sha256);
  check("baseline_peer_exact_source",r.baseline_peer.data.reviewed_commit===d.baseline_commit&&r.baseline_peer.data.pins["archive_original.py"].sha256===r.baseline_controller.pin.sha256);
  const requestChanges=Object.keys({...r.baseline_request.data,...q}).filter(key=>JSON.stringify(r.baseline_request.data[key])!==JSON.stringify(q[key])).sort();
  check("only_six_request_fields_changed",JSON.stringify(requestChanges)===JSON.stringify(["controller_sha256","original_artifact_acquisitions","schema","storage_provenance","storage_schema","workflow_sha256"].sort()));
  return {checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,callable_count:Object.keys(a).length,unchanged_callable_count:Object.keys(a).length-changed.length,changed_callables:changed,request_changed_fields:requestChanges,script_execution_performed:false,python_fixture_execution:false,original_body_requests:0,native_proof_commands:0};
}
