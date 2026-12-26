// Pure text/metadata review; no network, filesystem, archival, or native execution.
function verifyArchivePreparation(input,H){
  const checks=[];
  const check=(id,ok,detail=null)=>checks.push({id,status:ok?"PASS":"FAIL",detail});
  const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>canon(a)===canon(b);
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1||x.git_blob});
  const count=(s,p)=>s.split(p).length-1;
  const {current,baseline,config,core,final,coreCompare,finalCompare,publication,baselinePeer,savedAcceptance}=input;
  const delta=JSON.parse(current["CONTROL_DELTA.json"]);
  const prep=JSON.parse(current["PREPARATION.json"]),req=JSON.parse(current["REQUEST.json"]);
  const storage=JSON.parse(current["STORAGE_CONTRACT.json"]),bindings=JSON.parse(current["ORIGINAL_BINDINGS.json"]);
  const controller=current["archive_original.py"],hook=current["expected_head_hook.py"];
  const workflow=current["research-serotine95-outer-one-original-archive.yml.txt"];
  const expectedOriginal={run_id:51904099539,run_attempt:1,job_id:160474104469,head_sha:"ad3b0a82e235f3117feb6e15bc2cee07360b8d79",conclusion:"success",artifact_id:17895121699,artifact_bytes:6785198,artifact_sha256:"0a659abd54663805520237a4ee64fa5a9dae6f5f4b6f59429512474fa5dde77e",metadata_checkpoint:"be54ebeb75896a471c15be32ca3b03a851d9c3ad"};
  for(const d of delta.text_deltas){
    const before=baseline[d.baseline.path.split("/").pop()],after=current[d.current.path.split("/").pop()];
    check(d.role+"_baseline_pins",eq(H.pin(before),pin(d.baseline)),H.pin(before));
    check(d.role+"_current_pins",eq(H.pin(after),pin(d.current)),H.pin(after));
    let forward=before,inverse=after;
    for(const p of d.ordered_replacements){
      check(d.role+"_forward_count_"+p.id,count(forward,p.before)===p.occurrences,{expected:p.occurrences,actual:count(forward,p.before)});
      forward=forward.split(p.before).join(p.after);
    }
    for(const p of [...d.ordered_replacements].reverse()){
      check(d.role+"_inverse_count_"+p.id,count(inverse,p.after)===p.occurrences,{expected:p.occurrences,actual:count(inverse,p.after)});
      inverse=inverse.split(p.after).join(p.before);
    }
    check(d.role+"_whole_forward",forward===after);
    check(d.role+"_whole_inverse",inverse===before);
  }
  check("exact_14_1_5_edit_counts",eq(delta.text_deltas.map(d=>[d.role,d.ordered_replacements.length]),[["controller",14],["hook",1],["workflow",5]]));
  for(const f of delta.metadata_frames){
    check(f.name+"_complete_before_frame",baseline[f.name]===f.before_text);
    check(f.name+"_complete_after_frame",current[f.name]===f.after_text);
  }
  function functions(src){
    const lines=src.split("\n"),out=[],parents=[];
    for(let i=0;i<lines.length;i++){
      const m=lines[i].match(/^(\s*)(def|class)\s+([A-Za-z_]\w*)/);if(!m)continue;
      const indent=m[1].length;
      while(parents.length&&parents[parents.length-1].indent>=indent)parents.pop();
      const name=[...parents.map(p=>p.name),m[3]].join(".");
      if(m[2]==="def"){
        let j=i+1;
        for(;j<lines.length;j++){
          if(!lines[j].trim()||lines[j].trimStart().startsWith("#"))continue;
          const n=lines[j].length-lines[j].trimStart().length;
          if(n<=indent)break;
        }
        out.push({name,body:lines.slice(i,j).join("\n")+(j<lines.length?"\n":"")});
      }
      parents.push({indent,name:m[3]});
    }return out;
  }
  const beforeFunctions=functions(baseline["archive_original.py"]),afterFunctions=functions(controller);
  check("independent_32_callable_inventory",beforeFunctions.length===32&&afterFunctions.length===32&&delta.callable_bindings.length===32);
  const changed=[];
  for(const p of delta.callable_bindings){
    const b=beforeFunctions.find(x=>x.name===p.name),a=afterFunctions.find(x=>x.name===p.name);
    check("whole_callable_"+p.name,!!b&&!!a&&eq(H.pin(b.body),pin(p.before))&&eq(H.pin(a.body),pin(p.after))&&(b.body===a.body)===p.byte_identical,{byte_identical:p.byte_identical});
    if(b?.body!==a?.body)changed.push(p.name);
  }
  check("seven_changed_callables_exact",eq(changed,delta.changed_callable_names),changed);
  check("twenty_five_unchanged_callables",32-changed.length===25&&delta.byte_identical_callable_count===25);
  for(const [name,p] of Object.entries(prep.files))check("preparation_file_pin_"+name,eq(H.pin(current[name]),pin(p)));
  for(const rb of publication.readbacks.filter(x=>x.path))check("complete_publication_readback_"+rb.path.split("/").pop(),eq(H.pin(current[rb.path.split("/").pop()]),pin(rb))&&rb.complete_content===true&&rb.github_blob===rb.git_blob);
  check("core_sole_retired_parent",eq(core.parents.map(x=>x.sha),[config.original_saved]));
  check("core_identity",core.sha===config.current.commit&&coreCompare.ahead_by===1&&coreCompare.behind_by===0);
  const expectedFiles=Object.keys(current).map(x=>config.current.prefix+"/"+x).sort();
  check("core_only_eight_owned_additions",coreCompare.files.length===8&&eq(coreCompare.files.map(x=>x.filename).sort(),expectedFiles)&&coreCompare.files.every(x=>x.status==="added"));
  check("core_git_leaf_pins",coreCompare.files.every(x=>H.pin(current[x.filename.split("/").pop()]).git_blob_sha1===x.sha));
  check("final_single_core_child",final.sha===config.final&&eq(final.parents.map(x=>x.sha),[config.current.commit]));
  check("final_receipt_only",finalCompare.ahead_by===1&&finalCompare.behind_by===0&&finalCompare.files.length===1&&finalCompare.files[0].status==="added"&&finalCompare.files[0].filename===config.current.prefix+"/PUBLICATION_READBACK.json");
  check("final_receipt_identity",H.pin(input.publicationText).git_blob_sha1===finalCompare.files[0].sha);
  check("publication_consistency",publication.core_commit===config.current.commit&&publication.core_tree===core.tree.sha&&publication.base_commit===config.original_saved&&publication.source_control_edits_after_core===0);
  check("unfrozen_null_approvals",req.status==="UNFROZEN"&&req.root_control_review===null&&req.root_control_review_evidence===null&&req.expected_activation_parent_sha===null&&prep.request_frozen===false);
  check("inactive_no_workflow_install",coreCompare.files.concat(finalCompare.files).every(x=>!x.filename.startsWith(".github/workflows/"))&&publication.workflow_activation===false);
  check("single_archival_branch",req.branch===config.activation_branch&&prep.branch===req.branch&&storage.publication.single_branch===req.branch&&hook.includes('REF = "refs/heads/'+req.branch+'"'));
  for(const [name,value] of [["request",req.original],["preparation",prep.original],["storage",storage.original],["bindings",bindings.original]])check(name+"_exact_original_identity",eq(value,expectedOriginal));
  check("controller_original_literal",controller.includes("ORIGINAL = "+JSON.stringify(expectedOriginal,null,4).replace(/\n}/,"\n}")));
  check("fixed_single_acquisition",req.artifact_download_attempts===1&&eq(req.original_artifact_acquisitions,{prior:0,current:1,total:1})&&eq(storage.shared_storage_fields.original_artifact_acquisitions,req.original_artifact_acquisitions));
  check("no_actual_acquisition_claim",bindings.actual_artifact_requests===0&&prep.actual_original_artifact_requests===0&&publication.original_artifact_requests===0&&bindings.actual_carrier===null&&bindings.actual_restoration_descriptor===null&&storage.actual_intake===null);
  check("no_proof_execution_scope",req.proof_native_commands===0&&prep.proof_native_commands===0&&storage.proof_native_commands===0&&publication.proof_native_commands===0);
  const limits={archive_bytes:67108864,member_bytes:67108864,total_expanded_bytes:268435456,zip_members:133,carrier_files:147,api_response_bytes:16777216,chunk_bytes:2097152,copier_wall_seconds:1200,workflow_minutes:30};
  check("exact_unchanged_caps",eq(prep.limits,limits)&&eq(storage.caps,limits));
  check("baseline_caps_preserved",eq(JSON.parse(baseline["STORAGE_CONTRACT.json"]).caps,limits));
  const e=storage.expected_chunks;
  check("four_exact_consecutive_chunks",e.count===4&&e.full_chunk_bytes===2097152&&e.last_chunk_bytes===493742&&e.last_offset===6291456&&e.full_coverage_bytes===6785198&&3*2097152+493742===expectedOriginal.artifact_bytes&&eq(e.index_range,[0,3]));
  check("carrier_capacity",133+4+1+2+4+1+2===147);
  check("zip_only_computed_git_identity",storage.shared_storage_fields.original_zip_git_blob===null&&storage.shared_storage_fields.original_zip_path===null&&storage.shared_storage_fields.original_zip_git_blob_status==="ABSENT"&&storage.shared_storage_fields.computed_original_zip_git_blob===null&&storage.shared_storage_fields.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
  check("control_bundle_exact_four",storage.control_provenance.exact_repository_paths.length===4&&storage.control_provenance.original_artifact_members_bundled===0);
  check("failure_retention",storage.failure_retention.raw_original_zip===true&&storage.failure_retention.receipt_and_partial_blobs===true&&storage.failure_retention.whole_zip_digest_required_before_recovery===true);
  check("saved_acceptance_pin",eq(H.pin(input.savedAcceptanceText),pin(bindings.acceptance_report))&&eq(pin(bindings.acceptance_report),pin(prep.original_acceptance)));
  check("saved_original_identity",savedAcceptance.identity.run_id===expectedOriginal.run_id&&savedAcceptance.identity.job_id===expectedOriginal.job_id&&savedAcceptance.identity.run_attempt===1&&savedAcceptance.identity.head===expectedOriginal.head_sha);
  const artifact=savedAcceptance.artifacts.find(x=>x.id===expectedOriginal.artifact_id);
  check("selected_evidence_artifact_exact",!!artifact&&eq(artifact,bindings.artifact)&&artifact.size_in_bytes===expectedOriginal.artifact_bytes&&artifact.digest==="sha256:"+expectedOriginal.artifact_sha256);
  check("source_pair_bindings_exact",eq(bindings.source_pairs,savedAcceptance.source_pairs));
  check("accepted_partition_two_six_six",bindings.accepted_modules.length===2&&storage.original_native_partition.accepted_endpoints===6&&storage.original_native_partition.completed_accepted_stages===6&&savedAcceptance.accepted_endpoint_count===6&&savedAcceptance.accepted_module_count===2);
  for(const b of bindings.accepted_modules){
    const a=savedAcceptance.accepted.find(x=>x.module===b.module);
    check("saved_complete_receipt_"+b.module,!!a&&eq(a,b.original_accepted_receipt));
    check("source_and_object_"+b.module,!!a&&b.source.bytes===a.source_bytes&&b.source.sha256===a.source_sha256&&eq(b.object,a.object));
    check("null_trace_and_key_"+b.module,b.trace===null&&b.canonical_replay_key===null&&a.trace===null&&a.canonical_replay_key===null);
    check("stage_receipt_locators_"+b.module,eq(b.stage_receipt_members,a.stage_receipts.map(x=>({member:"stages/"+x.name+".json",sha256:x.sha256,status:x.status}))));
    check("member_locations_"+b.module,b.source_member==="actual-target-files/"+b.module.replaceAll(".","/")+".lean"&&b.object_member==="actual-target-files/"+b.module.replaceAll(".","/")+".olean"&&b.accepted_receipt_member==="accepted-modules/"+b.module+".json");
  }
  check("baseline_genuine_review",baselinePeer.status==="PASS"&&baselinePeer.reviewed_commit===config.baseline.commit&&baselinePeer.checks_failed===0&&baselinePeer.blockers.length===0);
  const method=req.storage_provenance.method_reference;
  check("seven_method_binding",method.controller_commit===config.baseline.commit&&method.controller_sha256===H.pin(baseline["archive_original.py"]).sha256&&method.independent_case_review==="35678ee958ff8124ccffaee6afe285481e0c2247");
  check("metadata_provenance_consistency",eq(req.storage_provenance,storage.storage_provenance)&&req.storage_provenance.fixed_artifact_id===expectedOriginal.artifact_id);
  const find=name=>afterFunctions.find(x=>x.name===name).body;
  const guards=[
    ["fixed_request",find("validate_request"),['value.get("original")==ORIGINAL','value.get("status")=="FROZEN"','value.get("root_control_review")=="PASS"','value.get("artifact_download_attempts")==1']],
    ["first_attempt_activation",find("Export.preflight"),['"GITHUB_RUN_ATTEMPT")=="1"','[self.request["expected_activation_parent_sha"]]','{REQUEST_PATH,WORKFLOW}','"CARRIER_ALREADY_EXISTS"']],
    ["fixed_original_api_metadata",find("Export.original_metadata"),['ORIGINAL["run_id"]','ORIGINAL["job_id"]','ORIGINAL["artifact_id"]','ORIGINAL["artifact_sha256"]','"ORIGINAL_ARTIFACT_RUN_BINDING"']],
    ["download_counter_before_endpoint",find("Export.download_once"),['self.receipt["artifact_download_attempts"]=1','"DUPLICATE_ARTIFACT_DOWNLOAD"','"STORAGE_AUTHORIZATION_FORBIDDEN"','"ARCHIVE_BYTES_OR_DIGEST_MISMATCH"']],
    ["safe_storage_redirects",find("Export.signed_location"),['parsed.scheme=="https"','parsed.username is None','parsed.password is None','parsed.port in (None,443)','".blob.core.windows.net"','".githubusercontent.com"','".amazonaws.com"']],
    ["zip_path_and_kind_guards",find("validate_infos"),['"DUPLICATE_ZIP_MEMBER"','"ZIP_NUL_ORIGINAL_NAME"','"ZIP_LINK_OR_SPECIAL_FILE"','"ENCRYPTED_ZIP_NOT_ALLOWED"','"ZIP_TOTAL_SIZE_LIMIT"']],
    ["crc_and_complete_original_manifest",find("Export.preserve_members"),['"ZIP_MEMBER_CRC_MISMATCH"','set(records)==set(pins)|{"artifact-bindings.json"}','"ORIGINAL_MANIFEST_MEMBER_PIN_MISMATCH"','"ORIGINAL_RUN_IDENTITY_RUN_MISMATCH"']],
    ["git_write_scope",find("Export.api"),['("/git/blobs","/git/trees","/git/commits")','"UNAUTHORIZED_API_MUTATION"','"API_RESPONSE_TOO_LARGE"']],
    ["git_nonforce_and_redaction",find("Export.git"),['"--force"','"--no-verify"','x.startswith("+")','b"[REDACTED]"','"GIT_METADATA_LOG_TOO_LARGE"']],
    ["exact_carrier_commit",find("Export.publish_commit"),['"parents":[self.activation]','"CARRIER_DIFF_OUTSIDE_OWNED_SCOPE"','"CARRIER_DIFF_NOT_EXACT_ADDITIONS"','"PUBLIC_CARRIER_RECEIPT_BYTES"']],
    ["guarded_ref_update",find("Export.publish_ref"),['"REF_MOVED_OR_RETIRED_BEFORE_PUSH"','"EXPECTED_HEAD_HOOK_RECEIPT_MISMATCH"','"PUBLISHED_REF_READBACK_MISMATCH"','"EXACT_EXPECTED_HEAD_NONFORCE_SUCCESS"']],
    ["exact_hook",hook,['len(lines) != 1','tuple(fields[1:])!=(new,ref,old)','"x",encoding="utf-8"']],
    ["workflow_guardrails",workflow,["persist-credentials: false","cancel-in-progress: false","timeout-minutes: 30","--self-test","--run","/original.zip"]]
  ];
  for(const [id,body,fragments] of guards)check("retained_guard_"+id,fragments.every(x=>body.includes(x)));
  check("counter_written_before_artifact_request",find("Export.download_once").indexOf('self.receipt["artifact_download_attempts"]=1')<find("Export.download_once").indexOf('request=urllib.request.Request(API+'));
  check("one_download_call",count(find("Export.run"),"self.download_once()")===1);
  check("runtime_no_proof_commands",!/\b(?:lake build|lean4checker|lake env lean|subprocess\.run\(\["lean")\b/.test(controller+"\n"+workflow));
  check("baseline_engine_guards_unchanged",["Export.api","Export.preflight","Export.download_once","Export.preserve_members","Export.publish_ref","Export.git","Export.signed_location","validate_infos","main"].every(name=>beforeFunctions.find(x=>x.name===name).body===find(name)));
  return {checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks};
}
