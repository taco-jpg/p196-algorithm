/* Source-only preparation checks; no network, payload, Python or proof execution. */
function verifyBoundaryChunkRecovery(I,H){
  const checks=[];const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(id);};
  const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
  const apply=(s,patches,reverse=false)=>{for(const p of reverse?[...patches].reverse():patches){const a=reverse?p.after:p.before,b=reverse?p.before:p.after;if(s.slice(p.offset,p.offset+a.length)!==a)throw Error("PATCH_LOCATION_"+p.name);s=s.slice(0,p.offset)+b+s.slice(p.offset+a.length);}return s;};
  const blocks=s=>{const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=/^(    )?def ([A-Za-z_]\w*)\(/.exec(lines[i]);if(!m)continue;const n=m[1]?4:0;let j=i+1;for(;j<lines.length;j++){if(!lines[j].trim())continue;const k=lines[j].match(/^ */)[0].length;if(k<=n)break;}if(out[m[2]])throw Error("DUPLICATE_FUNCTION");out[m[2]]=lines.slice(i,j).join("\n").trimEnd()+"\n";}return out;};
  const balanced=s=>{const stack=[];for(let i=0;i<s.length;i++){const c=s[i];if(c==="#"){while(i<s.length&&s[i]!=="\n")i++;continue;}if(c==="'"||c==='"'){const triple=s.slice(i,i+3)===c.repeat(3);const q=triple?c.repeat(3):c;i+=q.length;let closed=false;for(;i<s.length;i++){if(s[i]==="\\"){i++;continue;}if(s.slice(i,i+q.length)===q){i+=q.length-1;closed=true;break;}}if(!closed)return false;continue;}if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){const x=stack.pop();if(x!=={"}":"{",")":"(","]":"["}[c])return false;}}return stack.length===0;};
  check("baseline_controller_actual_pin",H.pin(I.oldController).sha256==="74588affcba081f355d9451cdcc084a4a3e546af75ff99b7bac0e7dd0e289a8a");
  check("baseline_workflow_actual_pin",H.pin(I.oldWorkflow).sha256==="fdf80d60397fa42472c58d165824b3a4faaf858fa5fff5552cfcf72969003d6f");
  check("hook_exact_unchanged",H.pin(I.hook).sha256==="6fe6e5c9ea0a678cf3c9b3a2895cedde370bfb1793a8ef7eeeaa4b750ab5efc0");
  check("controller_nine_exact_forward_patches",I.controllerPatches.length===9&&apply(I.oldController,I.controllerPatches)===I.controller);
  check("controller_whole_inverse",apply(I.controller,I.controllerPatches,true)===I.oldController);
  check("workflow_one_exact_forward_patch",I.workflowPatches.length===1&&apply(I.oldWorkflow,I.workflowPatches)===I.workflow);
  check("workflow_whole_inverse",apply(I.workflow,I.workflowPatches,true)===I.oldWorkflow);
  const oldBlocks=blocks(I.oldController),newBlocks=blocks(I.controller);
  check("callable_inventory_unchanged",canon(Object.keys(oldBlocks).sort())===canon(Object.keys(newBlocks).sort()));
  const mutable=new Set(["validate_request","__init__","write_receipt","preserve_archive","preserve_controls","self_test"]);
  const bindings=[];
  for(const name of Object.keys(oldBlocks)){
    const same=oldBlocks[name]===newBlocks[name];
    check("function_"+name,mutable.has(name)?!same:same);
    bindings.push({name,changed:!same,baseline:H.pin(oldBlocks[name]),prepared:H.pin(newBlocks[name])});
  }
  check("only_six_changed_callables",bindings.filter(x=>x.changed).length===6);
  for(const name of ["MAX_ARCHIVE","MAX_MEMBER","MAX_TOTAL","MAX_MEMBERS","MAX_FILES","MAX_API","CHUNK","BUDGET"]){
    const pat=new RegExp("^"+name+"=.+$","m");
    check("cap_unchanged_"+name,I.oldController.match(pat)[0]===I.controller.match(pat)[0]);
  }
  for(const name of ["REPO","BRANCH","REMOTE_REF","GIT_URL","API","PACKET","REQUEST_PATH","WORKFLOW","TEMPLATE","CARRIER","ROOT","HERE"]){
    const pat=new RegExp("^"+name+"\\s*=.+$","m");
    check("scope_constant_unchanged_"+name,I.oldController.match(pat)[0]===I.controller.match(pat)[0]);
  }
  check("original_native_dictionary_unchanged",I.oldController.match(/^ORIGINAL = \{[\s\S]*?^\}/m)[0]===I.controller.match(/^ORIGINAL = \{[\s\S]*?^\}/m)[0]);
  check("request_original_identity_unchanged",canon(I.request.original)===canon(I.oldRequest.original));
  check("request_inactive_null_approval",I.request.status==="UNFROZEN"&&I.request.root_control_review===null&&I.request.expected_activation_parent_sha===null);
  check("request_exact_new_schema",I.request.schema==="p196-r95-fixed-original-chunk-recovery-request-v1");
  check("request_exact_storage_schema",I.request.storage_schema==="p196-boundary-chunk-only-storage-v1");
  check("request_exact_recovery_provenance",canon(I.request.recovery_provenance)===canon(I.recovery));
  check("request_authentic_one_plus_one_total_two",canon(I.request.original_artifact_acquisitions)===canon({prior:1,current:1,total:2})&&I.request.artifact_download_attempts===1);
  check("request_controls_match",I.request.controller_sha256===H.pin(I.controller).sha256&&I.request.workflow_sha256===H.pin(I.workflow).sha256&&I.request.hook_sha256===H.pin(I.hook).sha256);
  check("request_zero_native",I.request.proof_native_commands===0);
  check("prior_receipt_exact_pin",H.pin(I.priorReceipt).sha256==="89ef501ad4a142f44ca3a98a1a9d25e3c67d0c685ed730649d357d6c7820bfcf");
  check("prior_partial_exact_pin",H.pin(I.priorPartial).sha256==="4336014871ae696d7e1e09ecbf068cb17412f3df8877ae47be18d1ff74846924");
  check("inspection_exact_pin",H.pin(I.inspection).sha256==="e203e9c6ed487131dadf953e32a2cc27020f2405febcba67f606af4cfd2d0692");
  const prior=JSON.parse(I.priorReceipt),partial=JSON.parse(I.priorPartial);
  check("prior_transport_verified_one_acquisition",prior.original_zip_verified===true&&prior.artifact_download_attempts===1);
  check("prior_transport_failed_first_archive_post",prior.stage==="preserve-original-archive"&&prior.error==="API_HTTP_422"&&prior.created_git_blob_count===0&&prior.carrier_commit===null);
  check("prior_inventory_empty",canon(partial.created)==="{}");
  check("prior_original_identity_exact",canon(prior.original)===canon(I.request.original)&&canon(partial.original)===canon(I.request.original));
  check("recovery_fixed_prior_and_inspection",I.recovery.prior_transport.run_id===51846648827&&I.recovery.prior_transport.job_id===160289627001&&I.recovery.inspection.commit==="c2620f86bd6f683e1f53fbaab97c2730cdcf3aef");
  check("no_whole_archive_git_blob_call",!I.controller.includes('self.blob("original-artifact.zip"'));
  check("full_zip_git_identity_computed_not_stored",newBlocks.preserve_archive.includes("computed_whole=git_blob(raw)")&&!newBlocks.preserve_archive.includes("self.blob("+'"original-artifact.zip"'));
  check("whole_blob_fields_explicit_null_absent",newBlocks.preserve_archive.includes('"original_zip_git_blob":None,"original_zip_path":None')&&newBlocks.preserve_archive.includes('"original_zip_git_blob_status":"ABSENT"'));
  check("computed_identity_explicit_only",newBlocks.preserve_archive.includes('"computed_original_zip_git_blob_status":"COMPUTED_ONLY"'));
  check("entire_zip_size_sha_rechecked",newBlocks.preserve_archive.includes('len(raw)==ORIGINAL["artifact_bytes"] and sha(raw)==ORIGINAL["artifact_sha256"]'));
  check("per_execution_counter_guard_unchanged",newBlocks.download_once===oldBlocks.download_once&&newBlocks.download_once.includes('need(self.receipt["artifact_download_attempts"]==0,"DUPLICATE_ARTIFACT_DOWNLOAD")'));
  check("dynamic_current_and_total_counters",newBlocks.write_receipt.includes('"current":self.receipt["artifact_download_attempts"]')&&newBlocks.write_receipt.includes('"total":1+self.receipt["artifact_download_attempts"]'));
  check("preserve_requires_actual_current_one_total_two",newBlocks.preserve_archive.includes('self.receipt["original_artifact_acquisitions"]=={"prior":1,"current":1,"total":2}'));
  const chunkSize=2097152,length=54681896,count=Math.ceil(length/chunkSize);
  check("exact_27_chunks",count===27&&I.contract.expected_chunks.count===27);
  check("exact_last_chunk",length-26*chunkSize===155944&&I.contract.expected_chunks.last_chunk_bytes===155944);
  let cursor=0;for(let i=0;i<count;i++){const n=Math.min(chunkSize,length-cursor);check("chunk_geometry_"+String(i).padStart(2,"0"),cursor===i*chunkSize&&n>0&&n<=chunkSize);cursor+=n;}
  check("exact_gapless_zip_cover",cursor===length);
  check("copier_exact_chunk_loop",newBlocks.preserve_archive.includes('enumerate(range(0,len(raw),CHUNK))')&&newBlocks.preserve_archive.includes('path="archive_parts/part-"+str(index).zfill(4)+".bin"'));
  check("copier_exact_chunk_layout_guard",newBlocks.preserve_archive.includes('len(chunks)==27 and chunks[-1]["bytes"]==155944'));
  check("chunk_map_v2_and_each_pin",newBlocks.preserve_archive.includes('"schema":"p196-exact-consecutive-zip-chunks-v2"')&&newBlocks.preserve_archive.includes('"sha256":sha(part),"git_blob":blob'));
  check("actual_chunk_map_descriptor",newBlocks.preserve_archive.includes('"path":"archive_parts/CHUNKS.json","bytes":len(manifest_raw),')&&newBlocks.preserve_archive.includes('"sha256":sha(manifest_raw),"git_blob":manifest_blob'));
  check("inventory_v2_actual_files_only",newBlocks.preserve_controls.includes('"schema":"p196-carrier-file-inventory-v2"')&&newBlocks.preserve_controls.includes('"files":dict(self.entries)')&&newBlocks.preserve_controls.includes('"original-artifact.zip" not in self.entries'));
  check("receipt_v2_and_pending_before_compute",newBlocks.__init__.includes('"schema":"p196-original-byte-carrier-receipt-v2"')&&newBlocks.__init__.includes('"computed_original_zip_git_blob":None,"computed_original_zip_git_blob_status":"PENDING"'));
  check("worst_case_carrier_count_fits",255+27+1+2+4+4+2<=296,{maximum:295,cap:296,extra_provenance_files:0});
  check("failure_upload_keeps_original_zip",I.workflow.includes('PARTIAL_BLOBS.json\n            ${{ runner.temp }}/r95-head74-partial-original-carrier/original.zip\n'));
  check("workflow_same_time_and_sequential_concurrency",I.workflow.includes("timeout-minutes: 30")&&I.workflow.includes("cancel-in-progress: false")&&I.workflow.includes("group: p196-serotine95-original-byte-archive"));
  check("new_negative_request_cases_present",newBlocks.self_test.includes('{"storage_schema":"whole-zip"},{"recovery_provenance":None}')&&newBlocks.self_test.includes('{"original_artifact_acquisitions":{"prior":0,"current":1,"total":1}}'));
  check("python_delimiters_balanced",balanced(I.controller));
  check("failure_local_zip_path_matches_download",newBlocks.download_once.includes('archive=self.out/"original.zip"')&&I.workflow.includes("/r95-head74-partial-original-carrier/original.zip"));
  return {schema:"p196-boundary-chunk-recovery-author-static-checks-v1",status:"STATIC_PREPARATION_CHECKS_PASS",checks_passed:checks.length,checks_failed:0,checks,functions:bindings,
    python_execution:false,self_test_execution:false,native_proof_commands:0,artifact_acquisitions:0,
    limits:"Static source/identity review only. Python parsing and the existing self-test are runtime gates; no recovery or native validation has run."};
}
