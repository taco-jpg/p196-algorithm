
function reviewCustodySource(input,pin){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const {old,current,base,oldContract,contract,inverse,contractInverse,api,authorAPI,authorComparison,authorIndex,authorFiles,metadata}=input;
 ck("three_pin_old",eq(pin(old.text),old.pin));ck("three_pin_current",eq(pin(current.text),current.pin));
 ck("three_pin_base",eq(pin(base.text),base.pin));
 let f=old.text;
 for(const[i,r]of inverse.operations.entries()){
  ck("source_region_old_count_"+i,f.split(r.before).length-1===r.count);
  f=f.replace(r.before,r.after);
 }
 ck("source_complete_forward",f===current.text);
 let b=current.text;
 for(let i=inverse.operations.length-1;i>=0;i--){const r=inverse.operations[i];ck("source_region_new_count_"+i,b.split(r.after).length-1===r.count);b=b.replace(r.after,r.before);}
 ck("source_complete_inverse",b===old.text);ck("source_exact_seven_regions",inverse.operations.length===7);
 let co=JSON.parse(JSON.stringify(oldContract.value));
 for(const[i,r]of contractInverse.operations.entries()){
  ck("contract_old_presence_"+i,Object.hasOwn(co,r.key)===r.old_present);
  if(r.old_present)ck("contract_old_value_"+i,eq(co[r.key],r.before));
  if(r.new_present)co[r.key]=r.after;else delete co[r.key];
 }
 ck("contract_complete_forward_value",eq(co,contract.value));
 ck("contract_complete_forward_bytes",JSON.stringify(co,null,2)+"\n"===contract.text);
 for(let i=contractInverse.operations.length-1;i>=0;i--){const r=contractInverse.operations[i];if(r.old_present)co[r.key]=r.before;else delete co[r.key];}
 ck("contract_complete_inverse_bytes",JSON.stringify(co,null,2)+"\n"===oldContract.text);
 ck("contract_exact_four_fields",contractInverse.operations.length===4);
 for(const key of ["target","bindings","raw_log","expected_members","limits","request_scope","publication_scope","execution_scope","ready","activation_authorized"])
  ck("unchanged_contract_"+key,eq(oldContract.value[key],contract.value[key]));
 for(const r of [...api.own,...api.called]){
  const text=r.kind==="inherited"?base.text:current.text;
  ck("full_interval_"+r.kind+"_"+r.name,text.slice(r.start,r.end)===r.full);
  ck("full_pin_"+r.kind+"_"+r.name,eq(pin(r.full),r.full_pin));
  ck("signature_pin_"+r.kind+"_"+r.name,eq(pin(r.signature),r.signature_pin));
  ck("body_pin_"+r.kind+"_"+r.name,eq(pin(r.body),r.body_pin));
  ck("reconstruction_"+r.kind+"_"+r.name,r.signature+r.separator+r.body===r.full);
 }
 for(const r of api.methods){
  ck("method_interval_"+r.name,current.text.slice(r.start,r.end)===r.full);
  ck("method_pin_"+r.name,eq(pin(r.full),r.full_pin));
  ck("method_reconstruction_"+r.name,r.signature+r.separator+r.body===r.full);
 }
 ck("complete_21_top_blocks",api.own.length===21);ck("complete_8_class_methods",api.methods.length===8);
 ck("complete_12_inherited_helpers",api.called.length===12);
 for(const r of api.called){
  const own=api.own.find(x=>x.name===r.name);
  ck("inherited_current_full_"+r.name,own.full===r.full);
 }
 const guard=api.terminal_guard;
 ck("terminal_guard_interval",current.text.slice(guard.start,guard.end)===guard.full);
 ck("terminal_guard_pin",eq(pin(guard.full),guard.pin));
 for(const r of authorAPI.complete_current_blocks)ck("original_author_block_"+r.name,old.text.includes(r.complete_source));
 for(const r of authorComparison.complete_existing_blocks){
  ck("author_before_block_"+r.name,eq(pin(old.text.slice(r.before.start,r.before.end)),r.before.pin));
  ck("author_after_block_"+r.name,eq(pin(current.text.slice(r.after.start,r.after.end)),r.after.pin));
  ck("author_block_change_flag_"+r.name,
      (old.text.slice(r.before.start,r.before.end)===current.text.slice(r.after.start,r.after.end))===r.unchanged);
 }
 ck("author_19_old_blocks_exact",authorComparison.complete_existing_blocks.filter(r=>r.unchanged).length===19);
 ck("new_hash_helper_exact",current.text.includes(authorComparison.new_complete_hash_helper.text)&&base.text.includes(authorComparison.new_complete_hash_helper.text.trimEnd()));
 ck("new_hash_helper_pin",eq(pin(authorComparison.new_complete_hash_helper.text),authorComparison.new_complete_hash_helper.pin));
 for(const row of authorIndex.files){
  const d=authorFiles.find(x=>x.pin.git_blob===row.git_blob);
  ck("author_complete_path_"+row.path,!!d);
  if(d)ck("author_full_three_pins_"+row.path,eq(pin(d.text),{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256}));
 }
 ck("all20_author_paths",authorIndex.files.length===20);
 for(const[name,expected]of Object.entries(contract.value.bindings)){
  const d=metadata[name];ck("metadata_pin_"+name,eq(pin(d.text),expected));
 }
 const src=current.text,own=n=>api.own.find(r=>r.name===n).full,main=own("main"),cls=own("CustodyAPI"),hash=own("pin_file");
 const includes=[
 ["main_entry_deadline",'def main():\n    controller_deadline = time.monotonic() + LIMITS["controller_wall_seconds"]'],
 ["same_deadline_api",'api = CustodyAPI(token, output, controller_deadline)'],
 ["initial_hash_cap",'archive_hash_deadline = min(controller_deadline, time.monotonic() + LIMITS["hash_wall_seconds"])'],
 ["initial_stable_pin_and_deadline",'require(archive_pin == archive_file_pin and time.monotonic() <= archive_hash_deadline,'],
 ["final_hash_cap",'final_hash_deadline = min(controller_deadline, time.monotonic() + LIMITS["hash_wall_seconds"])'],
 ["final_hash_call",'archive_path, LIMITS["maximum_log_bytes"], final_hash_deadline)'],
 ["final_deadline_after_serialization",'require(time.monotonic() <= controller_deadline, "post-finalization controller deadline")'],
 ["success_revoked_status",'result["status"] = "STOPPED_WITH_PRESERVED_ARCHIVE_AND_PUBLICATION_JOURNAL"'],
 ["success_revoked_marker",'"complete_receipt_success_revoked": True'],
 ["receipt_write_after_fail",'result["finalization_failure"] = {'],
 ["single_archive_counter",'require(self.archive_requests == 0, "single existing recovery archive request")'],
 ["unknown_blob_no_retry",'require(sha not in self.expected_blobs, "unknown prior blob publication is never retried")'],
 ["full_readback", 'decoded == data'],
 ["content_scope",'"publications_are_unreferenced_content_addressed_blobs_only": True']
 ];
 for(const[n,s]of includes)ck(n,src.includes(s));
 ck("hash_checks_start_and_finish",hash.includes('require(now() <= deadline, "retained hash wall limit")')&&hash.includes("require(now() <= deadline and total == size and path.stat().st_size == size,"));
 ck("finalization_write_serialize_check_order",main.indexOf('encoded = base64.b64encode')<main.indexOf('require(time.monotonic() <= controller_deadline, "post-finalization controller deadline")'));
 const finalCatch=main.slice(main.lastIndexOf("        except BaseException as error:"));
 ck("late_finalize_exit_nonzero",finalCatch.includes("exit_code = 2")&&finalCatch.includes('atomic_json(output / "RESULT.json", result)'));
 ck("outer_stdout_qualification",contract.value.deadline_policy.remaining_stdout_delivery_hard_outer_minutes===20&&main.includes('"hard_outer_minutes_including_stdout": LIMITS["outer_wall_minutes"]'));
 ck("no_original_jobs_or_logs_endpoint",!src.includes('"/jobs/"')&&!src.includes('"/logs"'));
 ck("no_ref_tree_commit_endpoints",!src.includes('"/git/refs"')&&!src.includes('"/git/trees"')&&!src.includes('"/git/commits"'));
 ck("two_urllib_sites",(src.match(/self\.opener\.open\(/g)||[]).length===2);
 ck("git_only_subprocess",(src.match(/subprocess\.run\(/g)||[]).length===1&&src.includes('subprocess.run(["git", *args]'));
 ck("one_download_call",(main.match(/api\.download_archive\(/g)||[]).length===1);
 ck("latch_before_request",main.indexOf('"ARCHIVE_ACQUISITION.STARTED.json").open("xb")')<main.indexOf("api.download_archive(archive_path)"));
 ck("archive_retention_precedes_ZIP",main.indexOf('result["archive"] = api.put_blob(archive_bytes')<main.indexOf("read_members(archive_bytes)"));
 ck("expected17_members",contract.value.expected_members.length===17);
 ck("no_whitespace_normalization",own("split_utf8").includes('data.decode("utf-8", errors="strict")')&&!own("split_utf8").includes(".strip("));
 ck("no_automatic_retry_loop",!cls.includes("for retry")&&!cls.includes("while retry")&&cls.includes('"retry_count": 0'));
 return {schema:"p196-native47-archive-custody-independent-comparison-v1",
 status:checks.every(r=>r.pass)?"PASS_SOURCE_CONTROL_API":"FAIL",checks,
 counts:{checks:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length},
 current:current.pin,contract:contract.pin,whole_source_inverse:inverse.current,
 independent_current_api:api.current,
 inherited_history_comparison:input.interim_pin,inherited_history_passes:88,
 original_findings_resolved:["CONTROLLER_DEADLINE_AFTER_FINALIZATION","HASH_BOUND_DECLARATION"],
 pending:["Inert INPUTS/workflow","Fixed12 mocked fixture source/peer","Hosted Python AST and12-case execution","Immutable candidate and Root release"],
 invocation_counts:{Python_AST:0,fixture:0,controller:0,host:0,original47_endpoint:0,recovery_archive:0,raw_payload:0,Lean:0}};
}
