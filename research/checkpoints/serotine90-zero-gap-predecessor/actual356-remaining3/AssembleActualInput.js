function assembleRemaining3ActualInput(template,native,bindings,hostReview,records,U){
 const require=(v,m)=>{if(!v)throw Error("Remaining3 input assembly: "+m);};
 const pin=r=>({bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob});
 require(hostReview.status==="PASS_GENUINE_CURRENT_REMAINING3_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING","genuine host boundary not accepted");
 require(native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE","original decoders incomplete");
 require(records.native_peer_status==="PASS_INDEPENDENT_SOURCE_REVIEW_NO_SELECTED_SOURCE_CORRECTION"&&records.host_control_peer_pass===true,"source-review gates incomplete");
 U.assertIdentity(pin(native.original_log),pin(hostReview.original_log),"same native original LOG");
 U.assertIdentity(pin(bindings.original_log),pin(hostReview.original_log),"same binding original LOG");
 U.assertIdentity(pin(records.native_decoder_record),pin(hostReview.native_decoder),"host-bound native decoder");
 U.assertIdentity(pin(records.activation_record),pin(hostReview.activation),"host-bound activation");
 U.assertIdentity(pin(records.host_source_record),pin(hostReview.host_source),"host-bound controller");
 const root=bindings.files.find(x=>x.member==="receipts/current-component-binding.json"),effective=bindings.files.find(x=>x.member==="receipts/materialized-component-binding.json");
 require(root&&effective,"both exact original bindings required");
 const rootValue=JSON.parse(root.body),effectiveValue=JSON.parse(effective.body),started=native.files.find(x=>x.member==="stages/compiler-before-native/started.json");
 require(started&&typeof started.base64==="string","genuine initial environment observation unavailable; no guessed defaults");
 const raw=U.decodeCanonicalBase64(started.base64);U.assertIdentity(U.rawIdentity(raw),pin(started.record),"original compiler-started record");
 const start=U.parseLosslessJSON(U.utf8Decode(raw)).value,env=start.environment,toolPrefix=effectiveValue.runtime_root+"/runtime/toolchain/bin:";
 require(env&&typeof env.TMPDIR==="string"&&typeof env.PATH==="string"&&env.PATH.startsWith(toolPrefix),"observed environment does not join genuine runtime");
 const execution=hostReview.execution;
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])require(rootValue[k]===execution[k]&&effectiveValue[k]===execution[k],"current execution field "+k);
 const input=JSON.parse(JSON.stringify(template));
 require(Object.values(input.external_expected).every(x=>x===null)&&Object.keys(input.raw_files).length===0,"source template is not the unchanged NULL input");
 input.external_expected={host_controller_record:records.host_source_record,host_run_binding_record:records.activation_record,host_source_review:rootValue.root_input_review,host_actual_output_review:records.host_review_record.computed_git_blob??records.host_review_record.git_blob,original_job_log_record:hostReview.original_log,decoder_record:records.native_decoder_record,source_commit:execution.source_commit,base_commit:execution.base_commit,run_id:execution.run_id,job_id:execution.job_id,attempt:execution.attempt,workflow_name:rootValue.workflow_name,job_name:rootValue.job_name,runner_temp:env.TMPDIR,os_defpath:env.PATH.slice(toolPrefix.length),root_component_binding:{body:root.body,record:root.record},effective_component_binding:{body:effective.body,record:effective.record},raw_file_records:Object.fromEntries(native.files.map(x=>[x.member,x.record])),terminal_outcome:execution.terminal_outcome};
 input.raw_files=Object.fromEntries(native.files.map(x=>[x.member,{record:x.record,base64:x.base64}]));
 require(Object.keys(input.external_expected).length===19&&Object.keys(input.raw_files).length===native.files.length,"complete actual input shape");
 return input;
}
