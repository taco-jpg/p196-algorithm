function intakeOriginalPairData(scope){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),b64=eval("("+load("root797_base64_decode_linear_code")+")"),parse=eval("("+load("root199_lossless_json_code")+")");
 if(!["237t1","240diag1"].includes(scope))throw Error("Unknown fixed pair scope");
 const p="rootPairDATA_current",key=p+"_"+scope,m=load(key+"_markers"),dec=load(key+"_decoded"),r=load(key+"_receipt"),a=load(p+"_activation"),spec=a.exact_original_specs[scope],checks=[];
 const check=(name,pass)=>checks.push({name,pass:!!pass}),equal=(x,y)=>H.canon(x)===H.canon(y),leaf=r.stages.filter(x=>x.role==="leaf"),one=leaf[0],expectedProviders=scope==="237t1"?39:36,extras={};
 for(const x of m.EXTRA){
  if(extras[x.role])throw Error("Duplicate EXTRA role");
  const bytes=b64(x.base64),pieces=[];for(let j=0;j<bytes.length;j+=32768)pieces.push(Array.from(bytes.slice(j,j+32768),v=>"%"+v.toString(16).padStart(2,"0")).join(""));
  const body=decodeURIComponent(pieces.join("")),pin=H.fingerprint(body);extras[x.role]={metadata:x,body,pin};
  check("exact complete EXTRA identity:"+x.role,pin.bytes===x.bytes&&pin.sha256===x.sha256&&pin.git_blob_sha1===x.git_blob_sha1);
 }
 const log=extras.complete_raw_compiler_log;
 check("complete sole V1 public receipt",dec.transport_verified===true&&dec.files.length===1&&dec.files[0].role==="complete_public_receipt");
 check("original receipt bound to public manifest",equal(m.BOUND.original_receipt,Object.fromEntries(Object.entries(dec.manifest.original_receipt).filter(([k])=>k!=="permissions"))));
 check("fixed original archive",m.BOUND.artifact_id===spec.artifact_id&&m.BOUND.original_archive.bytes===spec.artifact_bytes&&m.BOUND.original_archive.sha256===spec.artifact_sha256);
 check("exact original run job head",m.BOUND.native_run_id===spec.run_id&&m.BOUND.native_job_id===spec.job_id&&m.BOUND.native_head===spec.head&&r.github.GITHUB_RUN_ID===String(spec.run_id)&&r.github.GITHUB_SHA===spec.head&&r.github.GITHUB_RUN_ATTEMPT==="1");
 check("exact executed task and fence",equal(r.task,load("root"+scope+"_native_activation").task)&&r.task.owner==="bowen"&&r.task.agentNumber===797);
 check("original runner and workflow identities",m.BOUND.original_runner.sha256===spec.runner_sha256&&m.BOUND.original_native_workflow.sha256===spec.native_workflow_sha256);
 check("exact original one-target scope",equal(r.target_order,spec.targets));
 check("one failed actual original leaf",leaf.length===1&&one.kind===spec.extra_public_log.expected_kind&&one.returncode===spec.extra_public_log.expected_returncode&&one.started===true&&one.status==="FAILED_ACTUAL_STAGE"&&r.p196_verification_subprocesses_started===1);
 check("raw compiler log bound to receipt",log&&log.metadata.path===spec.extra_public_log.path&&one.log.path===log.metadata.path&&log.pin.bytes===spec.extra_public_log.expected_bytes&&log.pin.bytes===one.log.bytes&&log.pin.sha256===one.log.sha256);
 const lines=log.body.split(/\r\n|[\n\r\v\f\x1c-\x1e\u0085\u2028\u2029]/);if(lines.at(-1)==="")lines.pop();
 const sensitive=/(authorization|bearer|BEGIN .*PRIVATE KEY|(?:password|passwd|credentials?|secret|token|cookie|access[_ -]?key|private[_ -]?key)\s*[:=]|gh[pousr]_[A-Za-z0-9]|github_pat_|AKIA[0-9A-Z]{16})/i;
 const rendered=lines.map(x=>sensitive.test(x)?"[REDACTED_SENSITIVE_LINE]":x.replace(/[a-z][a-z0-9+.-]*:\/\/\S+/gi,"[REDACTED_URL]")).join("\n");
 check("whole raw log reproduces prior rendered hook",rendered===spec.extra_public_log.known_rendered_hook_prefix&&Array.from(rendered).length===spec.extra_public_log.rendered_prefix_characters);
 check("zero accepted components or generated admitted objects",r.accepted_modules.length===0&&r.component_verified_prefix.length===0&&r.canonical_pool_admission===false&&r.generated_objects_preserved.length===0&&r.modules.every(x=>x.accepted===false)&&dec.manifest.admitted_modules.length===0);
 check("replay and audit were unrun",r.stages.every(x=>x.role!=="leaf"||x.kind===spec.extra_public_log.expected_kind));
 check("exact provider count and no provider reruns",r.restored_accepted_objects.length===expectedProviders&&r.restored_accepted_objects.every(x=>x.provider_compile_or_replay===false)&&r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0&&r.accepted_source_recompilations_started===0&&r.provider_reconstruction_attempts===0);
 check("runtime protected inputs unchanged",r.runtime_inputs_unchanged===true&&r.final_input_integrity_errors.length===0&&one.protected_unchanged===true&&equal(one.protected_before,one.protected_after));
 for(const [suffix,storeKey]of[[".lean","root"+scope+"_original_source_raw"],["Audit.lean","root"+scope+"_original_audit_raw"]]){
  const pin=H.fingerprint(load(storeKey)),name=spec.targets[0]+suffix,item=Object.entries(one.protected_before).find(([path])=>path.endsWith("/source/"+name));
  check("exact original protected source:"+name,!!item&&item[1].bytes===pin.bytes&&item[1].sha256===pin.sha256);
 }
 const ns=BigInt(r.current_runner_charge_ns),seconds=(ns/1000000000n)+"."+(ns%1000000000n).toString().padStart(9,"0");
 check("exact whole wrapper nanoseconds",r.current_runner_charge_seconds===seconds&&ns>BigInt(one.stage_elapsed_ns));
 check("old interrupted remainder remains unknown",r.old70705_status==="INTERRUPTED_UNKNOWN"&&r.unknown_historical_remainder==="UNQUANTIFIED"&&r.all_column50_seconds===null);
 check("DATA exports have zero native provider or git execution",m.DONE.native_calls===0&&m.DONE.provider_calls===0&&m.DONE.git_writes===0&&m.DONE.component_admission===false&&m.BOUND.native_calls===0&&m.BOUND.provider_calls===0&&m.BOUND.git_writes===0);
 check("DATA duration separate positive decimal",/^\d+\.\d+$/.test(m.DONE.transport_elapsed_seconds)&&Number(m.DONE.transport_elapsed_seconds)>0);
 check("only declared signed URL components redacted",Array.isArray(dec.manifest.receipt_redactions)&&dec.manifest.receipt_redactions.length===1&&dec.manifest.receipt_redactions.every(x=>x.removed_components.every(c=>["query","fragment"].includes(c))));
 check("no provider or admitted object export",dec.manifest.provider_file_exports===0&&dec.manifest.admitted_modules.length===0);
 let diagnostic=null;
 if(scope==="240diag1"){
  const marker=extras.complete_raw_diagnostic_markers,capture=extras.complete_raw_progress_capture,row=spec.extra_diagnostic,cap=parse(capture.body),records=marker.body.trimEnd().split("\n").map(x=>parse(x));
  check("diagnostic zero-admission original",r.diagnostic_only===true&&r.maximum_diagnostic_admissions===0&&r.diagnostic_object_admission===false&&r.diagnostic_compile_attempts===1&&r.diagnostic_default_replay==="NOT_REQUESTED"&&r.diagnostic_full_literal_audit==="NOT_REQUESTED");
  check("exact original marker identity",marker.metadata.path===row.marker_path&&marker.pin.bytes===row.marker_pin.bytes&&marker.pin.sha256===row.marker_pin.sha256&&marker.pin.git_blob_sha1===row.marker_pin.git_blob_sha1);
  check("original complete progress capture matches receipt and prior observation",capture.metadata.path===row.progress_capture_path&&capture.pin.bytes<=row.progress_capture_maximum_bytes&&equal(cap,r.diagnostic_progress)&&equal(cap,row.expected_capture)&&equal(cap,load("root516_current_checkpoint").diagnostic240_actual_observation.progress));
  check("34 complete exact markers and no acceptance",marker.body.endsWith("\n")&&marker.body.split("\n").length===35&&records.length===34&&equal(records,cap.records)&&cap.actual_record_count===34&&cap.expected_records===41&&cap.exact_expected_prefix===true&&cap.admission===false&&cap.trailing_partial_record_bytes===0);
  diagnostic={marker:marker.pin,progress_capture:capture.pin,last_complete_record:cap.last_complete_record,actual_record_count:34,expected_records:41,admission:false,original600_run_cause_inferred:false};
 }else check("ordinary native source failure scope",r.diagnostic_only!==true&&m.EXTRA.length===1);
 const out={schema:"p196-root797-original-pair-failure-custody-v1",status:checks.every(x=>x.pass)?"COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION":"INTAKE_FAILED",scope,original_run:spec.run_id,original_job:spec.job_id,original_head:spec.head,artifact:{id:spec.artifact_id,...m.BOUND.original_archive},complete_original_receipt:m.BOUND.original_receipt,complete_public_receipt:dec.manifest.public_receipt,raw_original_log:log.pin,actual_leaf_command:one.command,leaf_kind:one.kind,leaf_returncode:one.returncode,leaf_seconds_not_added:one.stage_elapsed_seconds,whole_original_charge_seconds:r.current_runner_charge_seconds,whole_original_charge_ns:String(r.current_runner_charge_ns),diagnostic,data_recovery:{run:load(p+"_run").id,job:load(key+"_job").id,head:load(p+"_activation_head"),transport_seconds:m.DONE.transport_elapsed_seconds,native_calls:0,provider_calls:0,git_writes:0},checks,check_count:checks.length,no_new_proof:true,global_p196:"UNRESOLVED"};
 store(key+"_extras",extras);store(key+"_intake",out);
 if(checks.some(x=>!x.pass))throw Error("Original pair intake "+scope+": "+checks.filter(x=>!x.pass).map(x=>x.name).join("; "));
 return out;
}
