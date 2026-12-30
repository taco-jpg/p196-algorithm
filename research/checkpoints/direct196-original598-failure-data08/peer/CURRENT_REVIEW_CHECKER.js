function exactLineDelta(oldRaw,newRaw){
 const a=oldRaw.match(/[^\n]*\n|[^\n]+$/g)||[],b=newRaw.match(/[^\n]*\n|[^\n]+$/g)||[];
 const dp=Array.from({length:a.length+1},()=>Array(b.length+1).fill(0));
 for(let i=a.length-1;i>=0;i--)for(let j=b.length-1;j>=0;j--)dp[i][j]=a[i]===b[j]?1+dp[i+1][j+1]:Math.max(dp[i+1][j],dp[i][j+1]);
 let i=0,j=0,oa=0,nb=0,edits=[],active=null;
 const flush=()=>{if(active){edits.push(active);active=null;}};
 while(i<a.length||j<b.length){
  if(i<a.length&&j<b.length&&a[i]===b[j]){flush();oa+=a[i].length;nb+=b[j].length;i++;j++;}
  else{if(!active)active={old_start:oa,new_start:nb,before:"",after:""};if(j<b.length&&(i===a.length||dp[i][j+1]>=dp[i+1][j])){active.after+=b[j];nb+=b[j].length;j++;}else{active.before+=a[i];oa+=a[i].length;i++;}}
 }flush();return edits;
}
function applyExact(raw,edits,inverse=false){let out="",cursor=0;for(const e of edits){const start=inverse?e.new_start:e.old_start,before=inverse?e.after:e.before,after=inverse?e.before:e.after;if(raw.slice(start,start+before.length)!==before)throw Error("span mismatch");if(start<cursor)throw Error("overlap");out+=raw.slice(cursor,start)+after;cursor=start+before.length;}return out+raw.slice(cursor);}

function review(I,H,D){
 const checks=[];const add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const W=I.worker.raw,F=I.workflow.raw,T=I.template.doc,BW=I.baseline_worker.raw,BF=I.baseline_workflow.raw;
 const spec=JSON.parse(W.match(/^SPEC = (.*)$/m)[1]),S=I.delta.doc.spec,old=I.failure.doc;
 for(const k of ["worker","workflow","template","delta","baseline_worker","baseline_workflow","failure","original_log","original_job"]){add("whole_identity_"+k,H.fingerprint(I[k].raw).git_blob_sha1===I[k].pin.git_blob_sha1);}
 for(const kind of ["worker","workflow"]){const before=I["baseline_"+kind].raw,after=I[kind].raw,edits=D.exactLineDelta(before,after);add(kind+"_forward_inverse",D.applyExact(before,edits)===after&&D.applyExact(after,edits,true)===before,{groups:edits.length});}
 add("fixed_spec_three_way",JSON.stringify(spec)===JSON.stringify(S)&&JSON.stringify(spec)===JSON.stringify(T.fixed_spec));
 const tuple={run_id:old.run_id,job_id:old.job_id,head:old.head,attempt:old.run_attempt,artifact_id:old.artifact.id,artifact_bytes:old.artifact.size_in_bytes,artifact_sha256:old.artifact.digest.slice(7),log_bytes:old.complete_compile_log.bytes,log_sha256:old.complete_compile_log.sha256,original_task_id:old.task.taskId};
 for(const [k,v] of Object.entries(tuple))add("actual_original_"+k,spec[k]===v);
 add("full_raw_log_972",I.original_log.pin.bytes===972&&I.original_log.pin.sha256===spec.log_sha256&&I.original_log.raw.endsWith("\n"));
 const markerLine=I.original_job.raw.split("\n").find(s=>s.includes("P196_LEAF_FAILURE "));const marker=JSON.parse(markerLine.slice(markerLine.indexOf("P196_LEAF_FAILURE ")+18));
 add("actual_single_compile_marker",marker.returncode===1&&marker.source_log_bytes_total===972&&marker.excerpt_truncated===false&&marker.label==="01_P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor_compile");
 add("actual_marker_rendered_raw_join",marker.log_excerpt+"\n"===I.original_log.raw);
 add("whole_original_cost_not_guessed",old.whole_runner_seconds===null&&!W.includes("whole_runner_seconds"));
 add("receipt_bound_4MiB",spec.receipt_max_bytes===4194304&&W.includes('one(SPEC["receipt_suffix"],SPEC["receipt_max_bytes"])'));
 add("two_unique_unencrypted_members",W.includes('len(matches)==1 and 0<matches[0].file_size<=maximum')&&W.includes('not info.is_dir() and not (info.flag_bits&1)')&&W.includes('len(data)==info.file_size'));
 add("zip_bound_preserved",W.includes('len(infos)<=100 and sum(x.file_size for x in infos)<=16*1024*1024'));
 add("receipt_identity_current_scope",W.includes('receipt["github"]["GITHUB_SHA"]==SPEC["head"]')&&W.includes('receipt["task"]["taskId"]==SPEC["original_task_id"]'));
 add("receipt_failed_first_compile_only",W.includes('receipt["accepted_modules"]==[]')&&W.includes('receipt["p196_verification_subprocesses_started"]==1')&&W.includes('receipt["accepted_source_recompilations_started"]==0')&&W.includes('receipt["accepted_provider_replays_started"]==0'));
 add("single_leaf_full_log_bound",W.includes('len(leaves)==1 and leaves[0]["kind"]=="compile" and leaves[0]["returncode"]==1')&&W.includes('leaves[0]["log"]["bytes"]==SPEC["log_bytes"]')&&W.includes('leaves[0]["log"]["sha256"]==SPEC["log_sha256"]'));
 add("strict_UTF8_and_JSON_before_release",W.includes('original.decode("utf-8",errors="strict")')&&W.includes('value=json.loads(text)')&&W.includes('log.decode("utf-8",errors="strict")'));
 add("literal_URL_only_replacement",W.includes('for match in re.finditer')&&W.includes('item=json.loads(match.group())')&&W.includes('not item.startswith(("http://","https://"))')&&W.includes('for start,end,replacement in reversed(replacements): text=text[:start]+replacement+text[end:]'));
 add("query_fragment_credential_selection",W.includes('parse_qsl(p.query,keep_blank_values=True)')&&W.includes('parse_qsl(p.fragment,keep_blank_values=True)')&&W.includes('{"sig","signature","token","access_token","jwt"}')&&W.includes('k.startswith(("x-amz-","x-goog-"))'));
 add("signed_URL_query_fragment_removed",W.includes('urlunsplit((p.scheme,p.netloc,p.path,"",""))')&&W.includes('"NO_URL_USERINFO"'));
 add("original_URL_only_hashed_in_map",W.includes('"original_url_sha256"')&&W.includes('"original_url_bytes"')&&W.includes('"original_json_character_span"')&&!W.includes('"original_url":'));
 add("secret_patterns_fail_closed",W.includes('pattern.search(public) is None and TOKEN.encode() not in public')&&W.includes('NO_PUBLIC_CREDENTIAL_BYTES'));
 add("nested_secret_keys_fail_closed",W.includes('stack=[json.loads(text)]')&&W.includes('key.casefold() in secret_keys')&&W.includes('NO_SECRET_KEY_VALUE')&&W.includes('elif isinstance(item,list): stack.extend(item)'));
 add("raw_log_and_wire_current_token_absent",W.includes('TOKEN.encode("utf-8") not in log')&&W.includes('TOKEN not in wire'));
 add("complete_original_receipt_identity_exported",W.includes('"original_receipt":digest(original)')&&W.includes('"redaction_changes":changes'));
 add("two_complete_file_inventories",W.includes('"public/LEAN_VERIFICATION.redacted.json"')&&W.includes('"complete_original_failed_compile_log"')&&W.includes('**digest(x["data"])'));
 add("raw_chunk_32768",W.includes('range(0,len(data),32768)')&&W.includes('data[offset:offset+32768]'));
 add("per_chunk_identity_order",W.includes('"file":index,"index":offset//32768')&&W.includes('"raw_bytes":len(chunk),"sha256":hashlib.sha256(chunk).hexdigest()'));
 add("BEGIN_END_whole_manifest",W.includes('"event":"BEGIN"')&&W.includes('"event":"END","manifest_sha256":manifest_sha,"files":len(files),"chunks":chunks'));
 add("wire_line_total_limits",W.includes('size<=65536 and wire_bytes<=8*1024*1024')&&W.includes('wire_bytes+=size'));
 add("ASCII_frames_flush_newlines",W.includes('ensure_ascii=True,sort_keys=True,separators=')&&W.includes('print(wire,end="",flush=True)'));
 add("deadline_each_emit",W.includes('def emit(record):\n        nonlocal wire_bytes\n        remaining()'));
 add("fixed_readonly_metadata_API",W.includes('require(path in allowed,"FIXED_METADATA_ENDPOINT")')&&!/method\s*=\s*["'](?:POST|PUT|PATCH|DELETE)["']/.test(W));
 add("storage_request_has_no_Authorization",W.includes('req=urllib.request.Request(location,headers={"User-Agent":"P196-original-log-DATA08"})'));
 add("approved_source_workflow_review_binding",W.includes('ACTIVATION["approved_controller"]==digest(WORKER_SOURCE)')&&W.includes('ACTIVATION["approved_workflow"]==digest(WORKFLOW_SOURCE)')&&W.includes('ACTIVATION["current_data_review"]==digest(REVIEW_SOURCE)'));
 add("root_owner_task_fence_lease",W.includes('task["agentNumber"]==797 and task["owner"]=="bowen"')&&W.includes('task["resultEventId"] is None')&&W.includes('type(task["fence"]) is int and task["fence"]>=1')&&W.includes('time.time_ns()//1000000<ACTIVATION["task"]["expiresAt"]'));
 add("fixed_main_first_push_attempt",W.includes('os.environ.get("GITHUB_REF_NAME")=="main"')&&W.includes('os.environ.get("GITHUB_EVENT_NAME")=="push"')&&W.includes('os.environ.get("GITHUB_RUN_ATTEMPT")=="1"'));
 add("workflow_readonly_permissions",F.includes("permissions:\n  contents: read\n  actions: read"));
 add("workflow_one_fixed_scope",F.includes('scope: ["598-original-failure-receipt"]')&&F.includes("max-parallel: 1")&&F.includes("cancel-in-progress: false"));
 add("workflow_exact_worker_pin",F.includes(JSON.stringify({bytes:I.worker.pin.bytes,sha256:I.worker.pin.sha256,git_blob_sha1:I.worker.pin.git_blob_sha1})));
 add("workflow_exact_scope_paths",F.includes("research/checkpoints/direct196-original598-failure-data08/ACTIVATION.json")&&F.includes('.github/workflows/p196-original598-failure-data08.yml'));
 add("bootstrap_resource_bounds",F.includes("signal.setitimer(signal.ITIMER_REAL,210)")&&F.includes("(512*1024**2,512*1024**2)")&&F.includes("(60,60)")&&F.includes("(16*1024**2,16*1024**2)"));
 add("bootstrap_current_head_and_duplicate_keys",F.includes('commit=os.environ["GITHUB_SHA"]')&&F.includes('object_pairs_hook=unique')&&F.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",262144)'));
 add("bootstrap_pinned_namespace_only",F.includes('exec(compile(source,"REVIEWED_FIXED_FAILURE_DATA_RECOVERY.py","exec"),namespace)')&&F.includes('"BOOTSTRAP_START_NS":started'));
 add("bootstrap_failure_type_only",F.includes('"error_type":type(error).__name__')&&!F.includes('str(error)'));
 add("no_worker_native_or_process_mutation",!/(?:subprocess\.|os\.system\(|os\.popen\(|Popen\(|exec\(|eval\(|open\([^\n]+,[ ]*["'](?:w|a))/m.test(W));
 add("no_native_provider_Git_authority",T.native_runs===0&&T.provider_runs===0&&T.git_writes===0&&W.includes('"proof_admission":False'));
 add("disabled_template",T.enabled===false&&T.status==="DISABLED_PENDING_CURRENT_REVIEW_AND_ROOT_CLAIM");
 for(const key of ["approved_controller","approved_workflow","current_data_review","task","approved_task_id","activation_id"])add("fresh_null_"+key,T[key]===null);
 return {checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),qualification:"Current pure-JavaScript source/identity/forward-inverse inspection only. No candidate Python, network recovery, native, provider, old DATA07 suite or ref execution."};
}
