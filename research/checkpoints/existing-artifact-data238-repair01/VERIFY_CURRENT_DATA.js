function verifyCurrentRecovery(files,H){
 const checks=[];const add=(id,ok,detail)=>checks.push({id,pass:Boolean(ok),detail});
 const p=JSON.parse(files["SCOPE_BINDINGS.json"]),d=JSON.parse(files["EXACT_DATA_DELTA.json"]);
 const w=files["DATA_EXPORTER.py"],wf=files["WORKFLOW.yml.txt"],t=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 const bw=files["reference/EXECUTED_DATA236R1_EXPORTER.py"],bf=files["reference/EXECUTED_DATA236R1_WORKFLOW.yml.txt"];
 const bt=JSON.parse(files["reference/EXECUTED_DATA236R1_ACTIVATION.TEMPLATE.json"]);
 const ba=JSON.parse(files["reference/EXECUTED_DATA236R1_ACTIVATION.json"]);
 const hook=JSON.parse(files["failure/ACTUAL_RENDERED_FAILURE_HOOK.json"]);
 const obs=JSON.parse(files["ACTUAL_FAILURE_OBSERVATION.json"]);
 const acct=JSON.parse(files["ACCOUNTING_BOUNDARY.json"]);
 const required=JSON.parse(files["ACTIVATION_REQUIREMENTS.json"]);
 const native=JSON.parse(files["reference/ORIGINAL_NATIVE_ACTIVATION.json"]);
 const specText=w.slice(w.indexOf("SPECS = ")+8,w.indexOf("\nHELPER_SHA256"));
 const specs=JSON.parse(specText),spec=specs[p.scope],er=spec.extra_public_log;
 add("exact_executed_baseline_worker",H.fingerprint(bw).git_blob_sha1==="8c45d8f5ee4f6fedb8e2ab9166799c51a18e1cce","whole body");
 add("exact_executed_baseline_workflow",H.fingerprint(bf).git_blob_sha1==="fb295f0e3ac17d8f206fc838e3133137db9c1e03","whole body");
 add("actual_baseline_activation_worker",ba.approved_controller_sha256===H.fingerprint(bw).sha256,"actual d7dc93 head");
 add("actual_baseline_activation_workflow",ba.approved_workflow_sha256===H.fingerprint(bf).sha256,"actual d7dc93 head");
 const peerPin=H.fingerprint(files["reference/EXECUTED_DATA236R1_GENUINE_CURRENT_REVIEW.json"]);
 add("actual_baseline_peer",H.canon(ba.current_data_review_pin)===H.canon([peerPin.bytes,peerPin.sha256]),"210/14 reused, no old suite");
 for(const [kind,base,current]of[["worker",bw,w],["workflow",bf,wf]]){
   add(kind+"_before_pin",H.canon(H.fingerprint(base))===H.canon(d[kind].before),"whole");
   add(kind+"_after_pin",H.canon(H.fingerprint(current))===H.canon(d[kind].after),"whole");
   let forward=base;
   for(const g of d[kind].groups){
     add(kind+"_forward_count_"+g.id,forward.split(g.before).length-1===g.occurrences,g.occurrences);
     forward=forward.split(g.before).join(g.after);
   }
   add(kind+"_whole_forward",forward===current,"byte equality");
   let back=current;
   for(const g of [...d[kind].groups].reverse()){
     add(kind+"_inverse_count_"+g.id,back.split(g.after).length-1===g.occurrences,g.occurrences);
     back=back.split(g.after).join(g.before);
   }
   add(kind+"_whole_inverse",back===base,"byte equality");
 }
 let ti=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 for(const op of d.template.operations){
   add("template_current_"+op.key,H.canon(ti[op.key])===H.canon(op.after),"exact current value");
   ti[op.key]=op.before;
 }
 add("template_whole_inverse",JSON.stringify(ti,null,2)+"\n"===files["reference/EXECUTED_DATA236R1_ACTIVATION.TEMPLATE.json"],"raw-byte equality");
 add("sole_scope",H.canon(Object.keys(specs))===H.canon([p.scope]),p.scope);
 const pairs={
 run_id:p.run_id,head:p.head,job_id:p.job_id,artifact_id:p.artifact_id,artifact_bytes:p.artifact_bytes,
 artifact_sha256:p.artifact_sha256,workflow_path:p.workflow_path,runner_sha256:p.runner_pin.sha256,
 targets:[p.module],conclusion:"failure"
 };
 for(const[k,v]of Object.entries(pairs))add("fixed_original_"+k,H.canon(spec[k])===H.canon(v),v);
 add("fixed_specs_metadata",H.canon(specs)===H.canon(JSON.parse(files["FIXED_ORIGINAL_ARTIFACTS.json"])),"exact");
 add("activation_specs",H.canon(specs)===H.canon(t.exact_original_specs),"exact");
 function pythonJsonSubset(value){
  if(value===null||typeof value==="boolean")return false;
  if(Array.isArray(value))return value.every(pythonJsonSubset);
  if(typeof value==="object")return Object.values(value).every(pythonJsonSubset);
  return typeof value==="string"||typeof value==="number"&&Number.isSafeInteger(value);
 }
 add("SPECS_Python_literal_subset",pythonJsonSubset(specs),"no JSON null/boolean tokens in executable data");
 add("current_worker_workflow_pin",wf.split(H.fingerprint(w).sha256).length-1===2,"two bootstrap bindings");
 add("current_worker_template_pin",t.approved_controller_sha256===H.fingerprint(w).sha256,"exact");
 add("current_workflow_template_pin",t.approved_workflow_sha256===H.fingerprint(wf).sha256,"exact");
 const helper=H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]);
 add("unchanged_reviewed_helper",helper.git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa",helper);
 add("helper_worker_and_template",w.includes('HELPER_SHA256 = "'+helper.sha256+'"')&&t.approved_helper_sha256===helper.sha256,"exact helper identity");
 add("helper_workflow_bindings",wf.split(helper.sha256).length-1===2,"two unchanged helper bindings");
 add("disabled_template",t.enabled===false&&t.status==="DISABLED_PENDING_GENUINE_DATA_REVIEW_CURRENT_CLAIM_AND_DEDUP","not an activation");
 for(const field of["activation_id","approved_preparation_commit","current_data_review_pin","task","approved_task_id","deduplication"])
  add("fresh_null_"+field,t[field]===null,"Root supplies actual fresh authority");
 add("template_no_native_provider_ref",t.native_runs===0&&t.provider_runs===0&&t.git_writes===0,"all zero");
 add("actor_guard_exact",w.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"')&&H.canon(t.required_actual_actor)===H.canon({owner:"bowen",agentNumber:797}),"no identity broadening");
 add("nonempty_task_guard_retained",w.includes('bool(task["taskId"].strip())')&&w.includes('bool(ACTIVATION["approved_task_id"].strip())'),"both IDs");
 add("task_fence_expiry_retained",w.includes('type(task["fence"]) is int and task["fence"] >= 1')&&w.includes('time.time() * 1000 < task["expiresAt"]'),"same active fence and expiry");
 add("dedicated_activation_scope",w.includes('ACTIVATION["scopes"] == ["'+p.scope+'"]')&&H.canon(t.scopes)===H.canon([p.scope]),"sole scope");
 add("dedicated_workflow_paths",wf.includes(p.proposed_root+"/ACTIVATION.json")&&wf.includes(p.proposed_workflow)&&wf.includes('scope: ["'+p.scope+'"]'),"all dedicated");
 add("review_alias",required.required_peer_alias===p.proposed_root+"/CURRENT_DATA_REVIEW.json"&&wf.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",100000)'),"operative peer alias required");
 const invariantSnippets=[
 ['read_only_permissions',"permissions:\n  contents: read\n  actions: read",wf],
 ['concurrency_no_cancel',"cancel-in-progress: false",wf],
 ['job_and_step_minutes',"timeout-minutes: 5",wf],
 ['step_minutes',"timeout-minutes: 4",wf],
 ['memory_limit',"resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))",w],
 ['cpu_limit',"resource.setrlimit(resource.RLIMIT_CPU, (120, 120))",w],
 ['output_file_limit',"resource.setrlimit(resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2))",w],
 ['get_deadline','time.monotonic() - START < 180',w],
 ['archive_raw_bound','MAX = 32 * 1024 * 1024',w],
 ['member_bound','len(z.infolist()) <= 256',w],
 ['safe_zip_path','not path.is_absolute() and ".." not in path.parts',w],
 ['safe_zip_file','stat.S_IFMT(mode) in (0, stat.S_IFREG)',w],
 ['exclusive_creation','with target.open("xb") as output:',w],
 ['archive_exact_hash','hashlib.sha256(data).hexdigest() == spec["artifact_sha256"]',w],
 ['original_run_head','run["head_sha"] == spec["head"]',w],
 ['original_receipt_head','report["github"]["GITHUB_SHA"] == spec["head"]',w],
 ['no_accepted_components','report["accepted_modules"] == [] and report["component_verified_prefix"] == []',w],
 ['native_runner_hash','hashlib.sha256(native_source).hexdigest() == spec["runner_sha256"]',w],
 ['data_literal_only','targets = ast.literal_eval(nodes[0])',w],
 ['no_provider_export','not (set(spec["targets"]) & set(provider_modules))',w],
 ['safe_credentialless_redirect','headers={"User-Agent": "P196-existing-artifact-DATA'+p.tag+'"}',w],
 ['failed_stage_rc','matching[0]["returncode"] == 1, "ORIGINAL_FAILED_LOG_STAGE"',w],
 ['receipt_log_hash','for key in ("bytes", "sha256"))',w],
 ['full_raw_extra','"base64": base64.b64encode(extra).decode("ascii")',w],
 ['safe_failure_metadata','safe["rate_limit_reset"] = error.headers.get("X-RateLimit-Reset")',w]
 ];
 for(const[id,s,body]of invariantSnippets)add(id,body.includes(s),"retained exact protected span");
 add("no_subprocess_engine",!w.includes("subprocess")&&!w.includes("os.system")&&!w.includes("git push"),"no new native/ref engine");
 add("helper_only_exec",w.split("exec(compile(").length-1===1&&w.includes('exec(compile(HELPER_SOURCE,'),"only exact reviewed helper");
 const nativeRunner=H.fingerprint(files["reference/ORIGINAL_NATIVE_RUNNER.py.txt"]);
 const nativeWorkflow=H.fingerprint(files["reference/ORIGINAL_NATIVE_WORKFLOW.yml.txt"]);
 add("actual_native_runner_binding",H.canon(nativeRunner)===H.canon(p.runner_pin)&&native.approved_runner_sha256===nativeRunner.sha256,"actual failed head");
 add("actual_native_workflow_binding",H.canon(nativeWorkflow)===H.canon(p.native_workflow_pin)&&native.approved_workflow_sha256===nativeWorkflow.sha256,"actual failed head");
 add("actual_native_target",H.canon(native.target_order)===H.canon([p.module]),"original sole target");
 add("actual_native_hook_function",H.fingerprint(files["reference/ORIGINAL_NATIVE_FAILURE_HOOK_FUNCTION.py.txt"]).git_blob_sha1==="dc878429cbcc66dbc15066ed241b53650852f9a3","unchanged actual hook");
 add("whole_actual_hook",H.canon(H.fingerprint(files["failure/ACTUAL_RENDERED_FAILURE_HOOK.json"]))===H.canon(p.hook_pin),"whole immutable hook");
 add("whole_actual_excerpt",H.canon(H.fingerprint(files["failure/ACTUAL_RENDERED_EXCERPT.txt"]))===H.canon(p.excerpt_pin),"whole immutable excerpt");
 add("hook_excerpt_identity",hook.log_excerpt===files["failure/ACTUAL_RENDERED_EXCERPT.txt"]&&hook.log_excerpt===er.known_rendered_hook_prefix,"same saved bytes");
 add("hook_actual_stage",hook.label==="01_"+p.module+"_compile"&&hook.status==="FAILED_ACTUAL_STAGE"&&hook.returncode===1,"actual compile rc1");
 add("hook_read_and_raw_counts",hook.source_log_bytes_read===p.log_read_bytes&&hook.source_log_bytes_total===p.log_bytes,"not invented lengths");
 add("rendered_character_count",Array.from(hook.log_excerpt).length===p.rendered_characters&&er.rendered_prefix_characters===p.rendered_characters,"Python character count");
 add("rendered_UTF8_count",H.fingerprint(hook.log_excerpt).bytes===p.rendered_utf8_bytes,"separate from raw bytes");
 add("hook_leaf_only",hook.stage_elapsed_seconds===p.leaf_seconds&&hook.charge_scope==="closed_leaf_stage","not whole wrapper");
 add("raw_log_scope",er.path==="logs/01_"+p.module+"_compile.log"&&er.expected_bytes===p.log_bytes&&er.source_log_bytes_read===p.log_read_bytes,"complete member expected");
 if(p.hook_truncated){
  add("actual_truncated_flag",hook.excerpt_truncated===true&&p.log_read_bytes===16384&&p.log_bytes>16384,"strict observed boundary");
  add("truncated_guard",w.includes('row["rendered_prefix_characters"] == '+p.rendered_characters+' and')&&w.includes('"ACTUAL_TRUNCATED_HOOK_BOUNDARY"'),"fixed current prefix bound");
  add("truncated_prefix_comparison",w.includes('safe_text[:row["rendered_prefix_characters"]] =='),"actual observed prefix, full raw independently required");
 }else{
  add("actual_complete_flag",hook.excerpt_truncated===false&&p.log_read_bytes===p.log_bytes&&p.log_bytes<=16384,"strict observed whole boundary");
  add("complete_raw_guard",w.includes('row["source_log_bytes_read"] == '+p.log_bytes+' and')&&w.includes('"ACTUAL_COMPLETE_RENDERED_HOOK_BOUNDARY"'),"fixed current complete read");
  add("complete_rendered_comparison",w.includes('require(safe_text == row["known_rendered_hook_prefix"]')&&!w.includes('safe_text[:row["rendered_prefix_characters"]] =='),"whole sanitized text equality");
 }
 add("full_raw_still_unknown",obs.full_raw_log_pin===null&&obs.full_original_receipt_pin===null&&obs.whole_original_cost_seconds===null,"no premature raw custody");
 add("whole_cost_unknown",acct.whole_original_native_cost_seconds===null,"never inferred from leaf");
 add("permanent_unknown_remainder",acct.exact_total_seconds===null&&acct.old70705==="INTERRUPTED_UNKNOWN"&&acct.unknown_remainder==="UNQUANTIFIED","unchanged unknown cost");
 add("accounting_observation",acct.preparation_observed_known_lower_bound_seconds==="9200.6377303019926"&&acct.observed_closed_leaf_seconds_included_not_added===p.leaf_seconds,"current observation only");
 add("operative_accounting_unset",acct.operative_ledger===null&&acct.data_transport_seconds===null,"fresh values unavailable");
 const out=JSON.parse(files["REQUIRED_OUTPUTS.json"]);
 add("V1_and_EXTRA_mandatory",out.all_required===true&&out.helper_failed_is_not_success===true&&out.required_prefixes.includes("P196_PUBLIC_EVIDENCE_V1 ")&&out.required_prefixes.includes("P196_DATA"+p.tag+"_EXTRA "),"DONE alone is not success");
 add("zero_object_admission",out.no_native_admission===true&&out.objects_expected===0,"DATA only");
 return {schema:"p196-"+p.scope+"-current-author-data-comparisons-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_count:checks.length,checks,old_suites_rerun:0,python_native_helper_or_artifact_execution:0};
}
