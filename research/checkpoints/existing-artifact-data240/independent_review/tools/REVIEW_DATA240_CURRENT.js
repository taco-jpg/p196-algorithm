
return function reviewDATA240(F, refs, descriptor, index, H) {
  const rows=[];
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const add=(name,pass,evidence)=>rows.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
  const pin=t=>H.fingerprint(t);
  const D=JSON.parse(F["EXACT_DATA_DELTA.json"]);
  const W=F["DATA_EXPORTER.py"], Y=F["WORKFLOW.yml.txt"], T=JSON.parse(F["ACTIVATION.TEMPLATE.json"]);
  const A=JSON.parse(F["AUTHOR_PREPARATION_REPORT.json"]);
  const S=JSON.parse(F["SCOPE_BINDINGS.json"]);
  const P=JSON.parse(refs.actual_peer.text), Act=JSON.parse(refs.actual_activation.text);
  const I=JSON.parse(refs.baseline_success_intake.text);
  const O=JSON.parse(refs.observation.text), Art=JSON.parse(refs.artifact_metadata.text).artifacts;
  const B=JSON.parse(refs.run_binding.text), K=JSON.parse(refs.hook.text);
  for(const row of index.members) {
    add("whole candidate member "+row.path,typeof F[row.path]==="string"&&eq(pin(F[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));
  }
  add("exact25 candidate paths",index.members.length===25&&Object.keys(F).length===25&&new Set(index.members.map(r=>r.path)).size===25);
  for(const [k,path] of Object.entries({actual_worker:"reference/EXECUTED_DATA236R2_EXPORTER.py",actual_workflow:"reference/EXECUTED_DATA236R2_WORKFLOW.yml.txt",actual_activation:"reference/EXECUTED_DATA236R2_ACTIVATION.json",actual_peer:"reference/EXECUTED_DATA236R2_GENUINE_REVIEW.json",native_runner:"reference/ORIGINAL_NATIVE_RUNNER.py.txt",native_workflow:"reference/ORIGINAL_NATIVE_WORKFLOW.yml.txt",run_binding:"failure/ACTUAL_RUN_AND_ARTIFACT.json",hook:"failure/ACTUAL_RENDERED_FAILURE_HOOK.json"})) {
    add("independent actual publication "+k,refs[k].whole_read===true&&refs[k].text===F[path],refs[k].pin);
  }
  add("actually executed baseline head",I.data_recovery.head==="da496d6aee83b17cd8d316f2bab33c4853bc46ad");
  add("actual successful DATA run/job",I.data_recovery.run===52595067154&&I.data_recovery.job===162746188148);
  add("actual baseline complete23 custody",I.check_count===23&&I.checks.length===23&&I.checks.every(x=>x.pass));
  add("actual baseline DATA only",I.data_recovery.native_calls===0&&I.data_recovery.provider_calls===0&&I.data_recovery.git_writes===0);
  add("actual baseline reviewed worker",eq(P.current_worker,refs.actual_worker.pin)&&Act.approved_controller_sha256===refs.actual_worker.pin.sha256);
  add("actual baseline reviewed workflow",eq(P.current_workflow,refs.actual_workflow.pin)&&Act.approved_workflow_sha256===refs.actual_workflow.pin.sha256);
  add("actual baseline current peer bytes",eq(Act.current_data_review_pin,[refs.actual_peer.pin.bytes,refs.actual_peer.pin.sha256]));
  add("prior177/14 reused authority",P.comparisons.total===177&&P.assessments.total===14&&P.candidate_corrections===0);
  add("baseline actual actor797",Act.task.agentNumber===797&&Act.task.owner==="bowen"&&Act.enabled===true);
  for(const [part,beforePath,afterPath,count] of [
    ["worker","reference/EXECUTED_DATA236R2_EXPORTER.py","DATA_EXPORTER.py",8],
    ["workflow","reference/EXECUTED_DATA236R2_WORKFLOW.yml.txt","WORKFLOW.yml.txt",4]
  ]) {
    const x=D[part]; add(part+" group count",x.groups.length===count);
    add(part+" complete preimage identity",eq(pin(F[beforePath]),x.before));
    add(part+" complete current identity",eq(pin(F[afterPath]),x.after));
    let f=F[beforePath];
    for(const g of x.groups) {
      add(part+" forward occurrence "+g.id,f.split(g.before).length-1===g.occurrences);
      f=f.split(g.before).join(g.after);
    }
    add(part+" full forward equality",f===F[afterPath]);
    let b=F[afterPath];
    for(const g of [...x.groups].reverse()) {
      add(part+" inverse occurrence "+g.id,b.split(g.after).length-1===g.occurrences);
      b=b.split(g.after).join(g.before);
    }
    add(part+" full inverse equality",b===F[beforePath]);
  }
  let bt=JSON.parse(F["reference/EXECUTED_DATA236R2_ACTIVATION.TEMPLATE.json"]);
  let tt=JSON.parse(F["ACTIVATION.TEMPLATE.json"]);
  add("template six exact operations",D.template.operations.length===6);
  add("template before pin",eq(pin(F["reference/EXECUTED_DATA236R2_ACTIVATION.TEMPLATE.json"]),D.template.before));
  add("template current pin",eq(pin(F["ACTIVATION.TEMPLATE.json"]),D.template.after));
  for(const op of D.template.operations) {
    add("template forward presence/value "+op.key,Object.prototype.hasOwnProperty.call(bt,op.key)===op.before_present&&(!op.before_present||eq(bt[op.key],op.before)));
    if(op.after_present)bt[op.key]=op.after;else delete bt[op.key];
  }
  add("template whole forward text",JSON.stringify(bt,null,2)+"\n"===F["ACTIVATION.TEMPLATE.json"]);
  for(const op of [...D.template.operations].reverse()) {
    add("template inverse presence/value "+op.key,Object.prototype.hasOwnProperty.call(tt,op.key)===op.after_present&&(!op.after_present||eq(tt[op.key],op.after)));
    if(op.before_present)tt[op.key]=op.before;else delete tt[op.key];
  }
  add("template whole inverse text",JSON.stringify(tt,null,2)+"\n"===F["reference/EXECUTED_DATA236R2_ACTIVATION.TEMPLATE.json"]);
  const specs=JSON.parse(W.slice(W.indexOf("SPECS = ")+8,W.indexOf("\nHELPER_SHA256")));
  const spec=specs["240"];
  add("sole240 fixed archive",eq(Object.keys(specs),["240"]));
  add("template specs equal executable",eq(T.exact_original_specs,specs));
  for(const key of ["run_id","job_id","head","artifact_id","artifact_bytes","artifact_sha256"]) {
    add("actual fixed "+key,spec[key]===B[key]&&S[key]===B[key]&&descriptor.original_artifact[key]===B[key]&&A.original_artifact[key]===B[key]);
  }
  add("actual observation binding",eq(O.binding,B));
  add("actual hook whole origin",eq(O.actual_failure_hook,K)&&refs.hook.text===F["failure/ACTUAL_RENDERED_FAILURE_HOOK.json"]);
  add("artifact metadata one object",Art.length===1);
  add("artifact metadata identity",Art[0].id===spec.artifact_id&&Art[0].size_in_bytes===spec.artifact_bytes&&Art[0].digest==="sha256:"+spec.artifact_sha256);
  add("artifact metadata run/head",Art[0].workflow_run.id===spec.run_id&&Art[0].workflow_run.head_sha===spec.head&&Art[0].expired===false);
  add("actual timeout and empty hook",K.returncode===-15&&K.source_log_bytes_total===0&&K.source_log_bytes_read===0&&K.log_excerpt===""&&K.excerpt_truncated===false);
  add("actual leaf exact observation",K.stage_elapsed_ns===600028005673&&K.stage_elapsed_seconds==="600.028005673"&&K.charge_scope==="closed_leaf_stage");
  add("expected sole module",eq(spec.targets,["OneEightLow111FourMiddleSuccessor"]));
  add("original native runner pin",spec.runner_sha256===refs.native_runner.pin.sha256&&eq(S.runner_pin,refs.native_runner.pin));
  add("original native workflow pin",eq(S.native_workflow_pin,refs.native_workflow.pin));
  add("original native workflow path",spec.workflow_path===".github/workflows/p196-four-middle-successor-core.yml");
  const nativeTargets=JSON.parse(refs.native_runner.text.match(/^TARGETS = (.*)$/m)[1]);
  add("original TARGETS literal data only",nativeTargets.length===1&&nativeTargets[0].module===spec.targets[0]);
  add("original exact source observed",eq([nativeTargets[0].source_pin[0],nativeTargets[0].source_pin[1],nativeTargets[0].source_git_sha1],[O.source.bytes,O.source.sha256,O.source.git_blob_sha1]));
  add("exact failed log path",spec.extra_public_log.path==="logs/01_OneEightLow111FourMiddleSuccessor_compile.log"&&K.label==="01_OneEightLow111FourMiddleSuccessor_compile");
  add("no invented original empty evidence",spec.extra_public_log.expected_bytes===0&&spec.extra_public_log.source_log_bytes_read===0&&spec.extra_public_log.rendered_prefix_characters===0&&spec.extra_public_log.known_rendered_hook_prefix===""&&F["failure/ACTUAL_RENDERED_EXCERPT.txt"]==="");
  add("actual stage code -15 required",W.includes('matching[0]["returncode"] == -15, "ORIGINAL_FAILED_LOG_STAGE"'));
  add("raw log unique compile stage required",W.includes('require(len(matching) == 1 and matching[0]["kind"] == "compile"'));
  add("raw bytes and SHA from original receipt",W.includes('require(all(identity[key] == matching[0]["log"][key]\n                    for key in ("bytes", "sha256")) and\n                identity["bytes"] == row["expected_bytes"], "ORIGINAL_FAILED_LOG_IDENTITY")'));
  add("strict zero boundary",W.includes('"ACTUAL_EMPTY_TIMEOUT_LOG_BOUNDARY"')&&W.includes('row["expected_bytes"] == 0'));
  add("complete rendered equality",W.includes('require(safe_text == row["known_rendered_hook_prefix"],\n                "KNOWN_COMPLETE_RENDERED_FAILED_LOG")'));
  add("EXTRA base64 actual member bytes",W.includes('"base64": base64.b64encode(extra).decode("ascii")'));
  add("unchanged helper full identity",pin(F["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"&&eq(pin(F["PUBLIC_EVIDENCE_EXPORT.py"]),D.helper.pin)&&D.helper.changes===0);
  add("helper hash in worker",W.includes('HELPER_SHA256 = "'+D.helper.pin.sha256+'"'));
  add("helper hash in template",T.approved_helper_sha256===D.helper.pin.sha256);
  add("worker hash in template",T.approved_controller_sha256===pin(W).sha256);
  add("workflow hash in template",T.approved_workflow_sha256===pin(Y).sha256);
  add("worker hash twice in workflow",Y.split(pin(W).sha256).length-1===2);
  add("helper hash twice in workflow",Y.split(D.helper.pin.sha256).length-1===2);
  add("only static original TARGETS parsed",W.includes('targets = ast.literal_eval(nodes[0])')&&W.includes('len(nodes) == 1'));
  add("no original native runner execution",!W.includes('exec(native_source')&&!W.includes('compile(native_source')&&!W.includes('subprocess')&&!W.includes('os.system'));
  add("no accepted failed component",W.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'));
  add("no canonical admission",W.includes('report["canonical_pool_admission"] is False'));
  add("no provider export",W.includes('not (set(spec["targets"]) & set(provider_modules))'));
  add("original receipt run/head binding",W.includes('report["github"]["GITHUB_SHA"] == spec["head"]')&&W.includes('report["target_order"] == spec["targets"]'));
  add("fixed ZIP identity",W.includes('len(data) == spec["artifact_bytes"]')&&W.includes('hashlib.sha256(data).hexdigest() == spec["artifact_sha256"]'));
  add("archive regular path guard",W.includes('"ZIP_PATH"')&&W.includes('"ZIP_REGULAR_UNIQUE"')&&W.includes('"ZIP_MEMBER_SIZE"'));
  add("archive safe create and limits",W.includes('len(z.infolist()) <= 256')&&W.includes('total + item.file_size <= MAX')&&W.includes('with target.open("xb")'));
  add("worker memory/cpu/file bounds",W.includes('resource.RLIMIT_AS, (1024**3, 1024**3)')&&W.includes('resource.RLIMIT_CPU, (120, 120)')&&W.includes('resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2)'));
  add("GET-only fixed API",W.includes('path.startswith("/") and "?" not in path and ".." not in path')&&!/method\s*=\s*["'](POST|PUT|PATCH|DELETE)/.test(W));
  add("signed redirect no bearer forwarding",W.includes('urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA240"})'));
  add("HTTP errors print bounded metadata",W.includes('safe["rate_limit_remaining"]')&&W.includes('safe["rate_limit_reset"]')&&!W.includes('str(error)')&&!W.includes('print(location'));
  add("read-only workflow permissions",Y.includes("permissions:\n  contents: read\n  actions: read")&&!Y.includes("contents: write"));
  add("5/4minute unchanged workflow bounds",Y.includes("timeout-minutes: 5")&&Y.includes("timeout-minutes: 4"));
  add("sole DATA240 activation workflow",Y.includes("scope: [\"240\"]")&&Y.includes("research/checkpoints/existing-artifact-data240/ACTIVATION.json"));
  add("fresh current DATA peer alias",Y.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",100000)')&&Y.includes('activation["current_data_review_pin"]'));
  add("fresh current workflow digest",Y.includes('hashlib.sha256(workflow).hexdigest()==activation["approved_workflow_sha256"]'));
  add("disabled current template",T.enabled===false&&T.status==="DISABLED_PENDING_GENUINE_DATA_REVIEW_CURRENT_CLAIM_AND_DEDUP");
  for(const k of ["activation_id","approved_preparation_commit","current_data_review_pin","task","approved_task_id","deduplication","current_root_ledger_observation"])add("fresh null "+k,Object.prototype.hasOwnProperty.call(T,k)&&T[k]===null);
  add("actor797 exact",eq(T.required_actual_actor,{owner:"bowen",agentNumber:797})&&W.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"'));
  add("nonempty exact task, fence and expiry",W.includes('"NONEMPTY_CURRENT_DATA_TASK_ID"')&&W.includes('type(task["fence"]) is int')&&W.includes('task["taskId"] == ACTIVATION["approved_task_id"]')&&W.includes('time.time() * 1000 < task["expiresAt"]'));
  add("zero native provider Git template",T.native_runs===0&&T.provider_runs===0&&T.git_writes===0);
  add("scope-bound collector exact one guard",F["reference/ORIGINAL_COLLECT_CURRENT_DATA.js"].split(descriptor.collector_guard_extension.before).length===2&&F["COLLECT_DATA240.js"]===F["reference/ORIGINAL_COLLECT_CURRENT_DATA.js"].replace(descriptor.collector_guard_extension.before,descriptor.collector_guard_extension.after));
  add("scope-bound collector full inverse",F["COLLECT_DATA240.js"].split(descriptor.collector_guard_extension.after).length===2&&F["COLLECT_DATA240.js"].replace(descriptor.collector_guard_extension.after,descriptor.collector_guard_extension.before)===F["reference/ORIGINAL_COLLECT_CURRENT_DATA.js"]);
  add("collector original/current pins",eq(pin(F["COLLECT_DATA240.js"]),descriptor.collector_guard_extension.current)&&eq(pin(F["reference/ORIGINAL_COLLECT_CURRENT_DATA.js"]),descriptor.collector_guard_extension.original));
  add("collector strict V1 decoder retained",F["COLLECT_DATA240.js"].includes('root797_public_transport_decoder_stack_safe_code')&&F["COLLECT_DATA240.js"].includes('root199_lossless_json_code')&&F["COLLECT_DATA240.js"].includes('root797_intake_original_failed_native_code'));
  add("collector all markers required",F["COLLECT_DATA240.js"].includes('["BOUND","EXTRA","DONE"].some(k=>markers[k]?.scope!==scope)'));
  add("collector raw receipt preserved",F["COLLECT_DATA240.js"].includes('store("root"+scope+"_original_failed_receipt_raw",receipt.body)'));
  const hist=JSON.parse(F["history/INITIAL_TEMPLATE_CORRECTION.json"]);
  add("initial template observation preserved",hist.observed_failure==="fresh authority current_root_ledger_observation"&&hist.initial_field_present===false);
  add("initial template preimage exact",eq(pin(hist.initial_template),hist.initial_template_pin));
  const histT=JSON.parse(hist.initial_template);histT.current_root_ledger_observation=null;
  add("sole initial metadata fix exact",JSON.stringify(histT,null,2)+"\n"===F["ACTIVATION.TEMPLATE.json"]&&hist.worker_unchanged===true&&hist.workflow_unchanged===true);
  add("whole native cost remains unknown",descriptor.whole_original_cost_seconds===null&&A.whole_original_seconds===null&&S.whole_original_seconds===null&&O.whole_original_wrapper_seconds===null);
  add("leaf explicitly included not separately charged",descriptor.leaf_seconds_included_not_added==="600.028005673"&&A.leaf_seconds_not_added==="600.028005673"&&O.charge_applied===false);
  add("historical exact total unknown retained",descriptor.exact_cumulative_seconds===null&&descriptor.old70705_remainder==="UNQUANTIFIED"&&A.old70705==="INTERRUPTED_UNKNOWN");
  add("frozen observed lower is not operative",descriptor.observed_known_lower_bound_seconds==="9283.3400210959926"&&descriptor.operative_ledger===null);
  add("current review and native authority pending",descriptor.current_genuine_peer===null&&descriptor.current_activation===null&&descriptor.current_task===null);
  return {schema:"p196-data240-independent-current-comparisons-v1",reviewer:"/root/audit_existing",author:"/root",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,execution:{exporter:0,helper:0,native:0,provider:0,artifact_API:0,old_suites:0,author_suite:0,ref_mutation:0}};
};
