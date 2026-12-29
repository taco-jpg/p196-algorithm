function verifyFixedDataAdapter(files, transport, baseline, expected, H) {
  const checks=[];
  const check=(id,pass,details)=>checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(raw,p)=>{const h=H.fingerprint(raw);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob_sha1===(p.git_blob_sha1||p.blob);};
  const desc=JSON.parse(transport.descriptor),rb=JSON.parse(transport.readback),index=JSON.parse(transport.index),carrier=JSON.parse(transport.carrier);
  const scope=desc.scope,worker=files["DATA_EXPORTER.py"],workflow=files["WORKFLOW.yml.txt"];
  const delta=JSON.parse(files["EXACT_DATA_DELTA.json"]),template=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
  const bound=JSON.parse(files["SCOPE_BINDINGS.json"]),custody=JSON.parse(files["BASELINE_AND_INPUT_CUSTODY.json"]);
  const fixed=JSON.parse(files["FIXED_ORIGINAL_ARTIFACTS.json"]);
  const specs=JSON.parse(worker.slice(worker.indexOf("SPECS = ")+8,worker.indexOf("\nHELPER_SHA256 = ")));
  const spec=specs[scope],log=spec.extra_public_log;
  check("descriptor-complete-identity",H.fingerprint(transport.descriptor).git_blob_sha1===expected.descriptor);
  check("carrier-complete-identity",pin(transport.carrier,desc.complete_carrier)&&H.fingerprint(transport.carrier).git_blob_sha1===expected.carrier);
  check("index-complete-identity",pin(transport.index,desc.complete_index));
  check("readback-complete-identity",pin(transport.readback,desc.whole_readback));
  check("exact-carrier-text-map",eq(carrier.files,files));
  check("whole-member-count",Object.keys(files).length===expected.member_count&&desc.member_count===expected.member_count&&rb.member_count===expected.member_count&&index.member_count===expected.member_count);
  check("no-duplicate-readback-paths",new Set(rb.bindings.map(x=>x.path)).size===expected.member_count);
  check("no-duplicate-index-paths",new Set(index.members.map(x=>x.path)).size===expected.member_count);
  for(const [path,raw] of Object.entries(files)){
    const row=rb.bindings.find(x=>x.path===path),ir=index.members.find(x=>x.path===path);
    check("whole-member:"+path,typeof raw==="string"&&!!row&&pin(raw,row)&&row.whole_exact===true);
    check("member-index-join:"+path,!!ir&&pin(raw,ir));
  }
  const current={"worker":"DATA_EXPORTER.py","workflow":"WORKFLOW.yml.txt","template":"ACTIVATION.TEMPLATE.json","helper":"PUBLIC_EVIDENCE_EXPORT.py","main":"AUTHOR_PREPARATION_REPORT.json","exact_delta":"EXACT_DATA_DELTA.json"};
  for(const [key,path] of Object.entries(current))check("descriptor-current-pin:"+key,pin(files[path],desc[key]));
  for(const r of index.direct_current_blobs)check("direct-current-blob:"+r.path,pin(files[r.path],r));
  const historicPairs=[
    ["reference/DATA236_EXPORTER.py",baseline.worker,"6a86b07f7b421d09fd609eab888068f5e36ba60e"],
    ["reference/DATA236_WORKFLOW.yml.txt",baseline.workflow,"5476ed8b6509b3dc3019780149ee25b29ca65e4e"],
    ["PUBLIC_EVIDENCE_EXPORT.py",baseline.helper,"fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"],
    ["reference/DATA236_GENUINE_CURRENT_REVIEW.json",baseline.peer,"29299f76bb655271e4674a22368326079ec34b82"]
  ];
  for(const [path,raw,sha] of historicPairs)check("independent-whole-baseline:"+path,files[path]===raw&&H.fingerprint(raw).git_blob_sha1===sha);
  const rootPeer=JSON.parse(baseline.peer);
  check("prior-genuine-root-authority",rootPeer.comparisons===74&&rootPeer.failed===0&&rootPeer.assessments.length===14);
  check("current-author-independent",desc.author==="/root/uniform_gluing");
  check("exact-worker-group-count",delta.worker.groups.length===expected.worker_groups);
  check("exact-workflow-group-count",delta.workflow.groups.length===4);
  for(const [kind,oldRaw,newRaw] of [["worker",baseline.worker,worker],["workflow",baseline.workflow,workflow]]){
    const part=delta[kind];
    check(kind+"-whole-before-pin",pin(oldRaw,part.before));
    check(kind+"-whole-after-pin",pin(newRaw,part.after));
    let forward=oldRaw;
    for(const g of part.groups){
      const count=forward.split(g.before).length-1;
      check(kind+"-forward-count:"+g.id,count===g.occurrences&&g.before.length>0);
      forward=forward.split(g.before).join(g.after);
    }
    check(kind+"-whole-forward",forward===newRaw);
    let inverse=newRaw;
    for(const g of [...part.groups].reverse()){
      const count=inverse.split(g.after).length-1;
      check(kind+"-inverse-count:"+g.id,count===g.occurrences&&g.after.length>0);
      inverse=inverse.split(g.after).join(g.before);
    }
    check(kind+"-whole-inverse",inverse===oldRaw);
  }
  check("worker-only-authorized-spans",eq(delta.worker.groups.map(x=>x.id),[
    "fixed_original_artifact_and_exact_rendered_hook","module_description","data_scope_protocol_tags","one_fixed_activation_scope","isolated_data_output_path",
    ...(scope==="238"?["actual_failed_compile_returncode"]:[]),"actual_raw_log_and_rendered_hook_boundary"]));
  const oldTemplateRaw=files["reference/DATA236_ACTIVATION.TEMPLATE.json"],oldTemplate=JSON.parse(oldTemplateRaw);
  check("template-original-raw-pin",pin(oldTemplateRaw,delta.template.before));
  check("template-current-raw-pin",pin(files["ACTIVATION.TEMPLATE.json"],delta.template.after));
  check("template-five-authorized-fields",eq(delta.template.operations.map(x=>x.key),["schema","scopes","approved_controller_sha256","approved_workflow_sha256","exact_original_specs"]));
  const changed=JSON.parse(oldTemplateRaw);
  for(const op of delta.template.operations){
    check("template-before:"+op.key,eq(changed[op.key],op.before));
    changed[op.key]=op.after;
  }
  check("template-whole-forward",JSON.stringify(changed,null,2)+"\n"===files["ACTIVATION.TEMPLATE.json"]);
  for(const op of [...delta.template.operations].reverse()){
    check("template-after:"+op.key,eq(changed[op.key],op.after));
    changed[op.key]=op.before;
  }
  check("template-whole-inverse",JSON.stringify(changed,null,2)+"\n"===oldTemplateRaw);
  check("one-fixed-scope",eq(Object.keys(specs),[scope])&&eq(template.scopes,[scope])&&eq(Object.keys(fixed),[scope]));
  check("specs-complete-metadata-join",eq(specs,fixed)&&eq(specs,template.exact_original_specs));
  for(const k of ["run_id","job_id","head","artifact_id","artifact_bytes","artifact_sha256"]){
    check("fixed-original-tuple:"+k,spec[k]===expected[k]&&bound[k]===expected[k]);
  }
  check("descriptor-original-run-head",desc.original_run===expected.run_id&&desc.original_job===expected.job_id&&desc.original_head===expected.head);
  check("descriptor-original-artifact",desc.original_artifact.id===expected.artifact_id&&desc.original_artifact.bytes===expected.artifact_bytes&&desc.original_artifact.sha256===expected.artifact_sha256);
  check("failed-conclusion-single-target",spec.conclusion==="failure"&&eq(spec.targets,[expected.module])&&bound.module===expected.module);
  check("exact-full-raw-log-count",log.expected_bytes===expected.raw_bytes&&bound.log_bytes===expected.raw_bytes&&desc.complete_raw_log_bytes===expected.raw_bytes);
  check("exact-log-member-path",log.path==="logs/01_"+expected.module+"_compile.log");
  check("exact-source-log-read-count",log.source_log_bytes_read===expected.read_bytes);
  check("exact-rendered-char-count",log.rendered_prefix_characters===expected.characters&&Array.from(log.known_rendered_hook_prefix).length===expected.characters);
  check("exact-rendered-UTF8-count",H.fingerprint(log.known_rendered_hook_prefix).bytes===expected.rendered_utf8_bytes&&desc.rendered_hook_utf8_bytes===expected.rendered_utf8_bytes);
  const nativeRunner=files["reference/ORIGINAL_NATIVE_RUNNER.py.txt"],nativeWorkflow=files["reference/ORIGINAL_NATIVE_WORKFLOW.yml.txt"],nativeActivation=JSON.parse(files["reference/ORIGINAL_NATIVE_ACTIVATION.json"]);
  check("original-native-runner-whole",pin(nativeRunner,bound.runner_pin)&&spec.runner_sha256===H.fingerprint(nativeRunner).sha256);
  check("original-native-workflow-whole",pin(nativeWorkflow,bound.native_workflow_pin));
  check("original-native-activation-whole",pin(files["reference/ORIGINAL_NATIVE_ACTIVATION.json"],custody.current_native.activation));
  check("original-native-activation-engine-join",nativeActivation.approved_runner_sha256===spec.runner_sha256&&nativeActivation.approved_workflow_sha256===H.fingerprint(nativeWorkflow).sha256);
  check("original-native-activation-target-join",eq(nativeActivation.target_order,[expected.module]));
  check("original-native-workflow-path",spec.workflow_path===bound.workflow_path&&nativeWorkflow.includes(spec.workflow_path));
  const nativeTargetLine=nativeRunner.split("\n").find(x=>x.startsWith("TARGETS = "));
  check("authenticated-native-target-literal",!!nativeTargetLine&&eq(JSON.parse(nativeTargetLine.slice(10)).map(x=>x.module),spec.targets));
  const hookFunction=files["reference/ORIGINAL_NATIVE_FAILURE_HOOK_FUNCTION.py.txt"];
  check("original-native-hook-whole-retained",nativeRunner.includes(hookFunction));
  const sanitizer=raw=>raw.slice(raw.indexOf("safe_lines = []"),raw.indexOf('safe_text = "\\n".join(safe_lines)')+'safe_text = "\\n".join(safe_lines)'.length).split("\n").map(x=>x.trim()).join("\n");
  check("exact-native-renderer-sanitizer",sanitizer(worker)===sanitizer(hookFunction)&&sanitizer(worker).includes("REDACTED_SENSITIVE_LINE"));
  check("exact-native-decode-rule",worker.includes('].decode("utf-8", errors="replace")')&&hookFunction.includes('raw.decode("utf-8", errors="replace")'));
  if(expected.hook){
    const raw=files["failure/ACTUAL_RENDERED_FAILURE_HOOK.json"],hook=JSON.parse(raw);
    check("original-rendered-hook-whole",H.fingerprint(raw).git_blob_sha1===expected.hook&&pin(raw,bound.hook_pin));
    check("actual-hook-prefix-byte-text",hook.log_excerpt===log.known_rendered_hook_prefix);
    check("actual-hook-raw-read-total",hook.source_log_bytes_read===expected.read_bytes&&hook.source_log_bytes_total===expected.raw_bytes);
    check("actual-hook-return-label",hook.returncode===expected.returncode&&hook.label==="01_"+expected.module+"_compile"&&hook.status==="FAILED_ACTUAL_STAGE");
    check("actual-hook-truncation-qualified",hook.excerpt_truncated===true&&expected.raw_bytes>expected.read_bytes&&expected.rendered_utf8_bytes!==expected.raw_bytes);
    check("actual-hook-leaf-only",hook.charge_scope==="closed_leaf_stage"&&hook.stage_elapsed_seconds===expected.leaf_seconds);
    check("worker-truncated-boundary",worker.includes('row["source_log_bytes_read"] == 16 * 1024')&&worker.includes('row["rendered_prefix_characters"] == '+expected.characters)&&worker.includes('row["expected_bytes"] > row["source_log_bytes_read"]'));
  }else{
    check("no-fabricated-original-hook",!("failure/ACTUAL_RENDERED_FAILURE_HOOK.json" in files)&&bound.hook_pin===null&&desc.rendered_hook_original===null);
    check("actual-empty-boundary",worker.includes('row["expected_bytes"] == 0 and extra == b""')&&worker.includes('"ACTUAL_EMPTY_LOG_BOUNDARY"')&&log.known_rendered_hook_prefix==="");
  }
  check("worker-exact-failed-returncode",worker.includes('matching[0]["returncode"] == '+expected.returncode+', "ORIGINAL_FAILED_LOG_STAGE")')&&bound.returncode===expected.returncode);
  check("raw-log-digest-joins-original-receipt",worker.includes('identity[key] == matching[0]["log"][key]')&&worker.includes('for key in ("bytes", "sha256")')&&worker.includes('identity["bytes"] == row["expected_bytes"]'));
  check("full-raw-log-export-not-excerpt",worker.includes('"base64": base64.b64encode(extra).decode("ascii")')&&worker.includes('extra = members[row["path"]]'));
  check("receipt-raw-preservation",worker.includes('original = members["LEAN_VERIFICATION.json"]')&&worker.includes('report = json.loads(original)')&&worker.includes('"original_receipt": digest(original)')&&!worker.includes('json.dumps(report'));
  check("strict-helper-byteexact",files["PUBLIC_EVIDENCE_EXPORT.py"]===baseline.helper&&worker.includes('HELPER_SHA256 = "'+H.fingerprint(baseline.helper).sha256+'"'));
  check("fixed-failed-zero-components",worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []')&&worker.includes('report["canonical_pool_admission"] is False'));
  check("fresh-disabled-authority",template.enabled===false&&template.activation_id===null&&template.task===null&&template.approved_task_id===null&&template.current_data_review_pin===null&&template.approved_preparation_commit===null&&template.deduplication===null);
  check("zero-authorized-native-provider-git",template.native_runs===0&&template.provider_runs===0&&template.git_writes===0);
  check("fresh-exact-owner",eq(template.required_actual_actor,{owner:"bowen",agentNumber:797})&&worker.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"'));
  check("runtime-exact-task-lease-fence",worker.includes('task["taskId"] == ACTIVATION["approved_task_id"]')&&worker.includes('type(task["fence"]) is int and task["fence"] >= 1')&&worker.includes('time.time() * 1000 < task["expiresAt"]'));
  check("workflow-current-review-pin",workflow.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",100000)')&&workflow.includes('==activation["current_data_review_pin"]'));
  check("workflow-hash-pins",template.approved_controller_sha256===H.fingerprint(worker).sha256&&template.approved_workflow_sha256===H.fingerprint(workflow).sha256&&template.approved_helper_sha256===H.fingerprint(baseline.helper).sha256);
  check("isolated-current-path",workflow.includes("P196_PACKET: "+desc.proposed_root)&&workflow.includes('fetch("'+desc.proposed_workflow+'"')&&worker.includes('("p196-data'+bound.suffix+'-" + SCOPE)'));
  check("readonly-workflow-permissions",workflow.includes("  contents: read\n  actions: read\n")&&!workflow.includes(": write")&&workflow.includes("cancel-in-progress: false"));
  check("no-native-call-added",!/\b(?:subprocess|Popen|execv|system)\b/.test(worker)&&worker.includes('exec(compile(HELPER_SOURCE')&&!worker.includes('compile(native_source'));
  check("original-run-artifact-fixed-gates",worker.includes('run["status"] == "completed"')&&worker.includes('metadata["workflow_run"]["id"] == spec["run_id"]')&&worker.includes('metadata["digest"] == "sha256:" + spec["artifact_sha256"]'));
  check("authorization-not-forwarded",worker.includes('AUTH = urllib.request.build_opener(NoRedirect())')&&worker.includes('redirected = urllib.request.Request(location, headers={"User-Agent":'));
  check("unchanged-data-resource-gates",worker.includes('resource.RLIMIT_AS, (1024**3, 1024**3)')&&worker.includes('resource.RLIMIT_CPU, (120, 120)')&&worker.includes('resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2)')&&workflow.includes("timeout-minutes: 5")&&workflow.includes("timeout-minutes: 4"));
  check("full-archive-and-member-bounds",worker.includes('"ORIGINAL_ZIP_IDENTITY"')&&worker.includes('len(z.infolist()) <= 256')&&worker.includes('total + item.file_size <= MAX')&&worker.includes('"ZIP_REGULAR_UNIQUE"'));
  check("safe-rate-limit-failure-no-retry",worker.includes('safe["rate_limit_remaining"] = error.headers.get("X-RateLimit-Remaining")')&&worker.includes('raise SystemExit(1)')&&!worker.includes('sleep('));
  const accounting=JSON.parse(files["ACCOUNTING_BOUNDARY.json"]),obs=JSON.parse(files["ACTUAL_FAILURE_OBSERVATION.json"]);
  check("actual-whole-cost-still-unresolved",accounting.whole_original_native_cost_seconds===null&&desc.whole_current_native_charge===null&&obs.whole_original_native_cost_seconds===null);
  check("leaf-never-added-as-whole",accounting.leaf_seconds_included_not_added===expected.leaf_seconds&&desc.original_leaf_seconds_not_added===expected.leaf_seconds);
  check("exact-total-null-unknown-retained",accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN"&&accounting.unknown_remainder==="UNQUANTIFIED");
  check("fresh-ledger-and-transport-unset",accounting.current_operative_ledger===null&&accounting.data_transport_seconds===null&&desc.authority.ledger===null);
  check("no-current-native-receipt-invented",desc.raw_current_receipt===null&&desc.raw_current_log===null&&obs.original_receipt===null&&obs.full_original_raw_log===null);
  const bd=JSON.parse(files["reference/DATA236_ACTUAL_BOUND_AND_DONE.json"]),intake=JSON.parse(files["reference/DATA236_ACTUAL_ROOT_INTAKE.json"]);
  check("actual-baseline-success-joined",bd.BOUND.scope==="236"&&bd.DONE.scope==="236"&&bd.DONE.component_admission===false&&intake.data_recovery.run===52570983906&&intake.data_recovery.head==="39283f591f32acaf7da9aebf9c9d0554e05ab0c5");
  check("actual-baseline-receipt-pin-retained",eq(bd.BOUND.original_receipt,intake.complete_original_receipt));
  check("actual-baseline-zero-native",bd.DONE.native_calls===0&&bd.DONE.provider_calls===0&&bd.DONE.git_writes===0);
  for(const [path,p] of Object.entries(custody.raw_member_bindings))check("custody-raw-input:"+path,pin(files[path],p));
  return {schema:"p196-cap-current-fixed-DATA-independent-checks-v1",scope,comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,execution:{native:0,provider:0,worker:0,helper:0,artifact_api:0,environment_probe:0,ref_mutation:0,author_checker:0,prior_suites:0},raw_native_receipt_reparsed:false};
}
return verifyFixedDataAdapter;