function checkData242(ctx,H) {
 const rows=[],add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),samePin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 function apply(text,ops,reverse=false){
  for(const op of reverse?[...ops].reverse():ops){
   const before=reverse?op.after:op.before,after=reverse?op.before:op.after;
   if(text.split(before).length-1!==op.occurrences)throw Error("Exact substitution count "+op.label);
   text=text.split(before).join(after);
  }return text;
 }
 function literal(text){
  const start=text.indexOf("SPECS = ")+8,end=text.indexOf("\nHELPER_SHA256 =",start),s=text.slice(start,end);
  let out="",i=0,quoted=false,escape=false;
  while(i<s.length){const c=s[i];if(quoted){out+=c;i++;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}
   if(c==='"'){quoted=true;out+=c;i++;continue;}
   const m=/^(True|False|None)\b/.exec(s.slice(i));if(m){out+=({True:"true",False:"false",None:"null"})[m[0]];i+=m[0].length;}else{out+=c;i++;}
  }if(quoted)throw Error("Unterminated literal string");return JSON.parse(out);
 }
 add("whole exporter forward7",apply(ctx.oldWorker,ctx.delta.exporter.operations)===ctx.worker);
 add("whole exporter inverse7",apply(ctx.worker,ctx.delta.exporter.operations,true)===ctx.oldWorker);
 add("whole workflow forward4",apply(ctx.oldWorkflow,ctx.delta.workflow.operations)===ctx.workflow);
 add("whole workflow inverse4",apply(ctx.workflow,ctx.delta.workflow.operations,true)===ctx.oldWorkflow);
 const forward=JSON.parse(ctx.oldTemplate),back=JSON.parse(ctx.template);
 for(const o of ctx.delta.template.operations)forward[o.path.slice(1)]=o.after;
 for(const o of [...ctx.delta.template.operations].reverse())back[o.path.slice(1)]=o.before;
 add("whole template forward5",JSON.stringify(forward,null,2)+"\n"===ctx.template);
 add("whole template inverse5",JSON.stringify(back,null,2)+"\n"===ctx.oldTemplate);
 add("only7/4/5 exact groups",eq(ctx.delta.groups,{exporter:7,workflow:4,template:5}));
 add("helper exact unchanged fbce1bbf",samePin(H.fingerprint(ctx.helper),ctx.helperPin)&&ctx.helperPin.git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"&&ctx.delta.helper.changes===0);
 const specs=literal(ctx.worker),tpl=JSON.parse(ctx.template),p=specs["242"];
 add("single Python data literal exactly242",eq(specs,ctx.specs)&&eq(Object.keys(specs),["242"]));
 add("fixed original run/job/head",p.run_id===52635306326&&p.job_id===162883485765&&p.head==="a3f8f5f48b821b93f422e0b7fb6698e18e2248e7");
 add("fixed original archive identity",p.artifact_id===18191919254&&p.artifact_bytes===1510639&&p.artifact_sha256==="a0e6c87237ef2ae7cd2c5efda0bf3d5404194167827b45cb39b812251bcd8b15");
 add("fixed native original workflow path",p.workflow_path===".github/workflows/p196-four-lower-finite-exit-core.yml");
 add("exact original runner and workflow pins",p.runner_sha256===H.fingerprint(ctx.nativeWorker).sha256&&p.native_workflow_sha256===H.fingerprint(ctx.nativeWorkflow).sha256);
 add("one failed native target and no diagnostic branch request",eq(p.targets,["OneEightLow111FourLowerFiniteExit"])&&p.conclusion==="failure"&&p.diagnostic_only===false&&!Object.hasOwn(p,"extra_diagnostic"));
 const q=p.extra_public_log,l=ctx.leaf;
 add("fixed full raw compiler-log path and role",q.path==="logs/01_OneEightLow111FourLowerFiniteExit_compile.log"&&q.expected_kind==="compile"&&q.expected_returncode===1);
 add("2386 original raw bytes required",q.expected_bytes===2386&&q.source_log_bytes_read===2386&&l.source_log_bytes_read===2386&&l.source_log_bytes_total===2386&&l.excerpt_truncated===false);
 add("2385 rendered bytes kept distinct",H.fingerprint(q.known_rendered_hook_prefix).bytes===2385&&q.known_rendered_hook_prefix===l.log_excerpt);
 add("2361 rendered Unicode characters",q.rendered_prefix_characters===2361&&[...q.known_rendered_hook_prefix].length===2361);
 add("whole original raw log digest unknown rather than synthesized",ctx.scope.observed_hook.raw_log_binding===null&&ctx.scope.observed_hook.newline_reconstruction===false);
 add("leaf25.850446370 included and whole wrapper unknown",ctx.scope.failure.leaf_elapsed_seconds==="25.850446370"&&ctx.scope.failure.whole_wrapper_seconds===null&&ctx.scope.failure.leaf_is_included_not_added===true);
 add("current template strictly disabled",tpl.enabled===false&&tpl.status==="DISABLED_PENDING_GENUINE_DATA_REVIEW_CURRENT_CLAIM_AND_DEDUP");
 for(const key of ["activation_id","approved_preparation_commit","current_data_review_pin","task","approved_task_id","deduplication","current_root_ledger_observation"])add("fresh template "+key+" remains null",tpl[key]===null);
 add("sole242 template exact specs",eq(tpl.scopes,["242"])&&eq(tpl.exact_original_specs,specs));
 add("current template source/helper/workflow hashes",tpl.approved_controller_sha256===H.fingerprint(ctx.worker).sha256&&tpl.approved_helper_sha256===H.fingerprint(ctx.helper).sha256&&tpl.approved_workflow_sha256===H.fingerprint(ctx.workflow).sha256);
 add("zero native/provider/git writes in template",tpl.native_runs===0&&tpl.provider_runs===0&&tpl.git_writes===0);
 add("exact current task remains Root-only data",ctx.scope.root_authority.assigned_task==="p196-root797-original-native242-complete-artifact-data01"&&ctx.scope.root_authority.task_record===null&&ctx.scope.root_authority.activation===null);
 add("workflow sole push path and matrix scope",ctx.workflow.includes("research/checkpoints/existing-artifact-data242/ACTIVATION.json")&&ctx.workflow.includes('scope: ["242"]')&&!/237t1|240diag1/.test(ctx.workflow));
 add("read-only workflow permissions",ctx.workflow.includes("  contents: read\n  actions: read"));
 add("four-minute step/five-minute job unchanged",ctx.workflow.includes("timeout-minutes: 5")&&ctx.workflow.includes("timeout-minutes: 4"));
 add("workflow pins current exporter twice",ctx.workflow.split(H.fingerprint(ctx.worker).sha256).length-1===2);
 add("workflow exact helper pin twice",ctx.workflow.split(H.fingerprint(ctx.helper).sha256).length-1===2);
 add("current peer alias and byte/SHA guard",ctx.workflow.includes('packet+"/CURRENT_DATA_REVIEW.json"')&&ctx.workflow.includes('activation["current_data_review_pin"]'));
 add("current scope activation and unchanged797 claim guard",ctx.worker.includes('"ROOT_APPROVED_EXISTING_ARTIFACT_DATA242"')&&ctx.worker.includes('ACTIVATION["scopes"] == ["242"]')&&ctx.worker.includes('task["agentNumber"] == 797')&&ctx.worker.includes('time.time() * 1000 < task["expiresAt"]'));
 add("nonempty exact task identity checks retained",ctx.worker.includes('"NONEMPTY_CURRENT_DATA_TASK_ID"')&&ctx.worker.includes('task["taskId"] == ACTIVATION["approved_task_id"]'));
 add("fixed original run/job/archive gates retained",["ORIGINAL_RUN_BINDING","ORIGINAL_JOB_BINDING","ORIGINAL_ARTIFACT_BINDING","ORIGINAL_ZIP_IDENTITY"].every(x=>ctx.worker.includes('"'+x+'"')));
 add("bounded safe ZIP gates retained",["ZIP_MEMBER_LIMIT","ZIP_PATH","ZIP_DIRECTORY","ZIP_REGULAR_UNIQUE","ZIP_RAW_LIMIT","ZIP_MEMBER_SIZE"].every(x=>ctx.worker.includes('"'+x+'"')));
 add("32MiB archive/256member bounds unchanged",ctx.worker.includes("MAX = 32 * 1024 * 1024")&&ctx.worker.includes("len(z.infolist()) <= 256"));
 add("1GiB/120CPU and DATA180second bounds retained",ctx.worker.includes("(1024**3, 1024**3)")&&ctx.worker.includes("(120, 120)")&&ctx.worker.includes("time.monotonic() - START < 180"));
 add("receipt and no accepted component gates retained",ctx.worker.includes('"ORIGINAL_RECEIPT_BINDING"')&&ctx.worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'));
 add("original native runner/workflow authenticated before literal parsing",ctx.worker.indexOf('"ORIGINAL_NATIVE_WORKFLOW_BINDING"')<ctx.worker.indexOf("tree = ast.parse")&&ctx.worker.includes('"ORIGINAL_RUNNER_BINDING"'));
 add("only authenticated TARGETS data literal evaluated",ctx.worker.includes("targets = ast.literal_eval(nodes[0])")&&ctx.worker.includes('"SINGLE_TARGET_LITERAL"')&&ctx.worker.includes('"ORIGINAL_TARGETS"'));
 add("provider export excluded",ctx.worker.includes('not (set(spec["targets"]) & set(provider_modules))')&&ctx.worker.includes('"NO_PROVIDER_EXPORT"'));
 add("raw log bound to actual original receipt stage",["ORIGINAL_FAILED_LOG_STAGE","ORIGINAL_FAILED_LOG_IDENTITY","ACTUAL_COMPLETE_FAILED_LOG_BOUNDARY"].every(x=>ctx.worker.includes('"'+x+'"')));
 add("original splitlines sanitized rendering compared exactly",ctx.worker.includes("for line in text.splitlines():")&&ctx.worker.includes('safe_text = "\\n".join(safe_lines)')&&ctx.worker.includes('"KNOWN_COMPLETE_RENDERED_FAILED_LOG"'));
 add("raw compiler bytes transported directly as base64",ctx.worker.includes('"base64": base64.b64encode(extra).decode("ascii")'));
 add("all DATA output labels current",["BOUND","EXTRA","DONE","FAILED"].every(x=>ctx.worker.includes('"P196_DATA242_'+x+' "'))&&!ctx.worker.includes("P196_DATA237T1240DIAG1"));
 add("safe errors omit exception messages",ctx.worker.includes('"error_type": type(error).__name__')&&!ctx.worker.includes("str(error)"));
 add("signed redirect request has no Authorization header",ctx.worker.includes('redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA242"})'));
 add("actual baseline operative bytes equal reviewed originals",ctx.actualWorker===ctx.oldWorker&&ctx.actualWorkflow===ctx.oldWorkflow);
 const a=ctx.actualActivation;
 add("actual baseline reviewed pins and enabled pair",a.enabled===true&&eq(a.scopes,["237t1","240diag1"])&&a.approved_controller_sha256===H.fingerprint(ctx.oldWorker).sha256&&a.approved_workflow_sha256===H.fingerprint(ctx.oldWorkflow).sha256);
 add("actual baseline genuine peer bound",eq(a.current_data_review_pin,[H.fingerprint(ctx.peerText).bytes,H.fingerprint(ctx.peerText).sha256])&&ctx.peer.approved_current.worker.git_blob_sha1===H.fingerprint(ctx.oldWorker).git_blob_sha1&&ctx.peer.current_evidence.comparisons===261);
 add("collector contract requires complete V1 and raw EXTRA",ctx.scope.intake_contract.complete_successful_v1_receipt_stream_required===true&&ctx.scope.intake_contract.done_alone_is_not_success===true&&ctx.scope.intake_contract.extra_records.length===1&&ctx.scope.intake_contract.extra_records[0].bytes===2386);
 add("whole raw integer receipt and separate DATA accounting required",ctx.scope.intake_contract.original_receipt_raw_integer_literal_text_required===true&&ctx.scope.intake_contract.original_whole_native_charge_required===true&&ctx.scope.intake_contract.data_elapsed_charges_separate===true);
 return {schema:"p196-data242-current-author-comparisons-v1",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,author_only:true,old261_suite_runs:0,worker_execution:0,helper_execution:0,artifact_download:0,native:0,providers:0,ref_mutations:0};
}