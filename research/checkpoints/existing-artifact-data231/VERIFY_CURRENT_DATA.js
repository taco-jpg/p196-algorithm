function checkData231Current(B,X,specs,templateOperations,H) {
  const rows=[], ck=(id,p)=>rows.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function transform(body,ops,reverse,label) {
    for(const [i,o] of (reverse?[...ops].reverse():ops).entries()){
      const from=reverse?o.after:o.before,to=reverse?o.before:o.after;
      ck(label+"_unique_"+i,body.split(from).length-1===o.count);
      body=body.split(from).join(to);
    }
    return body;
  }
  ck("whole_exporter_forward",transform(B["DATA_EXPORTER.py"],X.worker_operations,false,"worker_forward")===X.source);
  ck("whole_exporter_inverse",transform(X.source,X.worker_operations,true,"worker_inverse")===B["DATA_EXPORTER.py"]);
  ck("whole_workflow_forward",transform(B["WORKFLOW.yml.txt"],X.workflow_operations,false,"workflow_forward")===X.workflow);
  ck("whole_workflow_inverse",transform(X.workflow,X.workflow_operations,true,"workflow_inverse")===B["WORKFLOW.yml.txt"]);
  ck("narrow6_and4_groups",X.worker_operations.length===6&&X.workflow_operations.length===4);
  ck("helper_whole_exact",X.helper===B["PUBLIC_EVIDENCE_EXPORT.py"]&&H.fingerprint(X.helper).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa");
  const T=JSON.parse(X.template),oldT=JSON.parse(B["ACTIVATION.TEMPLATE.json"]);
  const f=JSON.parse(B["ACTIVATION.TEMPLATE.json"]),r=JSON.parse(X.template);
  for(const op of templateOperations){ck("template_preimage_"+op.key,eq(f[op.key],op.before)&&eq(r[op.key],op.after));f[op.key]=op.after;r[op.key]=op.before;}
  ck("template5_complete_forward",templateOperations.length===5&&eq(f,T));
  ck("template_complete_inverse",eq(r,oldT));
  ck("sole231_spec",Object.keys(specs).length===1&&Object.keys(specs)[0]==="231");
  const S=specs["231"];
  ck("original_run_exact",S.run_id===52538384018);
  ck("original_job_provenance_exact",S.job_id===162549473417);
  ck("original_head_exact",S.head==="4dc14ebd313e94c5a01eec0aac34a47b38b7ef69");
  ck("original_artifact_exact",S.artifact_id===18151598164&&S.artifact_bytes===1441427&&S.artifact_sha256==="0634bfecc18d74a64920d57c0ffb9f24d82dca9894fd3d21c3392bc982be0edf");
  ck("original_workflow_exact",S.workflow_path===".github/workflows/p196-small-four-finite-high-exit-core.yml");
  ck("original_native_runner_exact",S.runner_sha256==="4e747616e8bf05b0ca3d77c32789b5a644299563120543f74aff37d62c4b1c6c");
  ck("sole_original_target",eq(S.targets,["OneEightLow111SmallFourFiniteExit"])&&S.conclusion==="failure");
  ck("actual_empty_log_spec",S.extra_public_log.path==="logs/01_OneEightLow111SmallFourFiniteExit_compile.log"&&S.extra_public_log.expected_bytes===0&&S.extra_public_log.public_text_without_final_line_endings==="");
  ck("actual_rc_negative15",X.source.includes('matching[0]["returncode"] == -15, "ORIGINAL_FAILED_LOG_STAGE"')&&!X.source.includes('matching[0]["returncode"] == 1, "ORIGINAL_FAILED_LOG_STAGE"'));
  ck("read_actual_zip_log",X.source.includes('extra = members[row["path"]]'));
  ck("single_compile_stage_join",X.source.includes('require(len(matching) == 1 and matching[0]["kind"] == "compile"'));
  ck("actual_receipt_log_pin_join",X.source.includes('for key in ("bytes", "sha256")) and')&&X.source.includes('identity["bytes"] == row["expected_bytes"]'));
  ck("actual_bytes_are_encoded",X.source.includes('base64.b64encode(extra).decode("ascii")'));
  ck("no_log_bytes_synthesized",X.source.includes('extra.decode("utf-8").rstrip("\\r\\n")')&&!X.source.includes('extra = b""')&&!X.source.includes('extra = "\\n"'));
  ck("zero_admitted_components_retained",X.source.includes('require(report["accepted_modules"] == [] and report["component_verified_prefix"] == []'));
  ck("no_original_runner_execution",X.source.includes('targets = ast.literal_eval(nodes[0])')&&!X.source.includes('exec(native_source'));
  ck("fresh797_owner_guard_retained",X.source.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"'));
  ck("task_nonempty_fence_expiry_retained",X.source.includes('bool(task["taskId"].strip())')&&X.source.includes('task["fence"] >= 1')&&X.source.includes('time.time() * 1000 < task["expiresAt"]'));
  ck("new_active_scope_gate",X.source.includes('"ROOT_APPROVED_EXISTING_ARTIFACT_DATA231"')&&X.source.includes('ACTIVATION["scopes"] == ["231"]'));
  ck("fresh_disabled_template",T.enabled===false&&T.activation_id===null&&T.task===null&&T.approved_task_id===null&&T.approved_preparation_commit===null&&T.current_data_review_pin===null&&T.deduplication===null);
  ck("current_template_source_pin",T.approved_controller_sha256===H.fingerprint(X.source).sha256);
  ck("current_template_workflow_pin",T.approved_workflow_sha256===H.fingerprint(X.workflow).sha256);
  ck("current_template_helper_pin",T.approved_helper_sha256===H.fingerprint(X.helper).sha256);
  ck("current_template_spec_exact",eq(T.exact_original_specs,specs)&&eq(T.scopes,["231"]));
  ck("template_no_native_provider_git",T.native_runs===0&&T.provider_runs===0&&T.git_writes===0);
  ck("workflow_current_packet",X.workflow.includes("research/checkpoints/existing-artifact-data231/ACTIVATION.json")&&X.workflow.includes("P196_PACKET: research/checkpoints/existing-artifact-data231"));
  ck("workflow_current_scope",X.workflow.includes('scope: ["231"]'));
  ck("current_workflow_path_fetch",X.workflow.includes('fetch(".github/workflows/p196-existing-artifact-data231.yml",50000)'));
  ck("workflow_no_permission_widening",X.workflow.includes("permissions:\n  contents: read\n  actions: read\n"));
  ck("workflow_same5and4_bounds",X.workflow.includes("timeout-minutes: 5")&&X.workflow.includes("timeout-minutes: 4"));
  ck("source_same_resource_bounds",X.source.includes("resource.RLIMIT_AS, (1024**3, 1024**3)")&&X.source.includes("resource.RLIMIT_CPU, (120, 120)")&&X.source.includes("MAX = 32 * 1024 * 1024"));
  ck("no_old_scope_tags",!X.source.includes("DATA229")&&!X.source.includes("p196-data229-")&&!X.workflow.includes("data229"));
  ck("fixed_data_tags",["BOUND","EXTRA","DONE","FAILED"].every(x=>X.source.includes('"P196_DATA231_'+x+' "')));
  return {schema:"p196-data231-author-current-comparisons-v1",status:rows.every(x=>x.pass)?"PASS_DISABLED_CURRENT_AUTHOR_CHECKS":"FAILED",checks:rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),old105_106_20_suites_rerun:0,exporter_execution:0,helper_execution:0,artifact_download:0,native:0,provider:0,executor_probe:0,ref_mutation:0,raw_native_receipt_JS_parse:false};
}