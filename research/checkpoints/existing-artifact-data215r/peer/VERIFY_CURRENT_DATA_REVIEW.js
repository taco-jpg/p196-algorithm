function reviewFailed215DataCurrent(f,H){
 const checks=[],ok=(id,pass,evidence)=>checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const proposal=JSON.parse(f["ROOT_AUTHOR_DATA_PROPOSAL.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]);
 const fixed=JSON.parse(f["FIXED_ORIGINAL_ARTIFACTS.json"]),metadata=JSON.parse(f["history/ORIGINAL215_ARTIFACT_METADATA.json"]).artifacts;
 const oldReview=JSON.parse(f["reference/BASELINE_DATA212_REVIEW.json"]);
 const paths={helper:["reference/BASELINE_APPROVED_HELPER.py","PUBLIC_EVIDENCE_EXPORT.py"],exporter:["reference/BASELINE_DATA212_EXPORTER.py","DATA_EXPORTER.py"],workflow:["reference/BASELINE_DATA212_WORKFLOW.yml.txt","WORKFLOW.yml.txt"]};
 const identities=Object.fromEntries(Object.entries(f).map(([n,s])=>[n,H.fingerprint(s)]));
 for(const[k,[oldPath,newPath]]of Object.entries(paths)){
  const before=f[oldPath],after=f[newPath],d=proposal.current_changes[k];
  for(const field of ["bytes","sha256","git_blob_sha1"]){
   ok(k+"_baseline_"+field,identities[oldPath][field]===proposal.baseline[k][field]);
   ok(k+"_current_"+field,identities[newPath][field]===proposal.candidate[k][field]);
  }
  let forward=before;
  for(let i=0;i<d.length;i++){const row=d[i];ok(k+"_forward_occurrences_"+i,forward.split(row.before).length-1===row.occurrences);forward=forward.split(row.before).join(row.after);}
  ok(k+"_whole_forward",forward===after);
  let inverse=after;
  for(let i=d.length-1;i>=0;i--){const row=d[i];ok(k+"_inverse_occurrences_"+i,inverse.split(row.after).length-1===row.occurrences);inverse=inverse.split(row.after).join(row.before);}
  ok(k+"_whole_inverse",inverse===before);
 }
 ok("exact_5_6_5_delta_groups",proposal.current_changes.helper.length===5&&proposal.current_changes.exporter.length===6&&proposal.current_changes.workflow.length===5);
 ok("complete_baseline_review_exporter",oldReview.candidate.exporter.git_blob_sha1===identities[paths.exporter[0]].git_blob_sha1);
 ok("complete_baseline_review_workflow",oldReview.candidate.workflow.git_blob_sha1===identities[paths.workflow[0]].git_blob_sha1);
 const e=f["DATA_EXPORTER.py"],h=f["PUBLIC_EVIDENCE_EXPORT.py"],w=f["WORKFLOW.yml.txt"],oldh=f[paths.helper[0]],olde=f[paths.exporter[0]];
 const spec=JSON.parse(e.slice(e.indexOf("SPECS = ")+8,e.indexOf("\nHELPER_SHA256")));
 ok("sole_exact_artifact_scope",JSON.stringify(Object.keys(spec))===JSON.stringify(["215"]));
 ok("all_exact_specs_equal",JSON.stringify(spec)===JSON.stringify(fixed)&&JSON.stringify(spec)===JSON.stringify(template.exact_original_specs)&&JSON.stringify(spec["215"])===JSON.stringify(proposal.target));
 const s=spec["215"],m=metadata[0];
 ok("one_actual_original_metadata",metadata.length===1&&m.id===18131078201&&m.workflow_run.id===52489535810);
 ok("actual_zip_complete_identity",m.size_in_bytes===s.artifact_bytes&&m.digest==="sha256:"+s.artifact_sha256&&s.artifact_bytes===822654);
 ok("actual_original_head",m.workflow_run.head_sha===s.head&&s.head==="1ebe5502a5d0657b5071596ff4858edc2fff8c32");
 ok("actual_job_log_exact_failed_gate",f["history/ORIGINAL215_GITHUB_JOB.log"].includes('require(len(self.provider_paths) == 47, "Selected accepted providers did not all restore")'));
 ok("actual_job_log_terminal_failure",f["history/ORIGINAL215_GITHUB_JOB.log"].includes("VerificationError: Selected accepted providers did not all restore")&&f["history/ORIGINAL215_GITHUB_JOB.log"].includes("Process completed with exit code 1."));
 ok("activation_disabled",template.enabled===false&&template.activation_id===null&&template.task===null&&template.approved_task_id===null);
 ok("activation_review_publication_unset",template.current_data_review_pin===null&&template.approved_preparation_commit===null&&template.deduplication===null);
 ok("activation_native_provider_git_zero",template.native_runs===0&&template.provider_runs===0&&template.git_writes===0);
 ok("activation_current_pins",template.approved_controller_sha256===identities["DATA_EXPORTER.py"].sha256&&template.approved_helper_sha256===identities["PUBLIC_EVIDENCE_EXPORT.py"].sha256&&template.approved_workflow_sha256===identities["WORKFLOW.yml.txt"].sha256);
 const fixedFunctions=(body,name,indent)=>{
  const marker=" ".repeat(indent)+"def "+name+"(",start=body.indexOf(marker);
  if(start<0)throw Error("Missing function "+name);
  const lines=body.slice(start).split("\n");let out=[lines[0]];
  for(let i=1;i<lines.length;i++){const line=lines[i];if(line.trim()&&!line.trim().startsWith("#")&&line.search(/\S/)<=indent)break;out.push(line);}
  return out.join("\n").trimEnd();
 };
 for(const name of ["need","remaining","pin","unique","line","open_root","read_fixed","is_signed","reject_credentials","sanitize_receipt","check_pin","write_all"]){
  ok("unchanged_helper_function_"+name,fixedFunctions(h,name,4)===fixedFunctions(oldh,name,4));
 }
 for(const name of ["require","digest","archive_bytes"]){
  const current=fixedFunctions(e,name,0),baseline=fixedFunctions(olde,name,0).replaceAll("DATA212","DATA215R");
  ok("unchanged_export_function_"+name,current===baseline);
 }
 ok("helper_exact_failure_string",h.includes('receipt["failure"]["error"] == "Selected accepted providers did not all restore"'));
 ok("helper_exact_zero_stage_process_prefix",h.includes('receipt["stages"] == []')&&h.includes('receipt["controlled_subprocesses_started"] == 0'));
 ok("helper_exact44_original_restorations",h.includes('len(receipt["restored_accepted_objects"]) == 44'));
 ok("helper_zero_admitted_only",h.includes("need(admitted == [])")&&!h.includes("if not admitted:\n            return"));
 ok("helper_zero_provider_native_counters",["provider_reconstruction_attempts","accepted_provider_stage_reruns_started","accepted_provider_replays_started","accepted_source_recompilations_started"].every(k=>h.includes('receipt["'+k+'"] == 0'))&&h.includes('receipt["provider_verification_is_repeated"] is False'));
 ok("no_false_runtime_or_final_gate_assertion",!h.includes('receipt["runtime_inputs_unchanged"] is True')&&!h.includes('receipt["final_input_integrity_errors"] == []'));
 ok("original_receipt_not_reserialized",h.includes("public_text = text")&&h.includes("public_text = public_text[:start] + replacement + public_text[end:]")&&h.includes('receipt = jj.loads(text, object_pairs_hook=unique)'));
 ok("only_receipt_when_admitted_empty",h.includes('files = [{"path": "public/LEAN_VERIFICATION.redacted.json"')&&h.includes("if module not in admitted:\n                continue"));
 ok("schema_explicit_failure",h.includes('"schema": "p196-public-failed-prefix-receipt-v1"')&&!h.includes('"schema": "p196-public-admitted-evidence-v1"'));
 ok("charge_scope_preserves_failure",h.includes("original receipt and charge scope unchanged; no component admission."));
 ok("full_stream_bounds_unchanged",h.includes("MAX_BUNDLE, MAX_RECORD, RAW_CHUNK = 16 * 1024 * 1024, 600000, 32768")&&h.includes("deadline = tt.monotonic() + 10.0"));
 ok("complete_stream_end_retained",h.includes('"event": "END"')&&h.includes('"stream_sha256_before_end"')&&h.includes('"file_git_blob_sha1"'));
 ok("signal_cancellation_preserved",h.includes('if type(error).__name__ == "StoppedBySignal":\n            raise'));
 ok("no_native_process_interface",!/\b(?:subprocess|Popen|os\.system|oo\.system)\b/.test(e+"\n"+h));
 ok("original_runner_parsed_never_executed",e.includes('tree = ast.parse(native_source.decode("utf-8"))')&&e.includes("targets = ast.literal_eval(nodes[0])")&&!e.includes("compile(native_source"));
 ok("only_helper_executed_after_pin",e.includes('exec(compile(HELPER_SOURCE, "REVIEWED_PUBLIC_EVIDENCE_EXPORT.py", "exec"), helper_scope)')&&e.includes("hashlib.sha256(HELPER_SOURCE).hexdigest() == HELPER_SHA256"));
 ok("artifact_only_read_api",!/\b(?:POST|PATCH|PUT|DELETE)\b/.test(e)&&e.includes('get_api("/actions/runs/"')&&e.includes('get_api("/actions/artifacts/"'));
 ok("read_redirect_token_separation",e.includes('redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA215R"})'));
 ok("complete_original_zip_byte_gate",e.includes('len(data) == spec["artifact_bytes"]')&&e.includes('hashlib.sha256(data).hexdigest() == spec["artifact_sha256"]'));
 ok("archive_path_and_member_caps",e.includes('len(z.infolist()) <= 256')&&e.includes('total + item.file_size <= MAX')&&e.includes('stat.S_IFMT(mode) in (0, stat.S_IFREG)'));
 ok("fresh_owned_temp_root",e.includes('("p196-data215r-" + SCOPE)')&&e.includes("root.mkdir(mode=0o700, exist_ok=False)"));
 ok("original_receipt_runner_target_binding",e.includes('report["github"]["GITHUB_SHA"] == spec["head"]')&&e.includes('hashlib.sha256(native_source).hexdigest() == spec["runner_sha256"]')&&e.includes('[row["module"] for row in targets] == spec["targets"]'));
 ok("claim_nonempty_current_fence_gate",e.includes('bool(task["taskId"].strip())')&&e.includes('task["taskId"] == ACTIVATION["approved_task_id"]')&&e.includes('time.time() * 1000 < task["expiresAt"]')&&e.includes('type(task["fence"]) is int'));
 ok("exporter_data_limits_exact",e.includes("resource.RLIMIT_AS, (1024**3, 1024**3)")&&e.includes("resource.RLIMIT_CPU, (120, 120)")&&e.includes("resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2)"));
 ok("exporter_no_component_admission",e.includes('"component_admission": False')&&e.includes('"native_calls": 0, "provider_calls": 0, "git_writes": 0'));
 ok("workflow_readonly_permissions",w.includes("permissions:\n  contents: read\n  actions: read"));
 ok("workflow_one_fixed_matrix",w.includes('scope: ["215"]'));
 ok("workflow_only_activation_trigger",w.includes("paths:\n      - research/checkpoints/existing-artifact-data215r/ACTIVATION.json"));
 ok("workflow_single_attempt_current_head",w.includes('assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&w.includes('commit=os.environ["GITHUB_SHA"]'));
 ok("workflow_rechecks_exact_exporter_helper",w.includes('assert hashlib.sha256(source).hexdigest()=="'+identities["DATA_EXPORTER.py"].sha256+'"')&&w.includes('assert hashlib.sha256(helper).hexdigest()=="'+identities["PUBLIC_EVIDENCE_EXPORT.py"].sha256+'"'));
 ok("workflow_requires_bound_review",w.includes('assert [len(review),hashlib.sha256(review).hexdigest()]==activation["current_data_review_pin"]'));
 ok("workflow_unmodified_wall_controls",w.includes("timeout-minutes: 5")&&w.includes("timeout-minutes: 4"));
 return {schema:"p196-failed215-data-current-independent-checks-v1",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,identities,scope:"Static current-delta and exact-byte review only. No exporter/helper/Python/native execution, API artifact download, source review, provider work or ref mutation."};
}

