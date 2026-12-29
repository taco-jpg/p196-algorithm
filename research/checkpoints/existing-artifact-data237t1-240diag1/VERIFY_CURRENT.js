function verifyFixedData237Diag(files, fingerprint, canon) {
 const base=files["reference/DATA240_EXPORTER.py"],worker=files["DATA_EXPORTER.py"];
 const oldW=files["reference/DATA240_WORKFLOW.yml.txt"],workflow=files["WORKFLOW.yml.txt"];
 const oldT=files["reference/DATA240_ACTIVATION.TEMPLATE.json"],template=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 const helper=files["PUBLIC_EVIDENCE_EXPORT.py"],d=JSON.parse(files["EXACT_DATA_DELTA.json"]),specs=JSON.parse(files["SPECS.json"]);
 const obs237=JSON.parse(files["evidence/ORIGINAL237_OBSERVATION.json"]),obsDiag=JSON.parse(files["evidence/DIAGNOSTIC240_BOUNDARY_OBSERVATION.json"]);
 const peer=JSON.parse(files["reference/JOINT_TRANSPORT_PEER.json"]),checks=[];
 const add=(id,pass,details=null)=>checks.push({id,pass:Boolean(pass),details});
 const eq=(a,b)=>canon(a)===canon(b),count=(s,p)=>s.split(p).length-1;
 function inverseGroups(label,before,after,groups){
  let f=before;for(const g of groups){add(label+"_forward_anchor:"+g.id,count(f,g.before)===g.occurrences);f=f.split(g.before).join(g.after);}
  add(label+"_whole_forward",f===after);let b=after;
  for(const g of [...groups].reverse()){add(label+"_inverse_anchor:"+g.id,count(b,g.after)===g.occurrences);b=b.split(g.after).join(g.before);}
  add(label+"_whole_inverse",b===before);
 }
 inverseGroups("worker",base,worker,d.worker_groups);
 inverseGroups("workflow",oldW,workflow,d.workflow_groups);
 let t=JSON.parse(oldT);for(const op of d.template_operations){add("template_preimage:"+op.path,eq(t[op.path.slice(1)],op.before));t[op.path.slice(1)]=op.after;}
 add("template_whole_forward",eq(t,template));for(const op of [...d.template_operations].reverse())t[op.path.slice(1)]=op.before;
 add("template_whole_inverse",eq(t,JSON.parse(oldT)));
 add("template_raw_preimage_exact",d.template_raw_before===oldT);
 add("template_raw_current_exact",d.template_raw_after===files["ACTIVATION.TEMPLATE.json"]);
 const known=[
 ["baseline_worker",base,"f6ee2b6ae578101f032ef22ba6988b442ef78223"],
 ["baseline_workflow",oldW,"f609540b9a2716b9e4481a5e39343de8c0af94a3"],
 ["baseline_template",oldT,"4f36c4f7f2cb2fec608e004a185e885cef6f14c8"],
 ["unchanged_helper",helper,"fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"],
 ["baseline_current_peer",files["reference/DATA240_CURRENT_REVIEW.json"],"b999a171dc6f0d16296362452d554b6672498665"],
 ["baseline_actual_success",files["reference/DATA240_ACTUAL_SUCCESS_INTAKE.json"],"0afb15842488e0161e7ddc11d3a302ee9422a443"],
 ["original237_observation",files["evidence/ORIGINAL237_OBSERVATION.json"],"e199d1afb13f98896683f93058813a87fc7c2093"],
 ["original_diag_observation",files["evidence/DIAGNOSTIC240_BOUNDARY_OBSERVATION.json"],"2cdb0d7211fa2704546a4ee4b3398219d50b034d"],
 ["visible237_log",files["evidence/ORIGINAL237_COMPLETE_VISIBLE_COMPILER.txt"],"cf560cbf89fcf0f8a6a7e9e0afedb2afc75ee2d9"],
 ["marker_reference",files["evidence/DIAGNOSTIC240_EXPECTED_MARKERS.jsonl"],"0e4f44c88457ab75c41489b1092b73b7369a8294"],
 ["joint_current_peer",files["reference/JOINT_TRANSPORT_PEER.json"],"c63e93c17042e5190df08888fa60e3b37658ff37"]
 ];
 for(const [name,raw,pin]of known)add("whole_binding:"+name,fingerprint(raw).git_blob_sha1===pin,fingerprint(raw));
 add("worker_current_delta_pin",eq(fingerprint(worker),d.current.worker));
 add("workflow_current_delta_pin",eq(fingerprint(workflow),d.current.workflow));
 add("template_current_delta_pin",eq(fingerprint(files["ACTIVATION.TEMPLATE.json"]),d.current.template));
 function pythonLiteralJSON(raw){
  let out="",i=0;
  while(i<raw.length){
   if(raw[i]==='"'){let j=i+1;while(j<raw.length){if(raw[j]==="\\"){j+=2;continue;}if(raw[j]==='"'){j++;break;}j++;}JSON.parse(raw.slice(i,j));out+=raw.slice(i,j);i=j;continue;}
   const word=raw.slice(i).match(/^[A-Za-z_][A-Za-z_0-9]*/);
   if(word){const value={True:"true",False:"false",None:"null"}[word[0]];if(value===undefined)throw new Error("Nonliteral Python token "+word[0]);out+=value;i+=word[0].length;}
   else {out+=raw[i];i++;}
  }
  return JSON.parse(out);
 }
 const specRaw=worker.slice(worker.indexOf("SPECS = ")+8,worker.indexOf("\nHELPER_SHA256"));
 const currentSpecs=pythonLiteralJSON(specRaw);
 add("python_specs_roundtrip",eq(currentSpecs,specs));
 add("strict_two_scopes",eq(Object.keys(specs),["237t1","240diag1"]));
 add("activation_specs_equal",eq(template.exact_original_specs,specs));
 add("workflow_two_scope_matrix",workflow.includes('scope: ["237t1", "240diag1"]'));
 add("activation_two_scope_guard",worker.includes('ACTIVATION["scopes"] == ["237t1", "240diag1"] and'));
 add("activation_exact_specs_guard",worker.includes('ACTIVATION["exact_original_specs"] == SPECS and'));
 for(const [scope,observation,p]of [["237t1",obs237,peer.scopes["237"]],["240diag1",obsDiag,peer.scopes["240diag1"]]]){
  const s=specs[scope];
  for(const key of ["run_id","head","job_id","artifact_id","artifact_bytes","artifact_sha256"])add(scope+"_binding:"+key,s[key]===observation.binding[key]);
  add(scope+"_runner_sha",s.runner_sha256===p.runner.sha256);
  add(scope+"_workflow_sha",s.native_workflow_sha256===p.workflow.sha256);
  add(scope+"_failure_conclusion",s.conclusion==="failure");
 }
 add("237_workflow_path",specs["237t1"].workflow_path===".github/workflows/p196-thirteen-complete-successor-core.yml");
 add("diag_workflow_path",specs["240diag1"].workflow_path===".github/workflows/p196-four-middle-declaration-diagnostic240diag1.yml");
 add("237_target",eq(specs["237t1"].targets,["OneEightLow111ThirteenCompleteSuccessor"]));
 add("diag_target",eq(specs["240diag1"].targets,["OneEightLow111FourMiddleSuccessor"]));
 const l=specs["237t1"].extra_public_log,z=specs["240diag1"].extra_public_log;
 add("237_raw3420_full_read",l.expected_bytes===3420&&l.source_log_bytes_read===3420);
 add("237_complete_visibility",l.known_rendered_hook_prefix===files["evidence/ORIGINAL237_COMPLETE_VISIBLE_COMPILER.txt"]&&l.rendered_prefix_characters===Array.from(l.known_rendered_hook_prefix).length);
 add("237_visible_bytes3419_chars3409",fingerprint(l.known_rendered_hook_prefix).bytes===3419&&l.rendered_prefix_characters===3409);
 add("237_failed_compile_guard",l.expected_kind==="compile"&&l.expected_returncode===1);
 add("diag_empty_raw_guard",z.expected_bytes===0&&z.source_log_bytes_read===0&&z.known_rendered_hook_prefix===""&&z.rendered_prefix_characters===0);
 add("diag_failed_compile_guard",z.expected_kind==="diagnostic_compile"&&z.expected_returncode===-15);
 add("diag_only_flag",specs["240diag1"].diagnostic_only===true&&specs["237t1"].diagnostic_only===false);
 const marker=files["evidence/DIAGNOSTIC240_EXPECTED_MARKERS.jsonl"],extra=specs["240diag1"].extra_diagnostic;
 add("exact_marker_pin",eq(extra.marker_pin,{bytes:fingerprint(marker).bytes,sha256:fingerprint(marker).sha256,git_blob_sha1:fingerprint(marker).git_blob_sha1}));
 add("exact34_marker_values",eq(marker.trimEnd().split("\n").map(x=>JSON.parse(x)),obsDiag.progress.records)&&obsDiag.progress.records.length===34);
 add("expected_full_capture_value",eq(extra.expected_capture,obsDiag.progress));
 add("bounded_capture16KiB",extra.progress_capture_maximum_bytes===16384);
 add("fixed_marker_path",extra.marker_path==="diagnostic/P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl");
 add("fixed_capture_path",extra.progress_capture_path==="diagnostic/PROGRESS_CAPTURE.json");
 add("no_capture_body_reconstruction",worker.includes('capture_raw = members[row["progress_capture_path"]]'));
 add("raw_marker_read",worker.includes('marker = members[row["marker_path"]]'));
 add("capture_duplicate_key_rejection",worker.includes('require(key not in result, "DUPLICATE_PROGRESS_CAPTURE_KEY")'));
 add("capture_full_receipt_observation_join",worker.includes('encode(capture) == encode(report["diagnostic_progress"]) ==\n                encode(row["expected_capture"])'));
 add("exact34_of41_guard",worker.includes('marker.count(b"\\n") == 34')&&worker.includes('capture["expected_records"] == 41'));
 add("diagnostic_admission_false",worker.includes('capture["admission"] is False')&&worker.includes('report["diagnostic_object_admission"] is False'));
 add("original_job_get_join",worker.includes('job = get_api("/actions/jobs/" + str(spec["job_id"]))')&&worker.includes('job["head_sha"] == spec["head"]'));
 add("native_workflow_archive_join",worker.includes('native_workflow = members["control/WORKFLOW.yml"]'));
 function span(s,left,right){const p=s.indexOf(left);if(p<0)throw new Error("Missing "+left);const q=s.indexOf(right,p+left.length);if(q<0)throw new Error("Missing "+right);return s.slice(p,q);}
 const normalize=s=>s.replaceAll("P196-existing-artifact-DATA237T1-240DIAG1","P196-existing-artifact-DATA240");
 add("API_transport_engine_exact",normalize(span(worker,"def get_api(","def archive_bytes("))===span(base,"def get_api(","def archive_bytes("));
 add("archive_redirect_engine_exact",normalize(span(worker,"def archive_bytes(","def main():"))===span(base,"def archive_bytes(","def main():"));
 add("ZIP_engine_exact",span(worker,"    members, total = {}, 0","    original = members[")===span(base,"    members, total = {}, 0","    original = members["));
 add("resource_limits_exact",span(worker,"    resource.setrlimit(","    spec = SPECS[")===span(base,"    resource.setrlimit(","    spec = SPECS["));
 add("native_AST_read_only_exact",span(worker,"    # Parse the authenticated","    helper_scope =")===span(base,"    # Parse the authenticated","    helper_scope ="));
 add("hook_rendering_exact",span(worker,'        text = extra[:','        print("P196_DATA')===span(base,'        text = extra[:','        print("P196_DATA'));
 add("helper_call_exact",worker.includes('helper_scope["emit_public_admitted_evidence"](evidence, targets, provider_modules)'));
 add("no_accepted_component_guard",worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'));
 add("no_provider_export_guard",worker.includes('"NO_PROVIDER_EXPORT"'));
 add("token_not_forwarded",worker.includes('redirected = urllib.request.Request(location, headers={"User-Agent":')&&!span(worker,"        redirected =","    require(len(data)").includes("Authorization"));
 add("exact_797_owner_guard",worker.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"'));
 add("task_nonempty_fence_expiry_guards",worker.includes('"NONEMPTY_CURRENT_DATA_TASK_ID"')&&worker.includes('type(task["fence"]) is int')&&worker.includes('time.time() * 1000 < task["expiresAt"]'));
 add("read_only_permissions",workflow.includes("permissions:\n  contents: read\n  actions: read")&&!workflow.includes("contents: write"));
 add("worker_sha_twice",count(workflow,fingerprint(worker).sha256)===2);
 add("helper_sha_twice",count(workflow,fingerprint(helper).sha256)===2);
 add("template_hash_joins",template.approved_controller_sha256===fingerprint(worker).sha256&&template.approved_workflow_sha256===fingerprint(workflow).sha256&&template.approved_helper_sha256===fingerprint(helper).sha256);
 for(const key of ["activation_id","approved_preparation_commit","current_data_review_pin","task","approved_task_id","deduplication","current_root_ledger_observation"])add("disabled_authority:"+key,template[key]===null);
 add("disabled_enabled_flag",template.enabled===false);
 add("zero_native_provider_git",template.native_runs===0&&template.provider_runs===0&&template.git_writes===0);
 add("alphanumeric_public_tag",count(worker,"P196_DATA237T1240DIAG1_")===5&&!worker.includes("P196_DATA237T1_240DIAG1_"));
 add("current_review_alias_pinned",workflow.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",100000)')&&workflow.includes('activation["current_data_review_pin"]'));
 add("job_step_bounds_5_4",workflow.includes("timeout-minutes: 5")&&workflow.includes("timeout-minutes: 4"));
 add("strict_helper_runtime_gate_preserved",helper.includes('receipt["runtime_inputs_unchanged"] is True')&&helper.includes('receipt["final_input_integrity_errors"] == []'));
 add("strict_helper_signed_url_sanitization",helper.includes('def sanitize_receipt(original):')&&helper.includes('"receipt_redactions": redactions'));
 return {schema:"p196-data237t1-240diag1-current-author-data-v1",status:checks.every(x=>x.pass)?"PASS_DISABLED_DATA_ONLY":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
 execution:{exporter:0,helper:0,Python:0,artifact_API:0,native:0,provider:0,old_suites:0,probe:0,ref_mutation:0},
 qualification:"Current author static comparisons only; original artifacts have not been acquired. Independent current control review and fresh Root authority remain required."};
}
