function reviewPairCurrent(i,H){
 const checks=[], check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const canon=x=>JSON.stringify((function walk(v){if(Array.isArray(v))return v.map(walk);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,walk(v[k])]));return v;})(x));
 const eq=(a,b)=>canon(a)===canon(b);
 const pinEq=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const f=i.files,w=f["DATA_EXPORTER.py"],wf=f["WORKFLOW.yml.txt"],t=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),spec=JSON.parse(f["SPECS.json"]),d=JSON.parse(f["EXACT_DATA_DELTA.json"]),desc=i.descriptor;
 check("complete35_members",Object.keys(f).length===35&&i.index.member_count===35&&i.readback.member_count===35);
 for(const row of i.index.members){
  const raw=f[row.path],got=typeof raw==="string"?H.fingerprint(raw):{};
  check("whole_member:"+row.path,pinEq(got,row));
  check("actual_origin:"+row.path,row.origin?.kind==="git_blob"&&row.origin.repository==="taco-jpg/p196-algorithm"&&row.origin.blob_sha===got.git_blob_sha1);
  const rb=i.readback.rows.find(x=>x.path===row.path);
  check("readback_join:"+row.path,rb&&pinEq(rb,got)&&rb.complete_git_readback===true&&rb.complete_carrier_member_match===true);
 }
 for(const [key,path]of[["worker","DATA_EXPORTER.py"],["workflow","WORKFLOW.yml.txt"],["template","ACTIVATION.TEMPLATE.json"],["helper","PUBLIC_EVIDENCE_EXPORT.py"]])check("operative_pin:"+key,pinEq(H.fingerprint(f[path]),desc.operative[key]));
 check("main_exact",pinEq(H.fingerprint(f["AUTHOR_REPORT.json"]),desc.main));
 check("delta_exact",pinEq(H.fingerprint(f["EXACT_DATA_DELTA.json"]),desc.exact_delta));
 check("baseline_worker",pinEq(H.fingerprint(f["reference/DATA240_EXPORTER.py"]),d.baseline.worker));
 check("baseline_workflow",pinEq(H.fingerprint(f["reference/DATA240_WORKFLOW.yml.txt"]),d.baseline.workflow));
 check("baseline_template",pinEq(H.fingerprint(f["reference/DATA240_ACTIVATION.TEMPLATE.json"]),d.baseline.template));
 function applyText(start,groups,forward,prefix){let s=start;for(const g of(forward?groups:[...groups].reverse())){const from=forward?g.before:g.after,to=forward?g.after:g.before;const n=from?s.split(from).length-1:0;check(prefix+":"+g.id,n===g.occurrences);if(n===g.occurrences)s=s.split(from).join(to);}return s;}
 check("worker14",d.worker_groups.length===14);check("workflow4",d.workflow_groups.length===4);check("template5",d.template_operations.length===5);
 check("whole_worker_forward",applyText(f["reference/DATA240_EXPORTER.py"],d.worker_groups,true,"worker_forward")===w);
 check("whole_worker_inverse",applyText(w,d.worker_groups,false,"worker_inverse")===f["reference/DATA240_EXPORTER.py"]);
 check("whole_workflow_forward",applyText(f["reference/DATA240_WORKFLOW.yml.txt"],d.workflow_groups,true,"workflow_forward")===wf);
 check("whole_workflow_inverse",applyText(wf,d.workflow_groups,false,"workflow_inverse")===f["reference/DATA240_WORKFLOW.yml.txt"]);
 let tv=JSON.parse(f["reference/DATA240_ACTIVATION.TEMPLATE.json"]);
 for(const op of d.template_operations){const k=op.path.slice(1);check("template_forward:"+k,op.op==="replace"&&eq(tv[k],op.before));tv[k]=op.after;}
 check("whole_template_forward",eq(tv,t));
 for(const op of [...d.template_operations].reverse()){const k=op.path.slice(1);check("template_inverse:"+k,eq(tv[k],op.after));tv[k]=op.before;}
 check("whole_template_inverse",eq(tv,JSON.parse(f["reference/DATA240_ACTIVATION.TEMPLATE.json"])));
 check("template_raw_preimage",d.template_raw_before===f["reference/DATA240_ACTIVATION.TEMPLATE.json"]);
 check("template_raw_current",d.template_raw_after===f["ACTIVATION.TEMPLATE.json"]);
 function pyJSON(raw){let out="",quoted=false,escape=false;for(let n=0;n<raw.length;n++){const c=raw[n];if(quoted){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;out+=c;continue;}if(/[A-Za-z_]/.test(c)){let e=n+1;while(e<raw.length&&/[A-Za-z_0-9]/.test(raw[e]))e++;const word=raw.slice(n,e);const value={True:"true",False:"false",None:"null"}[word];if(value===undefined)throw Error("Unexpected data token "+word);out+=value;n=e-1;}else out+=c;}return JSON.parse(out);}
 const a=w.indexOf("SPECS = ")+8,b=w.indexOf("\nHELPER_SHA256",a);
 check("worker_specs_exact",a>=8&&b>a&&eq(pyJSON(w.slice(a,b)),spec));
 check("template_specs_exact",eq(t.exact_original_specs,spec));
 check("author_specs_exact",eq(JSON.parse(f["AUTHOR_REPORT.json"]).original_specs,spec));
 check("scope_set_exact",eq(Object.keys(spec).sort(),["237t1","240diag1"])&&eq(t.scopes,["237t1","240diag1"]));
 const obs={"237t1":JSON.parse(f["evidence/ORIGINAL237_OBSERVATION.json"]),"240diag1":JSON.parse(f["evidence/DIAGNOSTIC240_BOUNDARY_OBSERVATION.json"])};
 const np=JSON.parse(f["reference/JOINT_TRANSPORT_PEER.json"]);
 for(const scope of["237t1","240diag1"]){
  const s=spec[scope],o=obs[scope],ps=np.scopes[scope==="237t1"?"237":"240diag1"];
  for(const key of["run_id","job_id","head","artifact_id","artifact_bytes","artifact_sha256"])check("tuple:"+scope+":"+key,s[key]===o.binding[key]&&s[key]===desc.original_tuples[scope][key]);
  check("original_conclusion:"+scope,s.conclusion==="failure"&&o.binding.job_conclusion==="failure");
  check("reviewed_native_runner:"+scope,s.runner_sha256===ps.runner.sha256);
  check("reviewed_native_workflow:"+scope,s.native_workflow_sha256===ps.workflow.sha256);
  const stem=scope==="237t1"?"ACTUAL237":"ACTUAL240DIAG";
  check("whole_original_runner:"+scope,H.fingerprint(f["reference/"+stem+"_RUNNER.py.txt"]).sha256===s.runner_sha256);
  check("whole_original_workflow:"+scope,H.fingerprint(f["reference/"+stem+"_WORKFLOW.yml.txt"]).sha256===s.native_workflow_sha256);
  check("exact_raw_log_size:"+scope,s.extra_public_log.expected_bytes===(scope==="237t1"?3420:0));
  check("exact_log_stage:"+scope,s.extra_public_log.expected_kind===(scope==="237t1"?"compile":"diagnostic_compile")&&s.extra_public_log.expected_returncode===(scope==="237t1"?1:-15));
  check("full_visible_prefix_boundary:"+scope,s.extra_public_log.source_log_bytes_read===s.extra_public_log.expected_bytes&&s.extra_public_log.source_log_bytes_read<=16384&&[...s.extra_public_log.known_rendered_hook_prefix].length===s.extra_public_log.rendered_prefix_characters);
 }
 check("237_visible_text_exact",spec["237t1"].extra_public_log.known_rendered_hook_prefix===f["evidence/ORIGINAL237_COMPLETE_VISIBLE_COMPILER.txt"]);
 check("237_visible_text_pin",pinEq(H.fingerprint(f["evidence/ORIGINAL237_COMPLETE_VISIBLE_COMPILER.txt"]),obs["237t1"].rendered_inline_log));
 check("237_visible_not_raw",H.fingerprint(f["evidence/ORIGINAL237_COMPLETE_VISIBLE_COMPILER.txt"]).bytes===3419&&spec["237t1"].extra_public_log.expected_bytes===3420);
 check("240_empty_log_preserved",spec["240diag1"].extra_public_log.known_rendered_hook_prefix===""&&spec["240diag1"].extra_public_log.rendered_prefix_characters===0);
 const marker=f["evidence/DIAGNOSTIC240_EXPECTED_MARKERS.jsonl"],di=spec["240diag1"].extra_diagnostic;
 check("exact_marker_pin",pinEq(H.fingerprint(marker),di.marker_pin));
 check("exact_capture_observation",eq(di.expected_capture,obs["240diag1"].progress));
 const records=marker.trimEnd().split("\n").map(s=>JSON.parse(s));
 check("exact34_prefix_values",records.length===34&&eq(records,di.expected_capture.records));
 check("marker_last",records.at(-1).sequence===33&&records.at(-1).phase==="BEFORE_DECLARATION"&&records.at(-1).declaration==="same_four_middle_low011_support");
 check("capture_bound",di.progress_capture_path==="diagnostic/PROGRESS_CAPTURE.json"&&di.progress_capture_maximum_bytes===16384);
 const helperPin=H.fingerprint(f["PUBLIC_EVIDENCE_EXPORT.py"]);
 check("strict_helper_unchanged",helperPin.git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"&&helperPin.sha256===t.approved_helper_sha256&&d.helper_changes===0);
 const bi=JSON.parse(f["reference/DATA240_ACTUAL_SUCCESS_INTAKE.json"]),bp=JSON.parse(f["reference/DATA240_CURRENT_REVIEW.json"]);
 check("actual_successful_baseline",bi.status==="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION"&&bi.data_recovery.run===52604146280&&bi.data_recovery.job===162777426021&&bi.data_recovery.head==="2840d7e113ca61730daef47edd748a5fc355c8b1");
 check("prior_genuine_peer",H.fingerprint(f["reference/DATA240_CURRENT_REVIEW.json"]).git_blob_sha1==="b999a171dc6f0d16296362452d554b6672498665"&&bp.status==="PASS_DISABLED_DATA_ONLY_FRESH_ROOT_AUTHORITY_REQUIRED");
 for(const key of["activation_id","approved_preparation_commit","current_data_review_pin","task","approved_task_id","deduplication","current_root_ledger_observation"])check("fresh_unset:"+key,t[key]===null);
 check("disabled",t.enabled===false&&t.status==="DISABLED_PENDING_GENUINE_DATA_REVIEW_CURRENT_CLAIM_AND_DEDUP");
 check("actor797",eq(t.required_actual_actor,{owner:"bowen",agentNumber:797}));
 for(const key of["native_runs","provider_runs","git_writes"])check("zero_permission:"+key,t[key]===0);
 check("workflow_two_fixed_jobs",wf.includes('scope: ["237t1", "240diag1"]')&&wf.includes("fail-fast: false"));
 check("workflow_readonly_permissions",wf.includes("contents: read\n  actions: read")&&!wf.includes("contents: write"));
 check("workflow_current_hash_twice",wf.split(desc.operative.worker.sha256).length-1===2);
 check("workflow_peer_gate",wf.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",100000)')&&wf.includes('activation["current_data_review_pin"]'));
 check("runtime_scopes_bound",w.includes('ACTIVATION["exact_original_specs"] == SPECS')&&w.includes('SCOPE in SPECS and TOKEN'));
 check("runtime_claim_exact",w.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"')&&w.includes('task["status"] == "active" and task["resultEventId"] is None')&&w.includes('time.time() * 1000 < task["expiresAt"]'));
 check("original_job_join",w.includes('job["id"] == spec["job_id"] and job["run_id"] == spec["run_id"]')&&w.includes('job["head_sha"] == spec["head"]'));
 check("original_receipt_raw_kept",w.includes('original = members["LEAN_VERIFICATION.json"]')&&w.includes('"original_receipt": digest(original)'));
 check("no_original_runner_execution",w.includes('targets = ast.literal_eval(nodes[0])')&&!/exec\(.*native_source|compile\(native_source/.test(w));
 check("zero_admitted_original",w.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'));
 check("diagnostic_no_admission",w.includes('report["maximum_diagnostic_admissions"] == 0')&&w.includes('report["diagnostic_object_admission"] is False')&&w.includes('report["diagnostic_default_replay"] == "NOT_REQUESTED"')&&w.includes('report["diagnostic_full_literal_audit"] == "NOT_REQUESTED"'));
 check("strict_helper_invocation_preserved",w.includes('helper_scope["emit_public_admitted_evidence"](evidence, targets, provider_modules)'));
 check("complete_raw_log_identity_join",w.includes('identity[key] == matching[0]["log"][key]')&&w.includes('identity["bytes"] == row["expected_bytes"]')&&w.includes('base64.b64encode(extra).decode("ascii")'));
 check("failed_log_unique_role",w.includes('len(matching) == 1 and matching[0]["role"] == "leaf"')&&w.includes('type(matching[0]["returncode"]) is int'));
 function sanitizer(s){const at=s.indexOf("safe_lines = []"),start=s.lastIndexOf("\n",at)+1,finish=s.indexOf('safe_text = "\\n".join(safe_lines)',at)+'safe_text = "\\n".join(safe_lines)'.length;const lines=s.slice(start,finish).split("\n"),pad=lines[0].match(/^ */)[0].length;return lines.map(x=>x.slice(pad)).join("\n");}
 check("original237_hook_sanitizer_exact",sanitizer(w)===sanitizer(f["reference/ACTUAL237_RUNNER.py.txt"]));
 check("original240_hook_sanitizer_exact",sanitizer(w)===sanitizer(f["reference/ACTUAL240DIAG_RUNNER.py.txt"]));
 check("full_known_renderer_match",w.includes('safe_text == row["known_rendered_hook_prefix"]'));
 check("diagnostic_marker_exact_bytes_gate",w.includes('marker_identity == row["marker_pin"]'));
 check("capture_duplicate_keys_rejected",w.includes('require(key not in result, "DUPLICATE_PROGRESS_CAPTURE_KEY")'));
 check("capture_receipt_observation_join",w.includes('encode(capture) == encode(report["diagnostic_progress"]) ==')&&w.includes('encode(row["expected_capture"])'));
 check("capture_complete_raw_export",w.includes('(row["progress_capture_path"], capture_raw, "complete_raw_progress_capture")')&&w.includes('"base64": base64.b64encode(data).decode("ascii")'));
 check("marker_no_partial_fabrication",w.includes('marker.endswith(b"\\n")')&&w.includes('marker.count(b"\\n") == 34')&&w.includes('capture["trailing_partial_record_bytes"] == 0'));
 check("DATA_done_no_admission",w.includes('"component_admission": False'));
 check("no_process_API_added",!/\b(?:subprocess|Popen|os\.system|os\.exec|os\.spawn)\b/.test(w));
 check("read_only_request_shape",!/\bmethod\s*=\s*["'](?:POST|PUT|PATCH|DELETE)/.test(w));
 check("secret_safe_error",w.includes('"error_type": type(error).__name__')&&!w.includes('"error": str(error)'));
 const req=JSON.parse(f["ROOT_INTAKE_REQUIREMENTS.json"]);
 check("intake_two_jobs",req.job_handling.startsWith("Exactly two matrix jobs"));
 check("intake_complete_V1",req.required_per_scope.includes("complete successful P196_PUBLIC_EVIDENCE_V1 BEGIN/CHUNK/END with no FAILED"));
 check("intake_extra_cardinality",req.expected_extra_paths["237t1"].length===1&&req.expected_extra_paths["240diag1"].length===3&&req.duplicate_extra_paths==="REJECT");
 check("intake_opaque_lossless_receipt",req.complete_receipt_requirements.some(x=>x.includes("preserve integer literals using the existing lossless reader")));
 check("intake_cost_from_original_only",req.complete_receipt_requirements.some(x=>x.startsWith("Only the original complete receipt may close")));
 check("cost_unknown_not_zero",desc.whole_original_native_costs["237t1"]===null&&desc.whole_original_native_costs["240diag1"]===null&&desc.exact_cumulative_seconds===null);
 check("history_preserved",!!f["history/PREFREEZE_OBSERVATIONS.json"]&&!!f["history/RUNTIME_RESET_RECOVERY.json"]);
 return{schema:"p196-two-artifact-data-independent-current-comparisons-v1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,execution:{candidate_worker:0,helper:0,artifact_API:0,native:0,provider:0,old_suites:0,ref_mutation:0}};
}
