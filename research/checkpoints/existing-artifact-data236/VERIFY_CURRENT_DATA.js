function verifyDATA236(files,H) {
 const checks=[],add=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const worker=files["DATA_EXPORTER.py"],workflow=files["WORKFLOW.yml.txt"],templateRaw=files["ACTIVATION.TEMPLATE.json"],template=JSON.parse(templateRaw);
 const oldWorker=files["reference/DATA234_EXPORTER.py"],oldWorkflow=files["reference/DATA234_WORKFLOW.yml.txt"],oldTemplate=files["reference/DATA234_ACTIVATION.TEMPLATE.json"];
 const delta=JSON.parse(files["EXACT_DATA_DELTA.json"]);
 function transforms(label,old,now,groups){
  let value=old;
  for(const g of groups){const n=value.split(g.before).length-1;add(label+"_before:"+g.name,n===g.occurrences,g.occurrences);value=value.split(g.before).join(g.after);}
  add(label+"_whole_forward",value===now,H.fingerprint(now));
  for(const g of [...groups].reverse()){const n=value.split(g.after).length-1;add(label+"_after:"+g.name,n===g.occurrences,g.occurrences);value=value.split(g.after).join(g.before);}
  add(label+"_whole_inverse",value===old,H.fingerprint(old));
 }
 add("six_worker_groups",delta.worker.groups.length===6,6);
 add("four_workflow_groups",delta.workflow.groups.length===4,4);
 transforms("worker",oldWorker,worker,delta.worker.groups);
 transforms("workflow",oldWorkflow,workflow,delta.workflow.groups);
 const before=JSON.parse(oldTemplate),current=JSON.parse(oldTemplate);
 add("five_template_fields",delta.template.operations.length===5,5);
 for(const op of delta.template.operations){add("template_before:"+op.field,H.canon(current[op.field])===H.canon(op.before),op.field);current[op.field]=op.after;}
 add("template_whole_forward",JSON.stringify(current,null,2)+"\n"===templateRaw,"exact serialization");
 for(const op of [...delta.template.operations].reverse()){add("template_after:"+op.field,H.canon(current[op.field])===H.canon(op.after),op.field);current[op.field]=op.before;}
 add("template_whole_inverse",JSON.stringify(current,null,2)+"\n"===oldTemplate,"exact serialization");
 const begin=worker.indexOf("SPECS = ")+8,end=worker.indexOf("\nHELPER_SHA256",begin),specs=JSON.parse(worker.slice(begin,end)),spec=specs["236"];
 add("sole236_specs",JSON.stringify(Object.keys(specs))===JSON.stringify(["236"]),Object.keys(specs));
 add("template_exact_specs",H.canon(template.exact_original_specs)===H.canon(specs),"same fixed object");
 function pythonSafe(v){if(v===null||typeof v==="boolean")return false;if(Array.isArray(v))return v.every(pythonSafe);if(typeof v==="object")return Object.values(v).every(pythonSafe);return typeof v==="string"||(typeof v==="number"&&Number.isSafeInteger(v));}
 add("python_literal_safe_fixed_specs",pythonSafe(specs),"no JSON-only null/boolean or non-finite numeric token");
 const wanted={run_id:52566220200,job_id:162646086520,head:"ee97c7491c52c5e827a8f3850f8023f046caacfe",artifact_id:18162384536,artifact_bytes:1487048,artifact_sha256:"1ab28a12178ca759457c0c81b99bbadde4caf99b2f95d20cbe666392d6112a01",workflow_path:".github/workflows/p196-thirteen-seven-contraction-core.yml",runner_sha256:"f78f3e83e39e37cb1e098deeede25eec48bfe4286d856b661e91ccf8cc2d5444",conclusion:"failure"};
 for(const [k,v] of Object.entries(wanted))add("fixed_original:"+k,spec[k]===v,v);
 add("one_original_target",H.canon(spec.targets)===H.canon(["OneEightLow111ThirteenSevenContraction"]),spec.targets);
 const hook=JSON.parse(files["failure/ACTUAL_FAILURE_HOOK.json"]),obs=JSON.parse(files["failure/ACTUAL_FAILURE_OBSERVATION.json"]),extra=spec.extra_public_log;
 add("actual_return1",hook.returncode===1&&hook.status==="FAILED_ACTUAL_STAGE","actual hook");
 add("actual_total21518",hook.source_log_bytes_total===21518&&extra.expected_bytes===21518,21518);
 add("actual_read16384",hook.source_log_bytes_read===16384&&extra.source_log_bytes_read===16384,16384);
 add("actual_truncated",hook.excerpt_truncated===true,"not a full-known-log assertion");
 add("actual_prefix15929",[...hook.log_excerpt].length===15929&&extra.rendered_prefix_characters===15929,15929);
 add("exact_whole_rendered_prefix",extra.known_rendered_hook_prefix===hook.log_excerpt,H.fingerprint(hook.log_excerpt));
 add("observed_original_runner",obs.runner.sha256===spec.runner_sha256&&H.fingerprint(files["reference/ORIGINAL236_NATIVE_RUNNER.py.txt"]).sha256===spec.runner_sha256,"frozen actual native runner");
 add("original_whole_cost_unknown",obs.whole_original_seconds===null&&obs.leaf_compile_seconds==="4.969645132","leaf not whole");
 const native=files["reference/ORIGINAL236_NATIVE_RUNNER.py.txt"],hs=native.indexOf("def emit_leaf_failure_excerpt"),he=native.indexOf("\ndef ",hs+4),nf=native.slice(hs,he<0?undefined:he);
 const ss=nf.indexOf("            safe_lines = []"),se=nf.indexOf('            total = row.get("log"',ss);
 const sanitizer=nf.slice(ss,se).split("\n").map(line=>line.startsWith("    ")?line.slice(4):line).join("\n").trimEnd();
 add("exact_original_hook_sanitizer",ss>=0&&se>ss&&worker.includes(sanitizer),"only indentation shifted by four spaces");
 add("same_original_decode",nf.includes('raw.decode("utf-8", errors="replace")')&&worker.includes('extra[:row["source_log_bytes_read"]].decode("utf-8", errors="replace")'),"same first-read boundary and decode rule");
 add("raw_log_receipt_size_hash_guard",worker.includes('identity[key] == matching[0]["log"][key]')&&worker.includes('for key in ("bytes", "sha256")')&&worker.includes('identity["bytes"] == row["expected_bytes"]'),"raw member identity precedes rendering comparison");
 add("actual_failed_compile_guard",worker.includes('matching[0]["kind"] == "compile"')&&worker.includes('matching[0]["returncode"] == 1'),"original return unchanged");
 add("rendered_prefix_separate",worker.includes('"KNOWN_RENDERED_FAILED_LOG_PREFIX"')&&!worker.includes('"KNOWN_PUBLIC_FAILED_LOG_TEXT"'),"no fabricated known raw suffix");
 add("raw_extra_emission_unchanged",worker.includes('"base64": base64.b64encode(extra).decode("ascii")'),"the exact original bytes");
 add("helper_fbce_exact",H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa","strict original helper");
 add("helper_sha_unchanged",template.approved_helper_sha256==="8ad6dd0ebf3f35571492f8942f0e88b3ff19e8020734906d6b05fec3f53487ac","actual reviewed helper");
 add("zero_admitted_gate_unchanged",worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'),"no component admitted");
 add("canonical_admission_false",worker.includes('report["canonical_pool_admission"] is False'),"required failed scope");
 add("no_original_runner_execution",worker.includes("tree = ast.parse(native_source.decode")&&worker.includes("targets = ast.literal_eval(nodes[0])"),"parse original TARGETS only");
 function fn(text,name){const s=text.indexOf("def "+name+"("),e=text.indexOf("\ndef ",s+4);return text.slice(s,e<0?undefined:e);}
 for(const name of ["require","digest","get_api","archive_bytes"])add("unchanged_function:"+name,fn(worker,name).replaceAll("DATA236","DATA234")===fn(oldWorker,name),name);
 add("unchanged_no_auth_to_storage",worker.includes('redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA236"})'),"no authorization forwarded");
 const zipBegin='    members, total = {}, 0',zipEnd='    original = members["LEAN_VERIFICATION.json"]';
 const span=(raw,a,b)=>raw.slice(raw.indexOf(a),raw.indexOf(b));
 add("whole_zip_engine_unchanged",span(worker,zipBegin,zipEnd)===span(oldWorker,zipBegin,zipEnd),"all path/type/size checks exact");
 add("whole_receipt_target_helper_engine_unchanged",span(worker,zipEnd,'    print("P196_DATA236_BOUND').replaceAll("DATA236","DATA234")===span(oldWorker,zipEnd,'    print("P196_DATA234_BOUND'),"raw original handling, parsed targets and helper execution exact");
 add("disabled",template.enabled===false&&template.status==="DISABLED_PENDING_GENUINE_DATA_REVIEW_CURRENT_CLAIM_AND_DEDUP","no operative authority");
 for(const k of ["activation_id","approved_preparation_commit","current_data_review_pin","task","approved_task_id","deduplication"])add("fresh_authority_null:"+k,template[k]===null,k);
 add("same797_guard",worker.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"'),"exact current actor");
 add("zero_native_provider_git",template.native_runs===0&&template.provider_runs===0&&template.git_writes===0,"DATA-only");
 add("worker_pin",H.fingerprint(worker).sha256===template.approved_controller_sha256,"worker/template");
 add("workflow_pin",H.fingerprint(workflow).sha256===template.approved_workflow_sha256,"workflow/template");
 add("workflow_worker_both_pins",(workflow.split(H.fingerprint(worker).sha256).length-1)===2,"source and activation");
 add("workflow_minimal_permissions",workflow.includes("permissions:\n  contents: read\n  actions: read"),"unchanged");
 add("workflow_five_four_minutes",workflow.includes("timeout-minutes: 5")&&workflow.includes("timeout-minutes: 4"),"unchanged");
 const accepted=JSON.parse(files["reference/DATA234_ACTUAL_INTAKE.json"]);
 add("actual_successful_baseline_data_run",accepted.data_recovery.run===52562099304&&accepted.data_recovery.job===162631722554&&accepted.data_recovery.head==="d0020983b188ec04aa47a2c4553ef27e2df564fb","Root whole actual intake");
 add("baseline_no_native_replay",accepted.data_recovery.native_calls===0&&accepted.data_recovery.provider_calls===0&&accepted.data_recovery.git_writes===0,"actual DATA234 result");
 const peer=JSON.parse(files["reference/DATA234_GENUINE_REVIEW.json"]);
 add("baseline_genuine_worker",peer.worker.sha256===H.fingerprint(oldWorker).sha256,"Root90/12 retained, not rerun");
 add("baseline_genuine_workflow",peer.workflow.sha256===H.fingerprint(oldWorkflow).sha256,"Root90/12 retained");
 return {schema:"p196-data236-current-author-checks-v1",status:checks.every(x=>x.pass)?"PASS_DISABLED_DATA_PREPARATION":"FAILED_DATA_CHECK",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,records:checks,execution:{worker:0,helper:0,workflow:0,native:0,provider:0,artifact_API:0,environment_probe:0,old_suites:0,ref_mutation:0}};
}
