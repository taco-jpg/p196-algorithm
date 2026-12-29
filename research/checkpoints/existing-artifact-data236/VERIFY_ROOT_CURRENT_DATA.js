function reviewData236(files,baseline,H,descriptor,originalHook,originalRunner){
 const checks=[],add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const delta=JSON.parse(files["EXACT_DATA_DELTA.json"]),worker=files["DATA_EXPORTER.py"],workflow=files["WORKFLOW.yml.txt"],a=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 for(const [key,path,ref] of [["worker","DATA_EXPORTER.py","reference/DATA234_EXPORTER.py"],["workflow","WORKFLOW.yml.txt","reference/DATA234_WORKFLOW.yml.txt"]]){
  add(key+"_actual234_baseline",files[ref]===baseline[path],H.fingerprint(files[ref]));
  let forward=files[ref],back=files[path];
  for(const g of delta[key].groups){add(key+"_forward_count_"+g.name,forward.split(g.before).length-1===g.occurrences,g.occurrences);forward=forward.split(g.before).join(g.after);}
  for(const g of delta[key].groups.slice().reverse()){add(key+"_reverse_count_"+g.name,back.split(g.after).length-1===g.occurrences,g.occurrences);back=back.split(g.after).join(g.before);}
  add(key+"_whole_forward_exact",forward===files[path],H.fingerprint(forward));add(key+"_whole_inverse_exact",back===files[ref],H.fingerprint(back));
 }
 add("actual234_template_baseline",files["reference/DATA234_ACTIVATION.TEMPLATE.json"]===baseline["ACTIVATION.TEMPLATE.json"],"exact successful baseline template");
 let forward=JSON.parse(files["reference/DATA234_ACTIVATION.TEMPLATE.json"]),back=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 for(const op of delta.template.operations){add("template_before_"+op.field,H.canon(forward[op.field])===H.canon(op.before),op.field);forward[op.field]=op.after;}
 for(const op of delta.template.operations.slice().reverse()){add("template_after_"+op.field,H.canon(back[op.field])===H.canon(op.after),op.field);back[op.field]=op.before;}
 add("template_whole_forward",JSON.stringify(forward,null,2)+"\n"===files["ACTIVATION.TEMPLATE.json"],"complete raw text");
 add("template_whole_inverse",JSON.stringify(back,null,2)+"\n"===files["reference/DATA234_ACTIVATION.TEMPLATE.json"],"complete raw text");
 add("strict_helper_unchanged",files["PUBLIC_EVIDENCE_EXPORT.py"]===baseline["PUBLIC_EVIDENCE_EXPORT.py"]&&H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa","no helper change");
 const specText=worker.slice(worker.indexOf("SPECS = ")+8,worker.indexOf("\nHELPER_SHA256")).trim(),specs=JSON.parse(specText),s=specs["236"];
 add("one_fixed_scope",Object.keys(specs).length===1&&Object.keys(specs)[0]==="236",Object.keys(specs));
 const expected={run_id:52566220200,job_id:162646086520,head:"ee97c7491c52c5e827a8f3850f8023f046caacfe",artifact_id:18162384536,artifact_bytes:1487048,artifact_sha256:"1ab28a12178ca759457c0c81b99bbadde4caf99b2f95d20cbe666392d6112a01",workflow_path:".github/workflows/p196-thirteen-seven-contraction-core.yml",runner_sha256:"f78f3e83e39e37cb1e098deeede25eec48bfe4286d856b661e91ccf8cc2d5444",conclusion:"failure"};
 for(const [key,value] of Object.entries(expected))add("fixed_original_"+key,s[key]===value,value);
 add("sole_original_target",JSON.stringify(s.targets)===JSON.stringify(["OneEightLow111ThirteenSevenContraction"]),s.targets);
 add("original_runner_byte_exact",files["reference/ORIGINAL236_NATIVE_RUNNER.py.txt"]===originalRunner&&H.fingerprint(originalRunner).git_blob_sha1==="bed25deb8b47a5d6bccbaf3e6ed4cb5e338e73b6","actual executed source");
 add("actual_hook_byte_exact",files["failure/ACTUAL_FAILURE_HOOK.json"]===JSON.stringify(originalHook,null,2)+"\n","actual original job hook");
 add("complete_original_log_length",s.extra_public_log.expected_bytes===21518&&originalHook.source_log_bytes_total===21518,"complete raw log size, hash recovered only from receipt");
 add("rendered_hook_identity",s.extra_public_log.known_rendered_hook_prefix===originalHook.log_excerpt&&s.extra_public_log.rendered_prefix_characters===15929&&originalHook.log_excerpt.length===15929,"whole actual rendered text");
 add("read_boundary16384",s.extra_public_log.source_log_bytes_read===16384&&originalHook.source_log_bytes_read===16384&&originalHook.excerpt_truncated===true,"truncated original hook");
 const sanitize=raw=>{const i=raw.indexOf("safe_lines = []"),j=raw.indexOf('safe_text = "\\n".join(safe_lines)',i);if(i<0||j<0)throw Error("No sanitizer");return raw.slice(i,j+'safe_text = "\\n".join(safe_lines)'.length).split("\n").map(x=>x.trim()).join("\n");};
 add("original_hook_sanitizer_exact",sanitize(worker)===sanitize(originalRunner),"same UTF8 replacement, sensitive-line and URL transformation");
 add("raw_hash_and_bytes_required",worker.includes('identity[key] == matching[0]["log"][key]')&&worker.includes('for key in ("bytes", "sha256")')&&worker.includes('identity["bytes"] == row["expected_bytes"]'),"full original receipt binding");
 add("rendered_prefix_separate",worker.includes('safe_text[:row["rendered_prefix_characters"]] ==')&&worker.includes('row["known_rendered_hook_prefix"]'),"not a raw-prefix assertion");
 add("full_raw_log_export",worker.includes('"base64": base64.b64encode(extra).decode("ascii")'),"complete unchanged member");
 add("no_literal_full_log_guess",!worker.includes("public_text_without_final_line_endings"),"no fabricated suffix");
 add("template_specs_match_code",H.canon(a.exact_original_specs)===H.canon(specs),"exact full fixed specs");
 add("disabled_fresh_authority",a.enabled===false&&a.task===null&&a.approved_task_id===null&&a.activation_id===null&&a.approved_preparation_commit===null&&a.current_data_review_pin===null&&a.deduplication===null,"all current authority unset");
 add("no_native_provider_git",a.native_runs===0&&a.provider_runs===0&&a.git_writes===0,"DATA-only");
 add("actual_actor797",a.required_actual_actor.owner==="bowen"&&a.required_actual_actor.agentNumber===797,"current actor");
 add("worker_workflow_pin",a.approved_controller_sha256===H.fingerprint(worker).sha256&&workflow.split(H.fingerprint(worker).sha256).length-1===2,"two exact bootstrap bindings");
 add("workflow_template_pin",a.approved_workflow_sha256===H.fingerprint(workflow).sha256,"complete current workflow");
 add("helper_template_pin",a.approved_helper_sha256===H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).sha256,"strict unchanged helper");
 add("current_claim_check_retained",worker.includes('time.time() * 1000 < task["expiresAt"]')&&worker.includes('task["taskId"] == ACTIVATION["approved_task_id"]'),"current797 task and expiry");
 add("failed_component_empty",worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'),"no failed component promotion");
 add("original_script_parsed_not_run",worker.includes("targets = ast.literal_eval(nodes[0])")&&!worker.includes('exec(native_source'),"data literal only");
 add("public_data_termination",worker.includes('"component_admission": False')&&worker.includes("P196_DATA236_DONE"),"transport completion separate from native");
 add("fixed_resource_caps",worker.includes("resource.RLIMIT_CPU, (120, 120)")&&worker.includes("resource.RLIMIT_AS, (1024**3, 1024**3)")&&workflow.includes("timeout-minutes: 5"),"unchanged DATA caps");
 add("known_native_cost_unknown",descriptor.fixed_original.whole_wrapper_seconds===null&&descriptor.fixed_original.compile_leaf_added_separately===false,"leaf4.969645132 not whole");
 const assessments=[
 "The actually successful DATA234 worker, workflow and template are exact baselines. Their prior90/12 genuine review is reused without rerunning its suite.",
 "Six worker groups, four workflow groups and five template field changes reconstruct both complete original and current texts in both directions.",
 "The only operational new comparison is the original rendered-hook transformation; the fetch, ZIP, receipt, helper, resources and fresh-claim engine remain unchanged.",
 "The fixed original236 run/head/job and complete1487048-byte artifact SHA256 match the actual failed run and upload log. Only that existing artifact may be retrieved.",
 "The complete21518-byte raw compile log is tied to the original receipt's hash and size. No raw suffix, final newline, log hash or whole cost is supplied speculatively.",
 "The original hook decoded at most16384 raw bytes, then normalized lines and redacted sensitive lines/URLs before clipping. Current code reproduces that exact transformation and compares the measured15929-character result separately.",
 "The superseded8192 display estimate is not used for verification. Equality of the rendered prefix does not replace the whole raw receipt binding.",
 "The unchanged fbce helper preserves its strict complete-public-evidence protocol and object-admission rules. Native execution is never performed by this DATA worker.",
 "The native runner is parsed only with ast.literal_eval for its authenticated TARGETS data. The runner, compiler, checker and providers are not executed.",
 "The original receipt must report empty accepted_modules and component_verified_prefix. A failed compiled object cannot become an admitted provider through recovery.",
 "Whole original receipt, archive binding, complete public protocol, complete EXTRA log and terminal DONE must all be present before Root closes custody or cost.",
 "The template is disabled and binds no task, activation, preparation, current review or deduplication. Root must provide a fresh current797 claim and current operative accounting.",
 "Original236 whole wrapper cost remains unknown;4.969645132 is only its compile leaf and is not added separately. DATA transport time remains separate from the native ledger.",
 "This is independent DATA-control review, not Lean acceptance or a P196 result. The current96 author suite and old suites were not rerun."
 ];
 return {schema:"p196-root797-independent-DATA236-review-v1",status:checks.every(x=>x.pass)?"PASS_DISABLED_DATA_ONLY_FRESH_AUTHORITY_REQUIRED":"FAIL_CURRENT_DATA_REVIEW",reviewer:"/root",author:"/root/uniform_gluing",checks,comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,assessments,worker:H.fingerprint(worker),workflow:H.fingerprint(workflow),helper:H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]),template:H.fingerprint(files["ACTIVATION.TEMPLATE.json"]),original:expected,actual_hook:H.fingerprint(files["failure/ACTUAL_FAILURE_HOOK.json"]),raw_original_log_bytes:21518,rendered_prefix_characters:15929,whole_original_native_cost:null,known_lower_observation:"7607.8796927499926",exact_total:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",execution:{author96:0,old90:0,native:0,provider:0,helper:0,artifact:0,probe:0},original_baseline234_review:"d89c9b2a160aa8921fbc3836df91c6c763e2d7b9"};
}
