function checkDATA234(B,C,H){
const rows=[],ck=(id,p,d)=>rows.push({id,pass:!!p,...(d===undefined?{}:{detail:d})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=H.fingerprint;
function checkInverse(label,old,now,gs){let f=old,r=now;for(const g of gs){ck(label+"_forward:"+g.id,f.split(g.before).length-1===g.occurrences);f=f.split(g.before).join(g.after);}for(const g of [...gs].reverse()){ck(label+"_reverse:"+g.id,r.split(g.after).length-1===g.occurrences);r=r.split(g.after).join(g.before);}ck(label+"_whole_forward",f===now);ck(label+"_whole_inverse",r===old);}
ck("5worker4workflow5template",C.delta.worker_groups.length===5&&C.delta.workflow_groups.length===4&&C.delta.template_operations.length===5);
checkInverse("worker",B.worker,C.worker,C.delta.worker_groups);checkInverse("workflow",B.workflow,C.workflow,C.delta.workflow_groups);
const a=JSON.parse(C.template),oldA=JSON.parse(B.template),rev=JSON.parse(C.template),fwd=JSON.parse(B.template);
for(const o of C.delta.template_operations){const k=o.path[0];ck("template:"+k,o.path.length===1&&eq(oldA[k],o.before)&&eq(a[k],o.after));rev[k]=o.before;fwd[k]=o.after;}
ck("template_whole_inverse",eq(rev,oldA));ck("template_whole_forward",eq(fwd,a));
const s=C.specs["234"],hook=JSON.parse(C.hook),t=JSON.parse(C.native_runner.match(/^TARGETS = (.*)$/m)[1]);
ck("sole234",Object.keys(C.specs).length===1&&eq(s.targets,["OneEightLow111FiveThirteenNineSuccessor"])&&eq(a.scopes,["234"]));
ck("run_job_head",s.run_id===52552285774&&s.job_id===162597471848&&s.head==="14a82e808154f7a4eefaf9bf84fc33e9ce554107");
ck("archive_identity",s.artifact_id===18157971155&&s.artifact_bytes===1474477&&s.artifact_sha256==="34245b93399000713941c417b0bc8e6ad74ea28e11e3ec56980f048c87f95b73");
ck("native_runner_identity",fp(C.native_runner).git_blob_sha1==="945ca4cf345e909aacfd0102d9ab63976796cd4d"&&fp(C.native_runner).sha256===s.runner_sha256);
ck("original_native_source_audit",t.length===1&&eq(t.map(x=>x.module),s.targets)&&t[0].source_git_sha1==="90e303ba76367e9b06dd3dc5a65dab1a5a927c68"&&t[0].audit_git_sha1==="b5f43db181900c69c02a05058c7baede445c9b95");
ck("original_workflow",s.workflow_path===".github/workflows/p196-small-five-thirteen-nine-successor-core.yml"&&s.conclusion==="failure");
ck("fixed_literal",eq(JSON.parse(C.worker.match(/SPECS = ([\s\S]*?)\nHELPER_SHA256 = /)[1]),C.specs));
ck("Python_literal_subset",!/\b(?:null|true|false)\b/.test(JSON.stringify(C.specs).replace(/"(?:\\.|[^"\\])*"/g,'""')));
ck("helper_unchanged_fbce",C.helper===B.helper&&fp(C.helper).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa");
ck("helper_current_pins",a.approved_helper_sha256===fp(C.helper).sha256&&C.worker.includes('HELPER_SHA256 = "'+fp(C.helper).sha256+'"')&&C.workflow.split(fp(C.helper).sha256).length-1===2);
ck("worker_current_pins",a.approved_controller_sha256===fp(C.worker).sha256&&C.workflow.split(fp(C.worker).sha256).length-1===2);
ck("workflow_current_pin",a.approved_workflow_sha256===fp(C.workflow).sha256);
ck("template_disabled",a.enabled===false&&a.status==="DISABLED_PENDING_GENUINE_DATA_REVIEW_CURRENT_CLAIM_AND_DEDUP");
for(const k of ["task","approved_task_id","approved_preparation_commit","current_data_review_pin","activation_id","deduplication"])ck("fresh_null:"+k,a[k]===null);
ck("no_native_provider_git",a.native_runs===0&&a.provider_runs===0&&a.git_writes===0);
ck("fresh_scope_output_labels",C.worker.includes('ACTIVATION["scopes"] == ["234"]')&&C.worker.includes('"p196-data234-"')&&["BOUND","EXTRA","DONE","FAILED"].every(k=>C.worker.includes("P196_DATA234_"+k)));
ck("no_old233_operative_scope",!C.worker.includes("DATA233")&&!C.worker.includes('"p196-data233-"')&&!C.workflow.includes("data233")&&!C.workflow.includes('scope: ["233"]'));
ck("fresh_workflow_path",C.workflow.includes('scope: ["234"]')&&C.workflow.includes("research/checkpoints/existing-artifact-data234/ACTIVATION.json")&&C.workflow.includes(".github/workflows/p196-existing-artifact-data234.yml"));
ck("common_engine_exact_except_labels",C.worker.slice(C.worker.indexOf("HELPER_SHA256 =")).split("DATA234").join("DATA233").split('"p196-data234-"').join('"p196-data233-"').split('ACTIVATION["scopes"] == ["234"]').join('ACTIVATION["scopes"] == ["233"]')===B.worker.slice(B.worker.indexOf("HELPER_SHA256 =")));
ck("real797_task_guards",C.worker.includes('task["agentNumber"] == 797')&&C.worker.includes('task["owner"] == "bowen"')&&C.worker.includes('task["taskId"] == ACTIVATION["approved_task_id"]')&&C.worker.includes('bool(task["taskId"].strip())')&&C.worker.includes('time.time() * 1000 < task["expiresAt"]'));
ck("limits_unchanged",C.workflow.includes("timeout-minutes: 5")&&C.workflow.includes("timeout-minutes: 4")&&C.worker.includes("resource.RLIMIT_AS, (1024**3, 1024**3)")&&C.worker.includes("resource.RLIMIT_CPU, (120, 120)")&&C.worker.includes("MAX = 32 * 1024 * 1024")&&C.worker.includes("len(z.infolist()) <= 256"));
ck("read_only_permissions",C.workflow.includes("contents: read")&&C.workflow.includes("actions: read")&&!C.workflow.includes("contents: write"));
ck("no_runner_execution",C.worker.includes('tree = ast.parse(native_source.decode("utf-8"))')&&C.worker.includes("targets = ast.literal_eval(nodes[0])")&&!C.worker.includes("exec(native_source")&&!C.worker.includes("compile(native_source")&&!C.worker.includes("subprocess"));
ck("receipt_unadmitted_and_provider_excluded",C.worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []')&&C.worker.includes('"NO_PROVIDER_EXPORT"'));
ck("public_excerpt_only",s.extra_public_log.public_text_without_final_line_endings===hook.log_excerpt.replace(/[\r\n]+$/,"")&&fp(s.extra_public_log.public_text_without_final_line_endings).bytes===2949);
ck("real2950_log_required",s.extra_public_log.expected_bytes===2950&&s.extra_public_log.path==="logs/01_OneEightLow111FiveThirteenNineSuccessor_compile.log"&&hook.source_log_bytes_total===2950);
ck("actual_compile_rc1_matching_log",C.worker.includes('matching[0]["kind"] == "compile"')&&C.worker.includes('matching[0]["returncode"] == 1')&&C.worker.includes('identity[key] == matching[0]["log"][key]')&&C.worker.includes('identity["bytes"] == row["expected_bytes"]'));
ck("raw_log_not_synthesized",C.worker.includes('extra = members[row["path"]]')&&C.worker.includes('extra.decode("utf-8").rstrip("\\r\\n") ==')&&C.worker.includes('"base64": base64.b64encode(extra).decode("ascii")'));
ck("whole_receipt_original",C.worker.includes('original = members["LEAN_VERIFICATION.json"]')&&C.worker.includes('"original_receipt": digest(original)'));
ck("safe_error_redaction",C.worker.includes('"error_type": type(error).__name__')&&C.worker.includes('safe["rate_limit_reset"]')&&!C.worker.includes('"error": str(error)'));
ck("unknown_whole_cost_retained",C.recipe.accounting.original234_whole_wrapper_cost===null&&C.recipe.accounting.original234_compile_leaf_not_whole==="7.527931779"&&C.recipe.accounting.exact_total_seconds===null&&C.recipe.accounting.unknown_remainder==="UNQUANTIFIED");
ck("rate_deferral_retained",C.recipe.rate_limit_observation.reset_unix_seconds===1798560993&&C.recipe.rate_limit_observation.retry_before_reset_allowed===false&&C.recipe.rate_limit_observation.API_availability_asserted===false);
ck("V1_plus_EXTRA_required",C.recipe.output_contract.includes("V1 BEGIN/chunks/hashes/END")&&C.recipe.output_contract.includes("EXTRA")&&C.recipe.output_contract.includes("DONE alone"));
return{schema:"p196-DATA234-current-author-checks-v1",author_not_peer:true,count:rows.length,pass:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,records:rows,failed_records:rows.filter(x=>!x.pass)};
}
