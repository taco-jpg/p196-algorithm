function reviewData242(){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),f=load("root242_data_current_files"),d=load("root242_data_exact_delta"),idx=load("root242_data_author_index"),desc=load("root242_data_author_descriptor"),checklist=[];
 const check=(name,pass)=>checklist.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),pinEq=(body,pin)=>["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(body)[k]===pin[k]);
 for(const m of idx.members)check("whole current or direct-origin member:"+m.path,pinEq(f[m.path],m.binding));
 for(const [label,path,base] of [["exporter","DATA_EXPORTER.py","reference/BASELINE_DATA_EXPORTER.py"],["workflow","WORKFLOW.yml.txt","reference/BASELINE_WORKFLOW.yml.txt"]]){
  const part=d[label];let forward=f[base],reverse=f[path];
  check(label+" immutable actual baseline",pinEq(forward,part.before));
  check(label+" exact candidate",pinEq(reverse,part.after));
  for(const op of part.operations){const n=forward.split(op.before).length-1;check(label+" forward unique/count:"+op.label,n===op.occurrences);forward=forward.split(op.before).join(op.after);}
  for(const op of [...part.operations].reverse()){const n=reverse.split(op.after).length-1;check(label+" inverse unique/count:"+op.label,n===op.occurrences);reverse=reverse.split(op.after).join(op.before);}
  check(label+" whole forward including outside bytes",forward===f[path]);check(label+" whole inverse including outside bytes",reverse===f[base]);
 }
 const old=JSON.parse(f["reference/BASELINE_ACTIVATION.TEMPLATE.json"]),now=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),forward=JSON.parse(JSON.stringify(old)),reverse=JSON.parse(JSON.stringify(now));
 for(const op of d.template.operations){const key=op.path.slice(1);check("template exact original field:"+key,op.op==="replace"&&!key.includes("/")&&eq(forward[key],op.before));forward[key]=op.after;}
 for(const op of [...d.template.operations].reverse()){const key=op.path.slice(1);check("template inverse field:"+key,eq(reverse[key],op.after));reverse[key]=op.before;}
 check("template whole forward exact JSON bytes",JSON.stringify(forward,null,2)+"\n"===f["ACTIVATION.TEMPLATE.json"]);
 check("template whole inverse exact JSON bytes",JSON.stringify(reverse,null,2)+"\n"===f["reference/BASELINE_ACTIVATION.TEMPLATE.json"]);
 check("exact seven/four/five declared groups",d.exporter.operations.length===7&&d.workflow.operations.length===4&&d.template.operations.length===5);
 check("actual paired successful baseline activation",eq(JSON.parse(f["reference/BASELINE_EXECUTED_ACTIVATION.json"]),load("rootPairDATA_current_activation")));
 check("actual paired code and workflow reused",f["reference/BASELINE_DATA_EXPORTER.py"]===load("rootPairDATA_current_files")["DATA_EXPORTER.py"]&&f["reference/BASELINE_WORKFLOW.yml.txt"]===load("rootPairDATA_current_files")["WORKFLOW.yml.txt"]);
 check("reviewed public helper exactly unchanged",H.fingerprint(f["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"&&f["PUBLIC_EVIDENCE_EXPORT.py"]===load("rootPairDATA_current_files")["PUBLIC_EVIDENCE_EXPORT.py"]);
 const worker=f["DATA_EXPORTER.py"],literal=worker.slice(worker.indexOf("SPECS = ")+8,worker.indexOf("\nHELPER_SHA256"));
 const specs=eval("("+load("root516_python_data_literal_parser_code")+")")(literal);
 check("actual Python data literal exactly equals disabled specs",eq(specs,now.exact_original_specs)&&eq(Object.keys(specs),["242"]));
 const spec=specs["242"],binding=load("root242_native_run_binding"),leaf=load("root242_actual_failure_leaf"),intake=JSON.parse(f["COLLECTOR_INTAKE_PUBLISHER_SCOPE.json"]);
 for(const k of ["run_id","job_id","head","artifact_id","artifact_bytes","artifact_sha256"])check("actual completed242 identity:"+k,spec[k]===binding[k]);
 check("native failed job and single attempt",binding.job_conclusion==="failure"&&binding.run_attempt===1&&spec.conclusion==="failure"&&spec.diagnostic_only===false);
 check("original native runner bytes and hash",f["reference/ORIGINAL_NATIVE_RUNNER.py"]===load("root242_controller_files")["HOSTED_RUNNER.py"]&&H.fingerprint(f["reference/ORIGINAL_NATIVE_RUNNER.py"]).sha256===spec.runner_sha256);
 check("original native workflow bytes and hash",f["reference/ORIGINAL_NATIVE_WORKFLOW.yml.txt"]===load("root242_controller_files")["HOSTED_WORKFLOW.yml.txt"]&&H.fingerprint(f["reference/ORIGINAL_NATIVE_WORKFLOW.yml.txt"]).sha256===spec.native_workflow_sha256);
 check("actual failure leaf whole exact",eq(JSON.parse(f["reference/ORIGINAL_FAILURE_LEAF.json"]),leaf));
 check("failed raw byte boundary differs explicitly from rendering",spec.extra_public_log.expected_bytes===2386&&spec.extra_public_log.source_log_bytes_read===leaf.source_log_bytes_read&&leaf.source_log_bytes_total===2386&&H.fingerprint(leaf.log_excerpt).bytes===2385&&Array.from(leaf.log_excerpt).length===2361);
 check("exact whole rendered original hook not guessed newline",spec.extra_public_log.known_rendered_hook_prefix===leaf.log_excerpt&&spec.extra_public_log.rendered_prefix_characters===Array.from(leaf.log_excerpt).length&&leaf.excerpt_truncated===false);
 check("exact original target and raw log stage",eq(spec.targets,["OneEightLow111FourLowerFiniteExit"])&&spec.extra_public_log.path==="logs/01_OneEightLow111FourLowerFiniteExit_compile.log"&&spec.extra_public_log.expected_kind==="compile"&&spec.extra_public_log.expected_returncode===leaf.returncode);
 check("scope-only collector exact original and marker prefixes",eq(intake.expected_original,spec)&&intake.scope==="242"&&intake.parse_prefixes.binding==="P196_DATA242_BOUND "&&intake.parse_prefixes.done==="P196_DATA242_DONE "&&intake.extra_count===1&&intake.extra_bytes===2386);
 check("scope-only intake no authority to reconstruct or charge",intake.original_raw_log_hash===null&&intake.original_raw_log_must_not_be_reconstructed===true&&intake.original_whole_cost===null&&intake.publisher_ref_action===null&&intake.component_admission===false&&intake.object_transport===false);
 check("scope-only intake full lossless receipt required",intake.require_complete_successful_receipt_v1===true&&intake.reject_failed_or_done_only===true&&intake.preserve_original_raw_receipt_integer_literals===true&&intake.receipt_reserialization_as_number_forbidden===true&&intake.require_full_archive_identity===true&&intake.require_full_original_stage_log_identity===true);
 check("template remains entirely disabled with fresh null authority",now.enabled===false&&now.activation_id===null&&now.approved_preparation_commit===null&&now.current_data_review_pin===null&&now.task===null&&now.approved_task_id===null&&now.deduplication===null&&now.current_root_ledger_observation===null&&now.native_runs===0&&now.provider_runs===0&&now.git_writes===0);
 check("no activation file in own packet",!Object.keys(f).includes("ACTIVATION.json")&&idx.current_activation_file_present===false);
 check("read-only workflow permissions and single scope",f["WORKFLOW.yml.txt"].includes("permissions:\n  contents: read\n  actions: read")&&f["WORKFLOW.yml.txt"].includes('scope: ["242"]')&&!f["WORKFLOW.yml.txt"].includes("write"));
 check("workflow pins exact worker helper and required current review",now.approved_controller_sha256===H.fingerprint(worker).sha256&&now.approved_workflow_sha256===H.fingerprint(f["WORKFLOW.yml.txt"]).sha256&&now.approved_helper_sha256===H.fingerprint(f["PUBLIC_EVIDENCE_EXPORT.py"]).sha256&&f["WORKFLOW.yml.txt"].includes('/CURRENT_DATA_REVIEW.json'));
 check("author self-review not credited",desc.independent_peer===null&&desc.current_activation_file===false&&desc.enabled===false);
 store("root242_data_root_checks",checklist);store("root242_data_exact_specs",specs);
 const failed=checklist.filter(x=>!x.pass);if(failed.length)throw Error("Root current DATA242: "+failed.map(x=>x.name).join("; "));
 return {checks:checklist.length,passed:checklist.length,groups:{exporter:7,workflow:4,template:5},native_executions:0,artifact_downloads:0,old_suite_reruns:0};
}
