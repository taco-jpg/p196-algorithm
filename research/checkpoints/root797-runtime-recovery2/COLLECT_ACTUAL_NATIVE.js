async function collectActualNative(scope){
const u=eval("("+load("root198_unwrap_code")+")"),head=load("root"+scope+"_native_activation_head");
if(!head)throw Error("No native activation");
let runId=load("root"+scope+"_actual_run_id");
if(!runId){const runs=u(await tools.mcp__codex_apps__github_fetch_commit_workflow_runs({repo_full_name:"taco-jpg/p196-algorithm",commit_sha:head,event:"push"}));store("root"+scope+"_workflow_runs",runs);const matches=runs.workflow_runs.filter(x=>(x.head_sha===undefined||x.head_sha===head)&&x.name===load("root"+scope+"_controller_files")["HOSTED_WORKFLOW.yml.txt"].split("\n")[0].slice("name: ".length));if(matches.length!==1)return{scope,status:"WAITING_UNIQUE_WORKFLOW",runs:runs.workflow_runs.map(x=>({id:x.id,name:x.name,status:x.status}))};runId=matches[0].id;store("root"+scope+"_actual_run_id",runId);}
const jobs=u(await tools.mcp__codex_apps__github_fetch_workflow_run_jobs({repo_full_name:"taco-jpg/p196-algorithm",run_id:runId}));store("root"+scope+"_actual_jobs",jobs);
if(jobs.jobs.length!==1)throw Error("Unexpected job inventory");
const job=jobs.jobs[0];if(job.status!=="completed")return{scope,run_id:runId,job_id:job.id,status:job.status,conclusion:job.conclusion};
store("root"+scope+"_actual_job_id",job.id);
const results=await Promise.allSettled([tools.mcp__codex_apps__github_fetch_workflow_job_logs({repo_full_name:"taco-jpg/p196-algorithm",job_id:job.id}),tools.mcp__codex_apps__github_fetch_workflow_run_artifacts({repo_full_name:"taco-jpg/p196-algorithm",run_id:runId})]);
if(results.some(x=>x.status!=="fulfilled"))throw Error("Actual evidence read incomplete");
const logs=u(results[0].value),artifacts=u(results[1].value),raw=logs.content||logs.logs||logs.text||logs.log;
if(typeof raw!=="string")throw Error("No full original job log");
store("root"+scope+"_actual_job_stdout",raw);store("root"+scope+"_actual_artifacts",artifacts);
const expectedName=new RegExp("-"+runId+"-1$"),rows=artifacts.artifacts.filter(x=>expectedName.test(x.name));if(rows.length!==1)throw Error("Sole original artifact not found");
const art=rows[0],logDigest=raw.match(/SHA256 digest of uploaded artifact zip is ([0-9a-f]{64})/i)?.[1]||raw.match(/sha256:([0-9a-f]{64})/i)?.[1],metadataDigest=(art.digest||"").replace(/^sha256:/,"");
if(!/^[0-9a-f]{64}$/.test(logDigest||metadataDigest))throw Error("No original archive digest");
if(logDigest&&metadataDigest&&logDigest!==metadataDigest)throw Error("Archive digest mismatch");
const expected=load("root"+scope+"_controller_files")["HOSTED_RUNNER.py"].match(/"(PASS_[A-Z0-9_]+CORE)"/)?.[1];
const binding={run_id:runId,job_id:job.id,head,job_conclusion:job.conclusion,artifact_id:art.id,artifact_bytes:art.size_in_bytes??art.size,artifact_sha256:metadataDigest||logDigest,expected_status:expected,run_attempt:1,archive_digest_source:"GITHUB_METADATA_AND_ACTUAL_UPLOAD_LOG_NOT_ROOT_ZIP_DOWNLOAD"};
store("root"+scope+"_native_run_binding",binding);
if(job.conclusion!=="success")return{scope,status:"FAILED_ACTUAL_NATIVE",binding,log_chars:raw.length,excerpt:raw.split("\n").filter(x=>/error:|timed out|FAIL|returncode|LEAF_FAILURE/.test(x)).slice(-12).map(x=>x.slice(0,1000))};
const decoded=eval("("+load("root797_public_transport_decoder_stack_safe_code")+")")(raw);store("root"+scope+"_decoded_native",decoded);
const intake=eval("("+load("root797_direct_native_intake_stack_safe_code")+")")(scope);return{scope,status:"ROOT_ACTUAL_NATIVE_INTAKE_PASS",binding,intake};
}
