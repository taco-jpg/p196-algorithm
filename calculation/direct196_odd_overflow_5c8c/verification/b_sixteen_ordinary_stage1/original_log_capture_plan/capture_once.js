async function captureOrdinarySixteenOriginalLogOnce(tools,load,store){
 const c=load("JQ:config"),runId=load("JQ:native_run_id"),jobId=load("JQ:native_job_id"),H=(0,eval)("("+load("J:Hfactory")+")")();
 if(c.candidate!=="73dfb2638d73fe40a4856ff88d1a2201e0150b9e"||runId!==52187158780||jobId!==161378120708)throw Error("Original identity changed.");
 if(load("JQ:original_log_capture"))throw Error("An original log request state already exists; inspect saved evidence, never repeat automatically.");
 if(load("JQ:activation_actual_verified")!==true||load("JQ:operations").ref_requests!==1)throw Error("Exact activation readback is missing.");
 const base="https://api.github.com/repos/"+c.repository;
 const responses=await Promise.allSettled([tools.mcp__codex_apps__github_fetch({url:base+"/actions/runs/"+runId}),tools.mcp__codex_apps__github_fetch({url:base+"/actions/runs/"+runId+"/jobs?per_page=100&page=1"}),tools.mcp__codex_apps__github_fetch({url:base+"/actions/runs/"+runId+"/artifacts?per_page=100&page=1"})]);
 const v={};for(let i=0;i<responses.length;i++){const key=["run","jobs","artifacts"][i],x=responses[i];store("JQ:completion:"+key+":response",x);if(x.status!=="fulfilled"||x.value.isError)throw Error("Completion metadata unavailable: "+key);v[key]=JSON.parse(x.value.structuredContent.content);store("JQ:completion:"+key,v[key]);}
 const run=v.run,jobs=v.jobs,job=jobs.jobs.find(x=>x.id===jobId);
 if(run.id!==runId||run.head_sha!==c.candidate||run.head_branch!==c.branch||run.path!==c.workflow||run.event!=="push"||run.run_attempt!==1||run.status!=="completed"||jobs.total_count!==1||jobs.jobs.length!==1||job?.run_id!==runId||job.name!=="verify"||job.status!=="completed"||job.conclusion!==run.conclusion)throw Error("Exact completed producer boundary is not satisfied.");
 if(v.artifacts.total_count!==v.artifacts.artifacts.length)throw Error("Artifact metadata pagination incomplete.");
 store("JQ:original_log_capture",{state:"ORIGINAL_REQUEST_DISPATCHING",run_id:runId,job_id:jobId,attempt:1,requests:1,at:await tools.clock__curr_time({})});
 const reply=await tools.mcp__codex_apps__github_fetch_workflow_job_logs({repo_full_name:c.repository,job_id:jobId});store("JQ:original_log_response",reply);
 if(reply.isError||typeof reply.structuredContent?.content!=="string"){store("JQ:original_log_capture",{state:"ORIGINAL_REQUEST_RETURNED_ERROR_NO_AUTOMATIC_RETRY",run_id:runId,job_id:jobId,requests:1,error:reply.structuredContent});throw Error("Original log request returned an error. No automatic retry.");}
 const body=reply.structuredContent.content;store("JQ:original_log_body",body);
 const pin={bytes:H.bytes(body),sha256:H.sha256(body),git_blob:H.git(body)};store("JQ:original_log_pin",pin);
 store("JQ:original_log_capture",{state:"ORIGINAL_RETURNED_BLOB_PERSIST_DISPATCHING",run_id:runId,job_id:jobId,requests:1,pin});
 const saved=await tools.mcp__codex_apps__github_create_blob({repository_full_name:c.repository,encoding:"utf-8",content:body});store("JQ:original_log_blob_response",saved);
 if(saved.isError||saved.structuredContent?.sha!==pin.git_blob){store("JQ:original_log_capture",{state:"ORIGINAL_RETURNED_BLOB_PERSIST_NEEDS_INSPECTION",run_id:runId,job_id:jobId,requests:1,pin,response:saved.structuredContent});throw Error("Saved raw Git blob requires inspection; original log remains closed.");}
 const state={state:"ORIGINAL_LOG_DURABLE_GIT_BLOB",run_id:runId,job_id:jobId,attempt:1,requests:1,pin,producer_conclusion:run.conclusion,at:await tools.clock__curr_time({})};
 store("JQ:original_log_capture",state);return state;
}