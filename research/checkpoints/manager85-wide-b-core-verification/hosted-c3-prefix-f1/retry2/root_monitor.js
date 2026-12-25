async function runHostedPrefix83Retry2(tools,load,store,notify) {
 const repo="taco-jpg/p196-algorithm",branch="research/manager85-isolated-data-recovery";
 const base="research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/";
 const G1="p196-c3-prefix-three-terminals-native-2-9-r181",R88="p196-r88-empty-marker-one-joint-and-actual-native-2-2",MG="p196-manager85-current-ownership-verification-receipt-audit";
 const session=load("manager_join").session;
 const H=Function(load("manager85_cloud_integrity_library_source")+";return hashLibrary();")();
 const canon=Function(load("manager85_canonical_json_source")+";return canonical;")();
 const {validatePrefix83HostedReadiness:validate,prefix83ReadinessConstants:constants,prefix83LiveScopeBinding:liveScopeBinding}=Function(load("manager181_prefix83_readiness_validator_corrected_source")+";return {validatePrefix83HostedReadiness,prefix83ReadinessConstants,prefix83LiveScopeBinding};")();
 const hash=s=>H.sha256(H.utf8(s));
 const sleep=ms=>new Promise(r=>setTimeout(r,ms));
 function require(ok,msg){if(!ok)throw Error(msg);}
 function sc(r){require(r&&!r.isError,"Tool reported an error");return r.structuredContent;}
 function doc(r){const s=sc(r);require(typeof s.content==="string","Missing complete fetched body");return JSON.parse(s.content);}
 function evidence(key,v){store("manager181_hosted_prefix83_f1_attempt2_"+key,v);return v;}
 const traces=[];let lastNotice=0;
 function progress(stage,extra={}){const p={stage,observed_at:new Date().toISOString(),...extra};traces.push(p);evidence("progress",traces);if(Date.now()-lastNotice>20000||stage==="GRANT_DELIVERED"){notify(p);lastNotice=Date.now();}}
 try {


 const candidate=load("manager181_prefix83_retry2_candidate"),attempt=2,commit=candidate?.commit_sha;
 const manifest=load("manager181_prefix83_manifest_candidate");
 require(candidate?.transport_review_passed===true&&candidate.native_task_id===G1&&candidate.native_fence===1&&candidate.native_allocation_event===7723,"Exact reviewed prefix83 candidate required");
 require(/^[0-9a-f]{40}$/.test(commit)&&/^[0-9a-f]{40}$/.test(candidate.parent_sha)
   &&/^[0-9a-f]{64}$/.test(candidate.bridge_sha256)&&/^[0-9a-f]{64}$/.test(candidate.workflow_sha256)
   &&candidate.job_name==="recover-data"&&candidate.preflight_step_name==="Run prefix83 DATA guards and stage the Boolean-only active copy"
   &&Number.isInteger(candidate.inspected_through_cursor)&&candidate.inspected_through_cursor>=7723,
   "Concrete reviewed source and exact hosted observation fields required");
 require(hash(canon(manifest))==="1e661883f854356c0b58f03b68729aeaf0a0b2762c57546fd0ef2f9b57b9aef3"
   &&manifest.activation_enabled===false&&manifest.accepted_input_count===83
   &&manifest.execution_authority.native_task_id===G1&&manifest.execution_authority.native_fence===1
   &&manifest.execution_authority.native_owner_agent_number===181&&manifest.execution_authority.executor_agent_number===181
   &&manifest.execution_authority.native_allocation_event===7723
   &&manifest.execution_authority.current_scope_event===null&&manifest.execution_authority.priority_order_event===null
   &&candidate.current_scope_event===null&&candidate.priority_order_event===null
   &&manifest.native_scope_sha256==="92be73eeda74af862a794706e4ccd00757a931643fe40da5fea3ad04f0068aac"
   &&candidate.native_scope_sha256===manifest.native_scope_sha256,"Exact inactive source allocation and still-unbound live scope required");
 const completion=load("manager181_prefix83_uniform_finish_result"),completed=completion?.structuredContent?.task;
 require(completed?.taskId==="p196-c4-uniform-v2-native-2-6-r85"&&completed.agentNumber===181&&completed.fence===3
   &&completed.status==="completed"&&completed.resultEventId===7661,"Actual accepted Uniform task completion missing");
 const prior=manifest.predecessor;
 require(prior.start_event.seq===7641&&prior.release_event.seq===7652&&prior.checked_acceptance_event.seq===7661
   &&prior.checked_acceptance_event.actor==="agent:181"&&prior.checked_acceptance_event.kind==="result"
   &&prior.checked_acceptance_event.payload.verification.status==="checked"
   &&prior.terminal_metadata_sha256==="3bfa6f065930a25ab9147f31a040efcbe807671ab5635f6b726ddee08107f547"
   &&candidate.predecessor_release_event===7652&&candidate.predecessor_handoff_sha256===prior.terminal_metadata_sha256,
   "Exact completed Uniform acceptance and original cleanup release required");
 const K=constants(commit,manifest,H,canon);
 const terminal=load("manager181_prefix83_attempt1_terminal_review");
 require(candidate.failed_run_id===51808970941&&candidate.failed_job_id===160169291561&&candidate.failed_attempt===1
   &&commit==="769553cac1961429f14374a7a10ed4fa36114dfc"
   &&terminal?.status==="PASS_ORIGINAL_PREFIX83_ATTEMPT1_NO_GRANT_NO_NATIVE"
   &&terminal.run_id===candidate.failed_run_id&&terminal.job_id===candidate.failed_job_id&&terminal.run_attempt===1
   &&terminal.source_commit===commit&&terminal.native_calls===0&&terminal.final_grant_event===null
   &&terminal.original_artifact_verified===true&&terminal.original_bridge_exit_observed===true
   &&hash(canon(terminal))===candidate.failed_terminal_review_sha256,
   "Complete original attempt1 pre-native failure evidence required");
 require(candidate.corrected_validator_review_passed===true
   &&hash(load("manager181_prefix83_readiness_validator_corrected_source"))===candidate.corrected_validator_sha256
   &&hash(load("manager181_prefix83_retry2_monitor_body"))===candidate.retry_monitor_sha256
   &&/^[0-9a-f]{64}$/.test(candidate.corrective_independent_review_sha256),
   "Exact independently reviewed validator correction and retry monitor required");
 require(!load("manager181_hosted_prefix83_f1_attempt2_activation_requested"),"Attempt2 already requested; inspect original provider state");
 const oldRun=doc(evidence("failed_attempt1_run",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+candidate.failed_run_id})));
 require(oldRun.id===candidate.failed_run_id&&oldRun.run_attempt===1&&oldRun.head_sha===commit&&oldRun.head_branch===branch
   &&oldRun.path===".github/workflows/manager85-isolated-data-recovery.yml"&&oldRun.event==="push"
   &&oldRun.status==="completed"&&oldRun.conclusion==="failure","Actual original failed run changed or already retried");
 const oldJobs=doc(evidence("failed_attempt1_jobs",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+candidate.failed_run_id+"/attempts/1/jobs"})));
 require(oldJobs.jobs.length===1&&oldJobs.jobs[0].id===candidate.failed_job_id&&oldJobs.jobs[0].run_id===candidate.failed_run_id
   &&oldJobs.jobs[0].head_sha===commit&&oldJobs.jobs[0].name==="recover-data"
   &&oldJobs.jobs[0].status==="completed"&&oldJobs.jobs[0].conclusion==="failure","Exact sole failed original job required");
 evidence("activation_requested",true);
 const rerun=evidence("activation_result",await tools.mcp__codex_apps__github_rerun_workflow_job({repo_full_name:repo,job_id:candidate.failed_job_id}));
 require(sc(rerun).success===true,"Actual single-job retry request did not succeed");
 progress("PREFIX83_ORIGINAL_FAILED_JOB_RETRY_REQUESTED",{commit,run_id:candidate.failed_run_id,failed_job_id:candidate.failed_job_id,attempt});
 let run,job,rid=candidate.failed_run_id,observedAttempt2=false;
 for(let n=0;n<100;n++){
  const observed=doc(evidence("run_discovery",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid})));
  require(observed.id===rid&&observed.head_sha===commit&&observed.head_branch===branch
    &&observed.path===".github/workflows/manager85-isolated-data-recovery.yml"&&observed.event==="push"
    &&[1,2].includes(observed.run_attempt),"Original source/run identity changed during retry discovery");
  if(observed.run_attempt===2){run=observed;observedAttempt2=true;break;}
  await sleep(2000);
 }
 require(observedAttempt2,"Actual attempt2 not observed in bounded discovery; never repeat request blindly");
 evidence("actual_run_id",rid);
 const expected={...candidate,run_id:rid,run_attempt:attempt,source_commit:commit};
 evidence("expected",expected);


 let preflightPassed=false;
 for(let n=0;n<180;n++){
  const current=doc(evidence("actual_run",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid})));
  require(current.head_sha===commit&&current.run_attempt===attempt,"Prefix83 run source or attempt changed");
  run=current;
  const jobs=doc(evidence("actual_jobs",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid+"/attempts/"+attempt+"/jobs"})));
  require(jobs.total_count===jobs.jobs.length&&jobs.jobs.length<=1,"Unexpected prefix83 jobs");
  job=jobs.jobs.find(x=>x.name===candidate.job_name);
  if(job){
   require(job.run_id===rid&&job.head_sha===commit&&job.id!==candidate.failed_job_id,"Wrong fresh attempt2 prefix83 job identity");
   evidence("actual_job_id",job.id);
   const ps=job.steps?.find(x=>x.name===candidate.preflight_step_name);
   if(ps?.status==="completed"&&ps.conclusion==="success"){preflightPassed=true;break;}
   require(job.status!=="completed"&&!(ps?.status==="completed"),"Prefix83 ended before successful preflight");
  }else require(run.status!=="completed","Prefix83 run completed without its expected job");
  progress("WAITING_ACTUAL_PREFIX83_PREFLIGHT",{run_id:rid,job_id:job?.id,current_steps:job?.steps?.filter(x=>x.status==="in_progress").map(x=>({number:x.number,name:x.name}))});
  await sleep(2000);
 }
 require(preflightPassed,"Actual prefix83 preflight not completed in bounded wait");
 const gr=evidence("prefix83_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:G1,fence:1}));
 const rr=evidence("r88_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:R88,fence:5}));
 require(sc(gr).task.taskId===G1&&sc(gr).task.agentNumber===181&&sc(gr).task.fence===1&&sc(gr).task.status==="active","Prefix83 current claim mismatch");
 require(sc(rr).task.taskId===R88&&sc(rr).task.agentNumber===181&&sc(rr).task.fence===5&&sc(rr).task.status==="active","Parked R88 current claim mismatch");
 const mr=evidence("management_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:MG,fence:9}));
 require(sc(mr).task.taskId===MG&&sc(mr).task.agentNumber===181&&sc(mr).task.fence===9&&sc(mr).task.status==="active","Current management claim mismatch");
 store("manager181_prefix83_native_claim_current",gr);store("manager181_prefix83_parked_r88_claim_current",rr);store("manager181_prefix83_management_claim_current",mr);
 const sync1=evidence("fresh_scope_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:candidate.inspected_through_cursor,limit:100}));
 require(!sc(sync1).hasMore,"Fresh scope sync was not completely read");


 const actualDataRun={repository:repo,branch,commit,run_id:String(rid),run_attempt:String(attempt)};
 const liveBinding=liveScopeBinding(manifest,K,actualDataRun),liveBindingBody=canon(liveBinding),liveBindingSHA=hash(liveBindingBody);
 evidence("actual_live_scope_binding",{binding:liveBinding,body:liveBindingBody,sha256:liveBindingSHA});
 const decision=evidence("scope_decision",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager181-hosted-prefix83-"+rid+"-a"+attempt+"-current-scope",kind:"message",target:"all",replyTo:candidate.native_allocation_event,
  subject:"181: actual prefix83 preflight passed; genuine current scope and priority",
  text:"Actual prefix83 run "+rid+" / attempt "+attempt+" / job "+job.id+" / source "+commit+" completed unchanged DATA95 recovery, exact77+6 host admission and inactive prefix83 preparation/guards. Root181 holds prefix83 fence1, management fence9 and parked R88 fence5. Under ROOT181_PREFIX83_AFTER_ACCEPTED_UNIFORM_ONLY, select only "+G1+"; overlapping new allocations=[]. Original Uniform is independently accepted by7661, completed, and released by7652. Scope83 accepted inputs,2 new modules,9 full endpoints,54 explicit audit arguments,max6 native stages; no old source/object rebuild or replay. Fixed source allocation "+candidate.native_allocation_event+" and scope "+candidate.native_scope_sha256+" remain exact. This one genuine current181 message establishes both current_scope and priority_order for manager181-c3-prefix83-live-scope-and-priority-v1. Exact live binding SHA256 "+liveBindingSHA+". Complete live binding: "+liveBindingBody+". This scoped decision makes no global roster or old-host cleanup claim; historical6851 remains UNKNOWN. It does not grant native execution. Exact final grant still requires actual readiness and executable-guard review.",
  verification:{status:"unverified",log:"Fresh actual prefix83 task, scope and priority only; no native grant or new proof acceptance."}}));
 const scopeEvent=sc(decision).event;
 require(scopeEvent.actor==="agent:181"&&scopeEvent.sender?.kind==="agent"&&scopeEvent.sender.number===181
   &&scopeEvent.kind==="message"&&Number.isInteger(scopeEvent.seq)&&scopeEvent.seq>7723
   &&typeof scopeEvent.payload?.text==="string"&&scopeEvent.payload.text.includes(liveBindingSHA)
   &&scopeEvent.payload.text.includes("manager181-c3-prefix83-live-scope-and-priority-v1"),"Genuine later scope/priority message does not bind this actual run");
 const sync2=evidence("post_decision_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:sc(sync1).cursor,limit:100}));
 require(!sc(sync2).hasMore&&sc(sync2).cursor>=sc(decision).event.seq,"Actual current decision not covered by service cursor");
 const time=evidence("coordination_clock",await tools.clock__curr_time({}));
 const observed=Date.parse(time.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 require(Number.isFinite(observed),"Actual clock unavailable");
 const observation={schema:"manager181-actual-hosted-prefix83-public-scope-observation-v1",actual_run:run,actual_job:job,prefix83_renewal:sc(gr),r88_renewal:sc(rr),management_renewal:sc(mr),uniform_completion:completion,live_scope_binding:liveBinding,live_scope_sha256:liveBindingSHA,fresh_sync:sc(sync1),decision:scopeEvent,post_decision_sync:sc(sync2),clock:time};
 const obsBody=canon(observation);evidence("scope_observation_body",obsBody);
 function taskClaim(raw){const t=sc(raw).task,task={};for(const k of ["taskId","agentNumber","fence","status","expiresAt","updatedAt"])task[k]=t[k];return {task,source_record_sha256:hash(canon(sc(raw)))};}
 const seed={schema:"manager181-hosted-prefix83-public-coordination-v1",actual_hosted_run:{repository:repo,run_id:String(rid),run_attempt:String(attempt),head_sha:commit,ref:"refs/heads/"+branch},task_claim:taskClaim(gr),same_owner_coordination:{scope:"ROOT181_PREFIX83_AFTER_ACCEPTED_UNIFORM_ONLY",observed_at_unix_seconds:observed,inspected_through_cursor:sc(sync2).cursor,next_task_id:G1,overlapping_allocations:[],latest_coordination_event:scopeEvent,current_scope_event:scopeEvent,priority_order_event:scopeEvent,predecessor_release_event:candidate.predecessor_release_event,predecessor_handoff_sha256:candidate.predecessor_handoff_sha256,historical6851_outcome:"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY",old_host_cleanup_claimed:false,exhaustive_global_roster_claimed:false,source_record_sha256:hash(obsBody)}};
 const seedBody=canon(seed);evidence("coordination_body",seedBody);
 const cp=evidence("coordination_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"coordination/"+rid+"-"+attempt+".json",message:"Record fresh actual prefix83 coordination "+rid+"/"+attempt,content:seedBody}));
 require(!!sc(cp).commit_sha,"Actual coordination commit missing");
 progress("FRESH_PREFIX83_COORDINATION_DELIVERED",{run_id:rid,job_id:job.id,event:sc(decision).event.seq,commit:sc(cp).commit_sha});

 const readyPath=base+"readiness/"+rid+"-"+attempt+".json";
 let rawReady=null;
 for(let n=0;n<60;n++){
  const fetch=evidence("latest_readiness_fetch",await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:readyPath,ref:branch,encoding:"utf-8"}));
  if(!fetch.isError&&typeof fetch.structuredContent?.content==="string"&&fetch.structuredContent.content.length>0){rawReady=fetch.structuredContent.content;break;}
  if(!fetch.isError||!JSON.stringify(fetch).includes("404")){
   const fallback=evidence("readiness_raw_fallback",await tools.mcp__codex_apps__github_fetch({url:"https://raw.githubusercontent.com/"+repo+"/"+branch+"/"+readyPath}));
   if(!fallback.isError&&typeof fallback.structuredContent?.content==="string"&&fallback.structuredContent.content.length>0){rawReady=fallback.structuredContent.content;break;}
  }
  if(n%3===0){const jr=evidence("latest_actual_jobs",await tools.mcp__codex_apps__github_fetch_workflow_run_jobs({repo_full_name:repo,run_id:rid}));const j=sc(jr).jobs.find(x=>x.id===job.id);require(j&&j.status!=="completed","Job ended before actual readiness publication");}
  await sleep(1000);
 }
 require(rawReady,"No actual readiness obtained within bounded wait");
 evidence("actual_readiness_body",rawReady);
 const ready=JSON.parse(rawReady);evidence("actual_readiness",ready);
 const t2=evidence("readiness_validation_clock",await tools.clock__curr_time({}));
 const now=Date.parse(t2.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 const checked=validate(rawReady,expected,seedBody,manifest,K,load("manager85_original_input_recovery_contract"),load("manager85_runtime_materialization_contract_parsed"),H,canon,now);
 evidence("root_readiness_validation",checked);
 require(checked.status==="PASS_ACTUAL_PREFIX83_READINESS_METADATA_NO_NEW_PROOF","Root readiness did not pass");

 require(hash(checked.independent_executable_review_body)===checked.independent_executable_review_sha256&&canon(checked.independent_executable_review)===checked.independent_executable_review_body,"Actual executable review body mismatch");
 const template={...ready.final_grant_binding_template,independent_review_sha256:checked.independent_executable_review_sha256};
 require(canon(template)===canon(checked.final_grant_binding)&&hash(canon(template))===checked.final_grant_binding_sha256,"Resolved grant binding changed more than its sole review slot");
 evidence("actual_executable_review_body",checked.independent_executable_review_body);
 evidence("actual_resolved_final_binding",checked.final_grant_binding);


 const grantEvent=evidence("actual_final_grant_event",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager181-hosted-prefix83-"+rid+"-a"+attempt+"-final-grant-"+ready.public_readiness_nonce,kind:"message",target:"all",replyTo:sc(decision).event.seq,
  subject:"181: exact fresh prefix83 two-module nine-endpoint final grant",
  text:"Root181 grants the exact reviewed prefix83 scope for actual run "+rid+" / attempt "+attempt+" / job "+job.id+" / attempt_id "+ready.attempt_id+". Resolved final_grant_binding SHA256 "+checked.final_grant_binding_sha256+". Actual readiness SHA256 "+checked.readiness_sha256+"; census SHA256 "+ready.fresh_census_sha256+"; independent actual executable-review SHA256 "+checked.independent_executable_review_sha256+". Root validated "+checked.check_count+" exact readiness/DATA/guard/source/input/binding checks. Controller "+ready.controller_sha256+"; active manifest "+ready.active_manifest_sha256+"; reviewed inactive manifest "+ready.reviewed_inactive_manifest_sha256+". Source allocation7723 remains exact; current scope and priority are the genuine event "+scopeEvent.seq+" with live binding SHA256 "+liveBindingSHA+". Scope83 accepted inputs,2 new modules,9 full endpoints,54 explicit audit arguments,max6 new stages. Reuse exactly77 selected original95 rows and6 original delta pairs without rebuild/replay. Execute only the two fixed prefix-exclusion target compilations, SAME-object official replays and complete imported type/axiom audits. Original1CPU/8GiB/1190s-per-module/5s-cleanup limits remain. Only this actual fresh run, census, nonce and33-field binding are granted; R88 receives no concurrent new allocation. Historical6851 remains UNKNOWN. No new prefix83 acceptance or original196 resolution is claimed.",
  verification:{status:"unverified",log:"Fresh exact execution authorization after independent actual readiness/executable-guard review; native results pending."}}));
 const delivery={schema:"manager181-hosted-prefix83-public-grant-delivery-v1",actual_hosted_run:ready.actual_hosted_run,attempt_id:ready.attempt_id,public_readiness_nonce:ready.public_readiness_nonce,readiness_sha256:checked.readiness_sha256,fresh_census_sha256:ready.fresh_census_sha256,executable_review:{body:checked.independent_executable_review_body,bytes:H.utf8(checked.independent_executable_review_body).length,sha256:checked.independent_executable_review_sha256},grant:{schema:"manager181-c3-prefix-exclusion-exact2-9-final-grant-v1",binding:checked.final_grant_binding,binding_sha256:checked.final_grant_binding_sha256,event:sc(grantEvent).event}};
 const grantBody=canon(delivery);evidence("actual_grant_delivery_body",grantBody);
 const gp=evidence("grant_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"grants/"+rid+"-"+attempt+".json",message:"Deliver exact fresh prefix83 grant "+rid+"/"+attempt,content:grantBody}));
 require(!!sc(gp).commit_sha,"Actual prefix83 grant commit missing");
 progress("GRANT_DELIVERED",{run_id:rid,run_attempt:attempt,job_id:job.id,event:sc(grantEvent).event.seq,commit:sc(gp).commit_sha,root_checks:checked.check_count});
 const rb=evidence("actual_grant_literal_readback",await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:base+"grants/"+rid+"-"+attempt+".json",ref:sc(gp).commit_sha,encoding:"utf-8"}));
 require(sc(rb).content===grantBody,"Actual complete prefix83 grant readback differs");evidence("actual_grant_literal_readback_verified",true);
 return {status:"FRESH_FINAL_GRANT_DELIVERED_NATIVE_RESULT_PENDING",run_id:rid,run_attempt:attempt,job_id:job.id,grant_event:sc(grantEvent).event.seq,readiness_sha256:checked.readiness_sha256,grant_sha256:hash(grantBody),new_accepted_endpoints:0};
 } catch(error) {
 const result={status:"PREFIX83_MONITOR_STOPPED_AT_ACTUAL_FAILURE_BOUNDARY",error_type:error?.name||"Error",message:String(error?.message||error).slice(0,1500),observed_at:new Date().toISOString(),new_accepted_endpoints:0};
 evidence("monitor_failure",result);notify(result);return result;
 }
}
