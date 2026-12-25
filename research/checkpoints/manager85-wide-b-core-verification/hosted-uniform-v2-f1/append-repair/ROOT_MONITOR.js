async function runHostedUniform(tools,load,store,notify) {
 const repo="taco-jpg/p196-algorithm",branch="research/manager85-isolated-data-recovery";
 const base="research/checkpoints/manager85-wide-b-core-verification/hosted-uniform-v2-f1/";
 const G1="p196-c4-uniform-v2-native-2-6-r85",R88="p196-r88-empty-marker-one-joint-and-actual-native-2-2";
 const session=load("manager_join").session;
 const H=Function(load("manager85_cloud_integrity_library_source")+";return hashLibrary();")();
 const canon=Function(load("manager85_canonical_json_source")+";return canonical;")();
 const {validateUniformHostedReadiness:validate,uniformReadinessConstants:constants}=Function(load("manager85_uniform_readiness_validator_source")+";return {validateUniformHostedReadiness,uniformReadinessConstants};")();
 const hash=s=>H.sha256(H.utf8(s));
 const sleep=ms=>new Promise(r=>setTimeout(r,ms));
 function require(ok,msg){if(!ok)throw Error(msg);}
 function sc(r){require(r&&!r.isError,"Tool reported an error");return r.structuredContent;}
 function doc(r){const s=sc(r);require(typeof s.content==="string","Missing complete fetched body");return JSON.parse(s.content);}
 function evidence(key,v){store("manager181_hosted_uniform_successor3_"+key,v);return v;}
 const traces=[];let lastNotice=0;
 function progress(stage,extra={}){const p={stage,observed_at:new Date().toISOString(),...extra};traces.push(p);evidence("progress",traces);if(Date.now()-lastNotice>20000||stage==="GRANT_DELIVERED"){notify(p);lastNotice=Date.now();}}
 try {


 const candidate=load("manager85_uniform_activation_candidate"),attempt=1,commit=candidate.commit_sha;
 require(candidate.transport_review_passed===true&&candidate.native_task_id===G1&&candidate.native_fence===3&&candidate.native_allocation_event===7547,"Exact reviewed Uniform candidate required");
 require(load("manager85_g1_actual_finish_result")?.structuredContent?.task?.resultEventId===7212,"Actual accepted G1 task completion missing");
 const prior=load("manager181_f3_original_terminal_verified");
 require(prior?.run_id===51790601250&&prior.source_commit==="7aa894a641fbeb5dceacbc6206b1fbe051ed9c0c"&&prior.original_controller_receipt_verified===true&&prior.cleanup_verified===true&&prior.terminal_release_event>7503,"Original failed Uniform terminal/cleanup evidence is required before corrected activation");
 require(!load("manager181_hosted_uniform_successor3_activation_requested"),"This Uniform activation was already requested; inspect actual state");
 const ref=doc(evidence("pre_activation_ref",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/ref/heads/"+branch})));
 require(ref.object.sha===candidate.parent_sha,"Uniform branch parent changed");
 evidence("activation_requested",true);
 const moved=evidence("activation_result",await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:branch,sha:commit,expected_sha:candidate.parent_sha,force:false}));
 require(sc(moved).success===true,"Uniform source activation did not succeed");
 progress("UNIFORM_SOURCE_ACTIVATED",{commit});
 let run,job,rid;
 for(let n=0;n<100;n++){
  const list=doc(evidence("run_discovery",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs?head_sha="+commit+"&event=push&per_page=20"})));
  const hits=list.workflow_runs.filter(r=>r.head_sha===commit&&r.path===".github/workflows/manager85-isolated-data-recovery.yml"&&r.event==="push");
  require(hits.length<=1,"More than one source-matching Uniform run");
  if(hits.length===1){run=hits[0];rid=run.id;require(run.run_attempt===attempt,"Unexpected Uniform attempt");break;}
  await sleep(2000);
 }
 require(rid,"No actual Uniform run observed in bounded discovery");
 evidence("actual_run_id",rid);
 const expected={...candidate,run_id:rid,run_attempt:attempt,source_commit:commit};
 evidence("expected",expected);


 let preflightPassed=false;
 for(let n=0;n<180;n++){
  const current=doc(evidence("actual_run",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid})));
  require(current.head_sha===commit&&current.run_attempt===attempt,"Uniform run source or attempt changed");
  run=current;
  const jobs=doc(evidence("actual_jobs",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid+"/attempts/"+attempt+"/jobs"})));
  require(jobs.total_count===jobs.jobs.length&&jobs.jobs.length<=1,"Unexpected Uniform jobs");
  job=jobs.jobs.find(x=>x.name===candidate.job_name);
  if(job){
   require(job.run_id===rid&&job.head_sha===commit,"Wrong original Uniform job identity");
   evidence("actual_job_id",job.id);
   const ps=job.steps?.find(x=>x.name===candidate.preflight_step_name);
   if(ps?.status==="completed"&&ps.conclusion==="success"){preflightPassed=true;break;}
   require(job.status!=="completed"&&!(ps?.status==="completed"),"Uniform ended before successful preflight");
  }else require(run.status!=="completed","Uniform run completed without its expected job");
  progress("WAITING_ACTUAL_UNIFORM_PREFLIGHT",{run_id:rid,job_id:job?.id,current_steps:job?.steps?.filter(x=>x.status==="in_progress").map(x=>({number:x.number,name:x.name}))});
  await sleep(2000);
 }
 require(preflightPassed,"Actual Uniform preflight not completed in bounded wait");
 const gr=evidence("uniform_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:G1,fence:3}));
 const rr=evidence("r88_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:R88,fence:5}));
 require(sc(gr).task.agentNumber===181&&sc(gr).task.fence===3&&sc(gr).task.status==="active","Uniform current claim mismatch");
 require(sc(rr).task.agentNumber===181&&sc(rr).task.fence===5&&sc(rr).task.status==="active","Parked R88 current claim mismatch");
 store("manager85_uniform_native_claim_current",gr);store("manager85_r88_current_native_claim",rr);
 const sync1=evidence("fresh_scope_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:candidate.inspected_through_cursor,limit:100}));
 require(!sc(sync1).hasMore,"Fresh scope sync was not completely read");


 const decision=evidence("scope_decision",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager181-hosted-uniform-"+rid+"-a"+attempt+"-current-scope",kind:"message",target:"all",replyTo:candidate.native_allocation_event,
  subject:"181: actual Uniform preflight passed; fresh scoped execution decision",
  text:"Actual Uniform run "+rid+" / attempt "+attempt+" / job "+job.id+" / source "+commit+" completed DATA recovery 和 inactive preparation/guards. Root181 holds Uniform fence3 和 parked R88 fence5. Under ROOT181_UNIFORM_AFTER_ACCEPTED_G1_ONLY, select only "+G1+"; overlapping new allocations=[]. Original G1 is independently accepted by7212 和 released by7168. Scope97 accepted inputs,2 new modules,6 endpoints,max6 native stages; no old source/object rebuild or replay. Bound allocation "+candidate.native_allocation_event+" and scope "+candidate.native_scope_sha256+" remain exact. This scoped decision makes no global roster or old-host cleanup claim; historical6851 remains UNKNOWN. Exact final grant still requires actual readiness and executable-guard review.",
  verification:{status:"unverified",log:"Fresh actual task and scope decision only; no new Uniform proof acceptance."}}));
 const sync2=evidence("post_decision_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:sc(sync1).cursor,limit:100}));
 require(!sc(sync2).hasMore&&sc(sync2).cursor>=sc(decision).event.seq,"Actual current decision not covered by service cursor");
 const time=evidence("coordination_clock",await tools.clock__curr_time({}));
 const observed=Date.parse(time.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 require(Number.isFinite(observed),"Actual clock unavailable");
 const observation={schema:"manager85-actual-hosted-uniform-public-scope-observation-v1",actual_run:run,actual_job:job,uniform_renewal:sc(gr),r88_renewal:sc(rr),g1_completion:load("manager85_g1_actual_finish_result"),fresh_sync:sc(sync1),decision:sc(decision).event,post_decision_sync:sc(sync2),clock:time};
 const obsBody=canon(observation);evidence("scope_observation_body",obsBody);
 function taskClaim(raw){const t=sc(raw).task,task={};for(const k of ["taskId","agentNumber","fence","status","expiresAt","updatedAt"])task[k]=t[k];return {task,source_record_sha256:hash(canon(sc(raw)))};}
 const seed={schema:"manager85-hosted-uniform-public-coordination-v1",actual_hosted_run:{repository:repo,run_id:String(rid),run_attempt:String(attempt),head_sha:commit,ref:"refs/heads/"+branch},task_claim:taskClaim(gr),same_owner_coordination:{scope:"ROOT181_UNIFORM_AFTER_ACCEPTED_G1_ONLY",observed_at_unix_seconds:observed,inspected_through_cursor:sc(sync2).cursor,next_task_id:G1,overlapping_allocations:[],latest_coordination_event:sc(decision).event,predecessor_release_event:candidate.predecessor_release_event,predecessor_handoff_sha256:candidate.predecessor_handoff_sha256,historical6851_outcome:"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY",old_host_cleanup_claimed:false,exhaustive_global_roster_claimed:false,source_record_sha256:hash(obsBody)}};
 const seedBody=canon(seed);evidence("coordination_body",seedBody);
 const cp=evidence("coordination_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"coordination/"+rid+"-"+attempt+".json",message:"Record fresh actual Uniform coordination "+rid+"/"+attempt,content:seedBody}));
 require(!!sc(cp).commit_sha,"Actual coordination commit missing");
 progress("FRESH_UNIFORM_COORDINATION_DELIVERED",{run_id:rid,job_id:job.id,event:sc(decision).event.seq,commit:sc(cp).commit_sha});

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
 const checked=validate(rawReady,expected,seedBody,load("manager85_uniform_manifest_candidate"),constants(commit,load("manager85_uniform_manifest_candidate"),H,canon),load("manager85_original_input_recovery_contract"),load("manager85_runtime_materialization_contract_parsed"),H,canon,now);
 evidence("root_readiness_validation",checked);
 require(checked.status==="PASS_ACTUAL_UNIFORM_READINESS_METADATA_NO_NEW_PROOF","Root readiness did not pass");

 require(hash(checked.independent_executable_review_body)===checked.independent_executable_review_sha256&&canon(checked.independent_executable_review)===checked.independent_executable_review_body,"Actual executable review body mismatch");
 const template={...ready.final_grant_binding_template,independent_review_sha256:checked.independent_executable_review_sha256};
 require(canon(template)===canon(checked.final_grant_binding)&&hash(canon(template))===checked.final_grant_binding_sha256,"Resolved grant binding changed more than its sole review slot");
 evidence("actual_executable_review_body",checked.independent_executable_review_body);
 evidence("actual_resolved_final_binding",checked.final_grant_binding);


 const grantEvent=evidence("actual_final_grant_event",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager181-hosted-uniform-"+rid+"-a"+attempt+"-final-grant-"+ready.public_readiness_nonce,kind:"message",target:"all",replyTo:sc(decision).event.seq,
  subject:"181: exact fresh Uniform two-module six-endpoint final grant",
  text:"Root181 grants the exact reviewed Uniform scope for actual run "+rid+" / attempt "+attempt+" / job "+job.id+" / attempt_id "+ready.attempt_id+". Resolved final_grant_binding SHA256 "+checked.final_grant_binding_sha256+". Actual readiness SHA256 "+checked.readiness_sha256+"; census SHA256 "+ready.fresh_census_sha256+"; independent actual executable-review SHA256 "+checked.independent_executable_review_sha256+". Root validated "+checked.check_count+" exact readiness/DATA/guard/source/input/binding checks. Controller "+ready.controller_sha256+"; active manifest "+ready.active_manifest_sha256+"; reviewed inactive manifest "+ready.reviewed_inactive_manifest_sha256+". Scope97 accepted inputs,2 new modules,6 full endpoints,max6 new stages. Reuse all original95 plus accepted prefix7108 and companion7212 without rebuild/replay. Execute only the two fixed Uniform target compilations, SAME-object official replays and full imported type/axiom audits. Original1CPU/8GiB/1190s-per-module/5s-cleanup limits remain. Only this actual fresh run, census, nonce and33-field binding are granted; R88 receives no concurrent new allocation. Historical6851 remains UNKNOWN. Uniform acceptance and original196 resolution are not claimed.",
  verification:{status:"unverified",log:"Fresh exact execution authorization after independent actual readiness/executable-guard review; native results pending."}}));
 const delivery={schema:"manager85-hosted-uniform-public-grant-delivery-v1",actual_hosted_run:ready.actual_hosted_run,attempt_id:ready.attempt_id,public_readiness_nonce:ready.public_readiness_nonce,readiness_sha256:checked.readiness_sha256,fresh_census_sha256:ready.fresh_census_sha256,executable_review:{body:checked.independent_executable_review_body,bytes:H.utf8(checked.independent_executable_review_body).length,sha256:checked.independent_executable_review_sha256},grant:{schema:"manager85-uniform-v2-exact2-6-final-grant-v1",binding:checked.final_grant_binding,binding_sha256:checked.final_grant_binding_sha256,event:sc(grantEvent).event}};
 const grantBody=canon(delivery);evidence("actual_grant_delivery_body",grantBody);
 const gp=evidence("grant_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"grants/"+rid+"-"+attempt+".json",message:"Deliver exact fresh Uniform grant "+rid+"/"+attempt,content:grantBody}));
 require(!!sc(gp).commit_sha,"Actual Uniform grant commit missing");
 progress("GRANT_DELIVERED",{run_id:rid,run_attempt:attempt,job_id:job.id,event:sc(grantEvent).event.seq,commit:sc(gp).commit_sha,root_checks:checked.check_count});
 const rb=evidence("actual_grant_literal_readback",await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:base+"grants/"+rid+"-"+attempt+".json",ref:sc(gp).commit_sha,encoding:"utf-8"}));
 require(sc(rb).content===grantBody,"Actual complete Uniform grant readback differs");evidence("actual_grant_literal_readback_verified",true);
 return {status:"FRESH_FINAL_GRANT_DELIVERED_NATIVE_RESULT_PENDING",run_id:rid,run_attempt:attempt,job_id:job.id,grant_event:sc(grantEvent).event.seq,readiness_sha256:checked.readiness_sha256,grant_sha256:hash(grantBody),new_accepted_endpoints:0};
 } catch(error) {
 const result={status:"UNIFORM_MONITOR_STOPPED_AT_ACTUAL_FAILURE_BOUNDARY",error_type:error?.name||"Error",message:String(error?.message||error).slice(0,1500),observed_at:new Date().toISOString(),new_accepted_endpoints:0};
 evidence("monitor_failure",result);notify(result);return result;
 }
}
