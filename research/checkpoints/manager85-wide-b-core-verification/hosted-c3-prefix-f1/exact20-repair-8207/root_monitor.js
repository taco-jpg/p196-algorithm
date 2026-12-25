async function runHostedPrefix83Exact20Repair1(tools,load,store,notify) {
 const repo="taco-jpg/p196-algorithm",branch="research/manager85-isolated-data-recovery";
 const base="research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/";
 const G1="p196-c3-prefix-three-terminals-native-2-9-r181",R88="p196-r88-empty-marker-one-joint-and-actual-native-2-2",MG="p196-manager85-current-ownership-verification-receipt-audit";
 const session=load("manager_join").session;
 const H=Function(load("manager85_cloud_integrity_library_source")+";return hashLibrary();")();
 const canon=Function(load("manager85_canonical_json_source")+";return canonical;")();
 const {validatePrefix83HostedReadiness:validate,prefix83ReadinessConstants:constants,prefix83LiveScopeBinding:liveScopeBinding}=Function(load("manager181_prefix83_exact20_readiness_validator_source")+";return {validatePrefix83HostedReadiness,prefix83ReadinessConstants,prefix83LiveScopeBinding};")();
 const hash=s=>H.sha256(H.utf8(s));
 const sleep=ms=>new Promise(r=>setTimeout(r,ms));
 function require(ok,msg){if(!ok)throw Error(msg);}
 function sc(r){require(r&&!r.isError,"Tool reported an error");return r.structuredContent;}
 function doc(r){const s=sc(r);require(typeof s.content==="string","Missing complete fetched body");return JSON.parse(s.content);}
 function evidence(key,v){store("manager181_hosted_prefix83_exact20repair1_"+key,v);return v;}
 const traces=[];let lastNotice=0;
 function progress(stage,extra={}){const p={stage,observed_at:new Date().toISOString(),...extra};traces.push(p);evidence("progress",traces);if(Date.now()-lastNotice>20000||stage==="GRANT_DELIVERED"){notify(p);lastNotice=Date.now();}}
 try {


 const candidate=load("manager181_prefix83_exact20_candidate"),attempt=1,commit=candidate?.commit_sha;
 const manifest=load("manager181_prefix83_exact20_manifest");
 require(candidate?.transport_review_passed===true&&candidate.validator_independent_review_passed===true
   &&candidate.source_repair_review_passed===true&&candidate.monitor_independent_review_passed===true
   &&candidate.native_task_id===G1&&candidate.native_fence===1,"Exact independently reviewed diagnostic candidate required");
 require(/^[0-9a-f]{40}$/.test(commit)&&/^[0-9a-f]{40}$/.test(candidate.parent_sha)
   &&/^[0-9a-f]{64}$/.test(candidate.bridge_sha256)&&/^[0-9a-f]{64}$/.test(candidate.workflow_sha256)
   &&candidate.job_name==="recover-data"&&candidate.preflight_step_name==="Run prefix83 DATA guards and stage the Boolean-only active copy"
   &&Number.isInteger(candidate.inspected_through_cursor)&&candidate.inspected_through_cursor>=8207,
   "Concrete diagnostic source and current hosted observation fields required");
 const K=constants(commit,manifest,H,canon);
 require(hash(canon(manifest))===K.INACTIVE_MANIFEST_SHA&&manifest.activation_enabled===false
   &&manifest.accepted_input_count===83&&manifest.execution_authority.native_task_id===G1
   &&manifest.execution_authority.native_fence===1&&manifest.execution_authority.native_owner_agent_number===181
   &&manifest.execution_authority.executor_agent_number===181&&manifest.execution_authority.native_allocation_event===K.NATIVE_ALLOCATION_EVENT
   &&candidate.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&K.NATIVE_ALLOCATION_EVENT===8207
   &&manifest.execution_authority.current_scope_event===null&&manifest.execution_authority.priority_order_event===null
   &&candidate.current_scope_event===null&&candidate.priority_order_event===null
   &&manifest.native_scope_sha256===K.NATIVE_SCOPE_SHA&&candidate.native_scope_sha256===K.NATIVE_SCOPE_SHA,
   "Exact fresh inactive diagnostic allocation and separately unbound live events required");
 require(manifest.targets[0].source_bytes===143889
   &&manifest.targets[0].source_sha256==="ae70bd7d34aeb8f191bb192da6b5fd1d2c5f1486237bf589c46e6607ea6b9f32"
   &&manifest.targets[1].source_sha256==="9eef90f6dbe6f065f83ced97ee3b7f966a2e0084bf2c686e58df10a8c7b6a061"
   &&K.NATIVE_SCOPE_SHA==="ca0ad13987df3b2f5902c44d507d9a541325549eff03fccffcbc91d8da47f5a4",
   "Exact reviewed20-site mathematical repair and unchanged companion required");
 const completion=load("manager181_prefix83_uniform_finish_result"),completed=completion?.structuredContent?.task;
 require(completed?.taskId==="p196-c4-uniform-v2-native-2-6-r85"&&completed.agentNumber===181&&completed.fence===3
   &&completed.status==="completed"&&completed.resultEventId===7661,"Actual accepted Uniform foundation missing");
 const prior=manifest.predecessor;
 require(prior.start_event.seq===7641&&prior.release_event.seq===7652&&prior.checked_acceptance_event.seq===7661
   &&prior.checked_acceptance_event.actor==="agent:181"&&prior.checked_acceptance_event.kind==="result"
   &&prior.checked_acceptance_event.payload.verification.status==="checked"
   &&prior.terminal_metadata_sha256==="3bfa6f065930a25ab9147f31a040efcbe807671ab5635f6b726ddee08107f547",
   "Exact accepted Uniform foundation retained separately from latest operational cleanup");
 require(manifest.operational_predecessor&&candidate.operational_predecessor_release_event===8193
   &&candidate.operational_predecessor_handoff_sha256==="f5bf03698e9a6e0b5bcc679200ccc473b10bbfb4332a630aade5c066cf846575"
   &&candidate.previous_failure_capsule_sha256==="e07bea880348fd991307e59900d975652b874c3a19b4b15fa59fb45f789efe6b",
   "Latest original hosted failure and genuine terminal release required");
 require(hash(load("manager181_prefix83_exact20_readiness_validator_source"))===candidate.validator_sha256
   &&hash(load("manager181_prefix83_exact20_monitor_source"))===candidate.monitor_sha256
   &&/^[0-9a-f]{64}$/.test(candidate.corrective_independent_review_sha256),
   "Exact independently reviewed validator and diagnostic monitor required");
 const activation=load("manager181_prefix83_exact20_activation_actual");
 require(activation?.status==="ACTUAL_EXACT20_SOURCE_CAS_AND_REF_READBACK"
   &&activation.commit_sha===commit&&activation.parent_sha===candidate.parent_sha
   &&activation.force===false&&activation.full_tree_verified===true&&activation.actual_ref_readback===true,
   "Root's actual reviewed source activation receipt required; monitor cannot dispatch or retry");
 require(!load("manager181_hosted_prefix83_exact20repair1_monitor_started"),"Diagnostic monitor already started; inspect original state");
 const predecessor=load("manager181_latest_operational_predecessor");
 const terminal=load("manager181_original_attempt2_terminal_observation_event")?.structuredContent?.event;
 const release=load("manager181_original_attempt2_terminal_release_event")?.structuredContent?.event;
 require(predecessor?.terminal_observation_event===8192&&predecessor.terminal_release_event===8193
   &&predecessor.spent_final_grant_event===8130&&predecessor.actual_attempt_id==="prefix83_gh51828435196_a2_319a2bcf"
   &&predecessor.original_outer?.sha256==="f5bf03698e9a6e0b5bcc679200ccc473b10bbfb4332a630aade5c066cf846575",
   "Actual hosted terminal8192/release8193 and spent8130 required");
 require(terminal?.seq===8192&&terminal.actor==="agent:181"&&terminal.replyTo===8130
   &&release?.seq===8193&&release.actor==="agent:181"&&release.replyTo===8192
   &&manifest.operational_predecessor.terminal_observation_event.seq===8192
   &&hash(canon(manifest.operational_predecessor.terminal_observation_event))===hash(canon(terminal))
   &&hash(canon(manifest.operational_predecessor.release_event))===hash(canon(release)),
   "Complete genuine predecessor terminal/release bodies must match the reviewed manifest");
 require(commit!=="6b9866d118c00bb6568e082e8aa12bba7d694278"
   &&candidate.source_repair_review_sha256==="bfc53461e6336807cf2e6deecfeb65cf66047622affc9e2c091d76b5ba0271fe",
   "Fresh reviewed source commit and full488 repair review required; no old-run retry");
 evidence("monitor_started",true);
 let run,job,rid=null;
 for(let n=0;n<100;n++){
  const observed=doc(evidence("run_discovery",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs?head_sha="+commit+"&event=push&per_page=100"})));
  require(Number.isSafeInteger(observed.total_count)&&Array.isArray(observed.workflow_runs)&&observed.total_count===observed.workflow_runs.length,"Complete unprojected run-discovery JSON required");
  require(observed.workflow_runs.every(x=>Number.isSafeInteger(x.id)&&Number.isSafeInteger(x.run_attempt)&&["head_sha","head_branch","path","event"].every(k=>typeof x[k]==="string")),"Actual full run identity fields are required; compact projections are not discovery evidence");
  require(Array.isArray(observed.workflow_runs),"Complete actual commit workflow run list required");
  const matches=observed.workflow_runs.filter(x=>x.head_sha===commit&&x.head_branch===branch
    &&x.path===".github/workflows/manager85-isolated-data-recovery.yml"&&x.event==="push");
  require(matches.length<=1,"Ambiguous new diagnostic workflow runs");
  if(matches.length===1){run=matches[0];require(run.run_attempt===attempt,"Unexpected retried diagnostic run");rid=run.id;break;}
  progress("WAITING_FRESH_EXACT20_PUSH_RUN",{commit});
  await sleep(2000);
 }
 require(Number.isSafeInteger(rid)&&rid!==51828435196&&rid!==51834006376,"A unique fresh exact20 source-push run is required; old native and DATA-reader runs are excluded");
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
   require(job.run_id===rid&&job.head_sha===commit&&job.id!==160169291561&&job.id!==160173890904&&job.id!==160231396302&&job.id!==160237892539&&job.id!==160249140367,"Wrong fresh exact20 prefix83 job identity");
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
  subject:"181: exact20 repair preflight passed; fresh current scope and priority",
  text:"Actual instrumented prefix83 run "+rid+" / attempt "+attempt+" / job "+job.id+" / source "+commit+" completed unchanged DATA95 recovery, exact77+6 host admission and inactive diagnostic preparation/guards. Root181 holds prefix83 fence1, management fence9 and parked R88 fence5. Under "+liveBinding.queue_selector+", select only "+G1+"; overlapping new allocations=[]. Accepted Uniform7661 and original release7652 remain the foundation. Latest operational predecessor is the actual failed hosted attempt observed8192 and released8193, with original outer SHA256f5bf03698e9a6e0b5bcc679200ccc473b10bbfb4332a630aade5c066cf846575. Scope83 inputs,2 modules,9 full endpoints,54 audit arguments,max6 native stages; no old source/object rebuild or replay. Fresh diagnostic source allocation "+candidate.native_allocation_event+" and scope "+candidate.native_scope_sha256+" remain exact. This genuine current181 event establishes both current_scope and priority_order for "+liveBinding.schema+". Exact live binding SHA256 "+liveBindingSHA+". Complete live binding: "+liveBindingBody+". This decision concerns only root181's owned queue; historical6851 remains UNKNOWN. It does not grant execution. Actual readiness, independent executable guards and a fresh final grant are still required. Marker boundaries are diagnostic observations, not theorem acceptance.",
  verification:{status:"unverified",log:"Fresh actual prefix83 task, scope and priority only; no native grant or new proof acceptance."}}));
 const scopeEvent=sc(decision).event;
 require(scopeEvent.actor==="agent:181"&&scopeEvent.sender?.kind==="agent"&&scopeEvent.sender.number===181
   &&scopeEvent.kind==="message"&&Number.isInteger(scopeEvent.seq)&&scopeEvent.seq>K.NATIVE_ALLOCATION_EVENT
   &&typeof scopeEvent.payload?.text==="string"&&scopeEvent.payload.text.includes(liveBindingSHA)
   &&scopeEvent.payload.text.includes(liveBinding.schema),"Genuine later scope/priority message does not bind this actual run");
 const sync2=evidence("post_decision_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:sc(sync1).cursor,limit:100}));
 require(!sc(sync2).hasMore&&sc(sync2).cursor>=sc(decision).event.seq,"Actual current decision not covered by service cursor");
 const time=evidence("coordination_clock",await tools.clock__curr_time({}));
 const observed=Date.parse(time.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 require(Number.isFinite(observed),"Actual clock unavailable");
 const observation={schema:"manager181-actual-hosted-prefix83-public-scope-observation-v1",actual_run:run,actual_job:job,prefix83_renewal:sc(gr),r88_renewal:sc(rr),management_renewal:sc(mr),uniform_completion:completion,operational_predecessor:manifest.operational_predecessor,live_scope_binding:liveBinding,live_scope_sha256:liveBindingSHA,fresh_sync:sc(sync1),decision:scopeEvent,post_decision_sync:sc(sync2),clock:time};
 const obsBody=canon(observation);evidence("scope_observation_body",obsBody);
 function taskClaim(raw){const t=sc(raw).task,task={};for(const k of ["taskId","agentNumber","fence","status","expiresAt","updatedAt"])task[k]=t[k];return {task,source_record_sha256:hash(canon(sc(raw)))};}
 const seed={schema:"manager181-hosted-prefix83-public-coordination-v1",actual_hosted_run:{repository:repo,run_id:String(rid),run_attempt:String(attempt),head_sha:commit,ref:"refs/heads/"+branch},task_claim:taskClaim(gr),same_owner_coordination:{scope:liveBinding.queue_selector,observed_at_unix_seconds:observed,inspected_through_cursor:sc(sync2).cursor,next_task_id:G1,overlapping_allocations:[],latest_coordination_event:scopeEvent,current_scope_event:scopeEvent,priority_order_event:scopeEvent,predecessor_release_event:candidate.operational_predecessor_release_event,predecessor_handoff_sha256:candidate.operational_predecessor_handoff_sha256,historical6851_outcome:"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY",old_host_cleanup_claimed:false,exhaustive_global_roster_claimed:false,source_record_sha256:hash(obsBody)}};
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
  subject:"181: exact fresh corrected-source prefix83 final grant",
  text:"Root181 grants the exact reviewed instrumented prefix83 scope for actual run "+rid+" / attempt "+attempt+" / job "+job.id+" / attempt_id "+ready.attempt_id+". Resolved final_grant_binding SHA256 "+checked.final_grant_binding_sha256+". Actual readiness SHA256 "+checked.readiness_sha256+"; census SHA256 "+ready.fresh_census_sha256+"; independent executable-review SHA256 "+checked.independent_executable_review_sha256+". Root validated "+checked.check_count+" exact readiness/DATA/source/input/binding checks. Controller "+ready.controller_sha256+"; active manifest "+ready.active_manifest_sha256+"; inactive manifest "+ready.reviewed_inactive_manifest_sha256+". Fresh allocation "+candidate.native_allocation_event+"; genuine current scope/priority event "+scopeEvent.seq+"; live binding "+liveBindingSHA+". Latest operational release8193 remains distinct from accepted Uniform7661 foundation. Scope83 exact inputs,2 modules,9 full endpoints,54 audit arguments,max6 stages. First source is143889B/ae70bd7d34aeb8f191bb192da6b5fd1d2c5f1486237bf589c46e6607ea6b9f32, with exactly20 reviewed omega-site corrections in14 private helpers,140 unchanged append+flush declaration markers and unchanged public types; companion remains exact. Original1CPU/8GiB/1190s-per-module/5s-cleanup limits and native engine remain unchanged. The outer source differs only by its independently reviewed COMMON_SHA pin; all process and cleanup statements remain exact. Observe and preserve the separately bound progress/resource files, including failure. Compile, official SAME-object replay and full intended-type/axiom audit remain required for any acceptance; marker ends prove no theorem. Only this fresh run/census/nonce/33-field binding is granted; no concurrent R88 allocation. Historical6851 remains UNKNOWN. No new theorem acceptance or original196 resolution is claimed.",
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
