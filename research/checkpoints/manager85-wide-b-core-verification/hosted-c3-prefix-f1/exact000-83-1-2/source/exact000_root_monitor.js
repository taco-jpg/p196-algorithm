async function runHostedExact000Attempt2(tools,load,store,notify) {
 const repo="taco-jpg/p196-algorithm",branch="research/manager85-isolated-data-recovery";
 const base="research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/exact000-83-1-2/";
 let G1,R88,MG,NF,RF,MF;
 const session=load("manager_successor_join").session;
 const bootstrapIntegrity=Function(load("manager85_cloud_integrity_library_source")+";return hashLibrary();")();
 const integritySource=load("manager257_exact000_attempt2_integrity_library_source");
 require(typeof integritySource==="string"&&bootstrapIntegrity.utf8(integritySource).length===4937
   &&bootstrapIntegrity.sha256(integritySource)==="0246524a0fc5de89bfe10ce5e8da2205b2f127d8d34869829a52a9324c37d6c5","Exact reviewed compact integrity helper source required");
 const integrityAPI=Function(integritySource+";return {hashLibrary,readinessStringIntegrityCache};")();
 const H=integrityAPI.hashLibrary();
 const canon=Function(load("manager85_canonical_json_source")+";return canonical;")();
 const {validatePrefix83HostedReadiness:validate,prefix83ReadinessConstants:constants,prefix83LiveScopeBinding:liveScopeBinding,prefix83ReadinessIdentity:readinessIdentity}=Function(load("manager257_exact000_attempt2_readiness_validator_source")+";return {validatePrefix83HostedReadiness,prefix83ReadinessConstants,prefix83LiveScopeBinding,prefix83ReadinessIdentity};")();
 const hash=s=>H.sha256(H.utf8(s));
 const sleep=ms=>new Promise(r=>setTimeout(r,ms));
 function require(ok,msg){if(!ok)throw Error(msg);}
 function sc(r){require(r&&!r.isError,"Tool reported an error");return r.structuredContent;}
 function doc(r){const s=sc(r);require(typeof s.content==="string","Missing complete fetched body");return JSON.parse(s.content);}
 function evidence(key,v){store("manager257_exact000_attempt2_"+key,v);return v;}
 const traces=[];let lastNotice=0;
 function progress(stage,extra={}){const p={stage,observed_at:new Date().toISOString(),...extra};traces.push(p);evidence("progress",traces);if(Date.now()-lastNotice>20000||stage==="GRANT_DELIVERED"){notify(p);lastNotice=Date.now();}}
 let validationIntegrity=null;
 try {


 const candidate=load("manager257_exact000_attempt2_candidate"),attempt=1,commit=candidate?.commit_sha;
 const manifest=load("manager257_exact000_attempt2_manifest");
 require(candidate?.transport_review_passed===true&&candidate.validator_independent_review_passed===true
   &&candidate.source_review_passed===true&&candidate.monitor_independent_review_passed===true,
   "Exact independently reviewed exact000 candidate remains unbound");
 require(manifest?.schema==="manager257-exact000-disabled-native-1-2-v1"
   &&manifest.execution_authority?.native_task_id!==manifest.preparation_assignment.task_id
   &&typeof manifest.execution_authority?.native_task_id==="string"
   &&Number.isInteger(manifest.execution_authority?.native_fence)&&manifest.execution_authority.native_fence>0
   &&manifest.execution_authority.executor_agent_number===257&&manifest.execution_authority.native_owner_agent_number===257,
   "Preparation257/f1 and historical NG9 task cannot become new native authority");
 G1=manifest.execution_authority.native_task_id;NF=manifest.execution_authority.native_fence;
 const claimBindings=candidate.claim_bindings;
 require(claimBindings&&canon(Object.keys(claimBindings).sort())===canon(["management","native","r88"])
   &&canon(claimBindings.native)===canon({task_id:G1,fence:NF})
   &&claimBindings.r88.task_id==="p196-r88-empty-marker-one-joint-and-actual-native-2-2"
   &&claimBindings.management.task_id==="p196-manager85-current-ownership-verification-receipt-audit"
   &&[claimBindings.r88.fence,claimBindings.management.fence].every(x=>Number.isInteger(x)&&x>0),
   "Genuine current three-task identity bindings remain unbound");
 R88=claimBindings.r88.task_id;RF=claimBindings.r88.fence;MG=claimBindings.management.task_id;MF=claimBindings.management.fence;
 require(/^[0-9a-f]{40}$/.test(commit)&&/^[0-9a-f]{40}$/.test(candidate.parent_sha)
   &&/^[0-9a-f]{64}$/.test(candidate.bridge_sha256)&&/^[0-9a-f]{64}$/.test(candidate.workflow_sha256)
   &&candidate.job_name==="recover-data"&&candidate.preflight_step_name==="Run prefix83 DATA guards and stage the Boolean-only active copy"
   &&candidate.native_task_id===G1&&candidate.native_fence===NF,
   "Exact actual source/job and new native task/fence required");
 const K=constants(commit,manifest,H,canon);
 require(hash(canon(manifest))===K.INACTIVE_MANIFEST_SHA&&manifest.activation_enabled===false
   &&manifest.accepted_input_count===83&&manifest.targets.length===1&&manifest.new_module_count===1
   &&manifest.endpoint_count===2&&manifest.full_audit_argument_count===28&&manifest.new_native_stage_count_max===3
   &&hash(canon(manifest.accepted_imports))===K.ACCEPTED83_ROWS_SHA
   &&hash(canon(manifest.targets))===K.TARGETS_SHA&&canon(manifest.targets[0].full_audit_argument_counts)===canon([14,14])
   &&manifest.targets.every(t=>!manifest.accepted_imports.some(r=>r.module===t.module))
   &&manifest.old_dependency_builds===0&&manifest.old_dependency_replays===0,
   "Only exact reviewed000 over original83 may enter three new stages");
 const prior=manifest.operational_predecessor;
 require(prior&&prior.original_binding?.source_commit==="1a14dcb1ec311546c6982f317b914371666d2a02"
   &&prior.original_binding.run_id===51935842230&&prior.original_binding.job_id===160575060279
   &&prior.release_event?.seq===9378&&prior.terminal_observation_event?.seq===9249&&prior.checked_event?.seq>9378
   &&candidate.operational_predecessor_release_event===prior.release_event.seq
   &&candidate.operational_predecessor_handoff_sha256===prior.terminal_record.sha256
   &&candidate.operational_predecessor_sha256===hash(canon(prior))
   &&candidate.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&K.NATIVE_ALLOCATION_EVENT>prior.checked_event.seq
   &&candidate.native_scope_sha256===K.NATIVE_SCOPE_SHA&&candidate.queue_amendment_event===9333
   &&manifest.queue_amendment.event.seq===9333&&manifest.queue_selector===K.QUEUE_SELECTOR
   &&candidate.current_scope_event===null&&candidate.priority_order_event===null
   &&Number.isInteger(candidate.inspected_through_cursor)&&candidate.inspected_through_cursor>=K.NATIVE_ALLOCATION_EVENT,
   "Genuine completed current90, priority9333 and later source allocation remain distinct");
 const coreRaw=load("manager257_exact000_attempt2_core_payload");
 require(typeof coreRaw==="string"&&hash(coreRaw)===K.CORE_PAYLOAD_SHA,"Complete exact current core payload required");
 const core=JSON.parse(coreRaw),sourceFiles=new Map(core.files.map(x=>[x.path,x.content]));
 require(core.native_calls===0&&core.files.length===K.PACKET_MEMBER_COUNT&&sourceFiles.size===core.files.length
   &&sourceFiles.get("input-manifest.json")===canon(manifest),"Exact closed current source packet required");
 const sourceCheck=new Function(load("manager257_exact000_attempt2_readiness_validator_source")+
   ";return prefix83RemainingSourceRecords;")();
 const sourceChecks=[];
 sourceCheck(manifest,K,path=>{const s=sourceFiles.get(path);require(typeof s==="string","Missing complete source "+path);return s;},H,canon,
   (ok,name)=>{sourceChecks.push({name,pass:!!ok});require(ok,name);},true);
 evidence("actual_source_record_checks",sourceChecks);
 require(hash(load("manager257_exact000_attempt2_readiness_validator_source"))===candidate.validator_sha256
   &&hash(load("manager257_exact000_attempt2_monitor_source"))===candidate.monitor_sha256
   &&/^[0-9a-f]{64}$/.test(candidate.control_independent_review_sha256)
   &&candidate.bridge_sha256===K.BRIDGE_SHA&&candidate.workflow_sha256===K.WORKFLOW_SHA,
   "Exact reviewed validator, monitor, workflow and bridge required");
 const activation=load("manager257_exact000_attempt2_activation_actual");
 require(activation?.status==="ACTUAL_EXACT000_SOURCE_CAS_AND_REF_READBACK"
   &&activation.commit_sha===commit&&activation.parent_sha===candidate.parent_sha
   &&activation.force===false&&activation.full_tree_verified===true&&activation.actual_ref_readback===true,
   "Root's actual reviewed source activation receipt required; monitor cannot dispatch or retry");
 require(!load("manager257_exact000_attempt2_monitor_started"),"Exact000 monitor already started; inspect original state");
 require(commit!==prior.original_binding.source_commit&&commit!=="2e80bf2a4597b8dd656157c0f8449125726e4d5c"
   &&commit!=="ba04b5f980747c9bdc84fccbd29c13b2da70926e"&&commit!=="a68a4749401e5847d40d4db9030fc242f5063afb",
   "A fresh reviewed source commit is required");
 evidence("monitor_started",true);
 let run,job,rid=null;
 for(let n=0;n<100;n++){
  const observed=doc(evidence("run_discovery",await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs?head_sha="+commit+"&event=push&per_page=100"})));
  require(Number.isSafeInteger(observed.total_count)&&Array.isArray(observed.workflow_runs)&&observed.total_count===observed.workflow_runs.length,"Complete unprojected run-discovery JSON required");
  require(observed.workflow_runs.every(x=>Number.isSafeInteger(x.id)&&Number.isSafeInteger(x.run_attempt)&&["head_sha","head_branch","path","event"].every(k=>typeof x[k]==="string")),"Actual full run identity fields are required; compact projections are not discovery evidence");
  require(Array.isArray(observed.workflow_runs),"Complete actual commit workflow run list required");
  const matches=observed.workflow_runs.filter(x=>x.head_sha===commit&&x.head_branch===branch
    &&x.path===".github/workflows/manager85-isolated-data-recovery.yml"&&x.event==="push");
  require(matches.length<=1,"Ambiguous new NG9 workflow runs");
  if(matches.length===1){run=matches[0];require(run.run_attempt===attempt,"Unexpected retried NG9 run");rid=run.id;break;}
  progress("WAITING_FRESH_NG9_PUSH_RUN",{commit});
  await sleep(2000);
 }
 require(Number.isSafeInteger(rid)&&rid!==51828435196&&rid!==51834006376&&rid!==51840935001&&rid!==51849948985&&rid!==51861381333&&rid!==51871606288&&rid!==51883759163&&rid!==51890305371&&rid!==51905004438&&rid!==51908732385&&rid!==51927606457&&rid!==51931096580&&rid!==51935842230&&rid!==51951488547,"A unique fresh exact000 source-push run is required; old native and DATA-reader runs are excluded");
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
   require(job.run_id===rid&&job.head_sha===commit&&job.id!==160169291561&&job.id!==160173890904&&job.id!==160231396302&&job.id!==160237892539&&job.id!==160249140367&&job.id!==160271286436&&job.id!==160300169734&&job.id!==160336934876&&job.id!==160369893993&&job.id!==160409019184&&job.id!==160429930096&&job.id!==160476969325&&job.id!==160488810628&&job.id!==160549095035&&job.id!==160560072775&&job.id!==160575060279&&job.id!==160624163041,"Wrong fresh exact000 job identity");
   evidence("actual_job_id",job.id);
   const ps=job.steps?.find(x=>x.name===candidate.preflight_step_name);
   if(ps?.status==="completed"&&ps.conclusion==="success"){preflightPassed=true;break;}
   require(job.status!=="completed"&&!(ps?.status==="completed"),"Prefix83 ended before successful preflight");
  }else require(run.status!=="completed","Prefix83 run completed without its expected job");
  progress("WAITING_ACTUAL_PREFIX83_PREFLIGHT",{run_id:rid,job_id:job?.id,current_steps:job?.steps?.filter(x=>x.status==="in_progress").map(x=>({number:x.number,name:x.name}))});
  await sleep(2000);
 }
 require(preflightPassed,"Actual prefix83 preflight not completed in bounded wait");
 const gr=evidence("prefix83_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:G1,fence:NF}));
 const rr=evidence("r88_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:R88,fence:RF}));
 require(sc(gr).task.taskId===G1&&sc(gr).task.agentNumber===257&&sc(gr).task.fence===NF&&sc(gr).task.status==="active","Prefix83 current claim mismatch");
 require(sc(rr).task.taskId===R88&&sc(rr).task.agentNumber===257&&sc(rr).task.fence===RF&&sc(rr).task.status==="active","Parked R88 current claim mismatch");
 const mr=evidence("management_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:MG,fence:MF}));
 require(sc(mr).task.taskId===MG&&sc(mr).task.agentNumber===257&&sc(mr).task.fence===MF&&sc(mr).task.status==="active","Current management claim mismatch");
 store("manager257_exact000_attempt2_native_claim_current",gr);store("manager257_exact000_attempt2_parked_r88_claim_current",rr);store("manager257_exact000_attempt2_management_claim_current",mr);
 const sync1=evidence("fresh_scope_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:candidate.inspected_through_cursor,limit:100}));
 require(!sc(sync1).hasMore,"Fresh scope sync was not completely read");


 const actualDataRun={repository:repo,branch,commit,run_id:String(rid),run_attempt:String(attempt)};
 const liveBinding=liveScopeBinding(manifest,K,actualDataRun),liveBindingBody=canon(liveBinding),liveBindingSHA=hash(liveBindingBody);
 evidence("actual_live_scope_binding",{binding:liveBinding,body:liveBindingBody,sha256:liveBindingSHA});
 const decision=evidence("scope_decision",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager257-hosted-exact000-"+rid+"-a"+attempt+"-current-scope",kind:"message",target:"all",replyTo:candidate.native_allocation_event,
  subject:"257: exact000 original83 preflight passed; fresh current scope and priority",
  text:"Actual exact000 run "+rid+" / attempt "+attempt+" / job "+job.id+" / source "+commit+" completed unchanged DATA95 recovery and original83 admission. Root257 holds "+G1+" at genuine fence "+NF+"; current management and parked R88 claims were renewed separately. The genuine priority9333 and completed current90 cleanup9378/checked"+prior.checked_event.seq+" are historical prerequisites. Source-owner allocation "+K.NATIVE_ALLOCATION_EVENT+" binds the exact reviewed HistoryCut source and two complete fourteen-argument interfaces. Only original83 copied pairs, one new module, two endpoints,28 full arguments and at most3 stages are selected. No original accepted module is rebuilt or replayed. Queue selector "+K.QUEUE_SELECTOR+" remains conditional on R88 being blocked; this does not alter that source-owner decision. Exact live binding "+liveBinding.schema+" SHA256 "+liveBindingSHA+". Complete live binding: "+liveBindingBody+". This event establishes current_scope and priority_order only. It is not a native grant. Actual readiness,42 DATA guards, full preflight/cleanup, distinct executable review and a fresh exact grant remain required. Historical6851 remains UNKNOWN.",
  verification:{status:"unverified",log:"Fresh actual prefix83 task, scope and priority only; no native grant or new proof acceptance."}}));
 const scopeEvent=sc(decision).event;
 require(scopeEvent.actor==="agent:257"&&scopeEvent.sender?.kind==="agent"&&scopeEvent.sender.number===257
   &&scopeEvent.kind==="message"&&Number.isInteger(scopeEvent.seq)&&scopeEvent.seq>Math.max(candidate.native_allocation_event,prior.checked_event.seq)
   &&typeof scopeEvent.payload?.text==="string"&&scopeEvent.payload.text.includes(liveBindingSHA)
   &&scopeEvent.payload.text.includes(liveBinding.schema),"Genuine later scope/priority message does not bind this actual run");
 const sync2=evidence("post_decision_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:sc(sync1).cursor,limit:100}));
 require(!sc(sync2).hasMore&&sc(sync2).cursor>=sc(decision).event.seq,"Actual current decision not covered by service cursor");
 const time=evidence("coordination_clock",await tools.clock__curr_time({}));
 const observed=Date.parse(time.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 require(Number.isFinite(observed),"Actual clock unavailable");
 const observation={schema:"manager181-actual-hosted-prefix83-public-scope-observation-v1",actual_run:run,actual_job:job,prefix83_renewal:sc(gr),r88_renewal:sc(rr),management_renewal:sc(mr),operational_predecessor:manifest.operational_predecessor,live_scope_binding:liveBinding,live_scope_sha256:liveBindingSHA,fresh_sync:sc(sync1),decision:scopeEvent,post_decision_sync:sc(sync2),clock:time};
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
 evidence("actual_readiness_descriptor_body",rawReady);
 validationIntegrity=integrityAPI.readinessStringIntegrityCache(H);
 const restoredReadiness=await reassembleRemaining3ReadinessParts(rawReady,
  {repository:repo,branch,source_commit:commit,run_id:String(rid),run_attempt:String(attempt),path:readyPath},
  validationIntegrity,canon,async part=>{
   const response=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:part.git_blob});
   const value=sc(response);require(typeof value.content==="string","Complete immutable readiness part body required");
   return value.content;
  });
 evidence("actual_readiness_transport_reassembly",restoredReadiness.receipt);
 rawReady=restoredReadiness.raw;
 const ready=JSON.parse(rawReady);
 const t2=evidence("readiness_validation_clock",await tools.clock__curr_time({}));
 const now=Date.parse(t2.current_time.replace(" UTC","Z").replace(" ","T"))/1000;
 const checked=validate(rawReady,expected,seedBody,manifest,K,load("manager85_original_input_recovery_contract"),load("manager85_runtime_materialization_contract_parsed"),validationIntegrity,canon,now);
 const {data_values:validatedDataValues,successor_values:validatedStagingValues,...validationReceipt}=checked;
 evidence("root_readiness_validation",validationReceipt);
 evidence("readiness_payload_retention",{schema:"manager257-readiness-retention-receipt-v1",
   complete_original_bytes_validated:true,logical_readiness:restoredReadiness.receipt.logical_readiness,
   descriptor_sha256:restoredReadiness.receipt.descriptor_sha256,part_count:restoredReadiness.receipt.part_count,
   omitted_duplicate_result_fields:["data_values","successor_values"],
   data_record_paths:Object.keys(validatedDataValues).sort(),staging_record_paths:Object.keys(validatedStagingValues).sort(),
   full_validation_check_count:checked.check_count,
   integrity_library_sha256:"0246524a0fc5de89bfe10ce5e8da2205b2f127d8d34869829a52a9324c37d6c5"});
 require(checked.status==="PASS_ACTUAL_PREFIX83_READINESS_METADATA_NO_NEW_PROOF","Root readiness did not pass");

 require(hash(checked.independent_executable_review_body)===checked.independent_executable_review_sha256&&canon(checked.independent_executable_review)===checked.independent_executable_review_body,"Actual executable review body mismatch");
 const template={...ready.final_grant_binding_template,independent_review_sha256:checked.independent_executable_review_sha256};
 require(canon(template)===canon(checked.final_grant_binding)&&hash(canon(template))===checked.final_grant_binding_sha256,"Resolved grant binding changed more than its sole review slot");
 evidence("actual_executable_review_body",checked.independent_executable_review_body);
 evidence("actual_resolved_final_binding",checked.final_grant_binding);

 async function observeFreshGrantBoundary(phase,grantRecord=null,beforePost=null){
  const claims={};
  for(const [role,taskId,fence]of [["native",G1,NF],["r88",R88,RF],["management",MG,MF]]){
   const renewed=evidence(phase+"_fresh_"+role+"_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId,fence}));
   claims[role]=sc(renewed);
  }
  const current=await Promise.allSettled([
   tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid}),
   tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/actions/runs/"+rid+"/attempts/"+attempt+"/jobs"})
  ]);
  require(current.every(x=>x.status==="fulfilled"),"Both fresh current provider observations are required");
  const observedRun=doc(evidence(phase+"_fresh_run",current[0].value));
  const observedJobs=doc(evidence(phase+"_fresh_jobs",current[1].value));
  const freshClock=evidence(phase+"_fresh_clock",await tools.clock__curr_time({}));
  const snapshot={run:observedRun,jobs:observedJobs,claims,clock:freshClock};
  const boundary=checkExact000FreshGrantBoundary(snapshot,ready,
   {run_id:rid,run_attempt:attempt,job_id:job.id,source_commit:commit,branch,validation_clock_unix_seconds:now,
    claim_bindings:claimBindings,scope_event_seq:scopeEvent.seq,final_grant_binding_sha256:checked.final_grant_binding_sha256},
   phase,grantRecord,beforePost);
  const identityChecks=[];
  readinessIdentity(ready,expected,seedBody,manifest,K,validationIntegrity,canon,boundary.conservative_now_unix_seconds,
   (ok,name)=>{identityChecks.push({name,pass:!!ok});require(ok,"Fresh original readiness identity: "+name);});
  evidence(phase+"_fresh_grant_boundary",{...boundary,original_readiness_identity_checks:identityChecks});
  return boundary;
 }
 const beforeGrant=await observeFreshGrantBoundary("BEFORE_GRANT");

 const grantEvent=evidence("actual_final_grant_event",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager257-hosted-exact000-"+rid+"-a"+attempt+"-final-grant-"+ready.public_readiness_nonce,kind:"message",target:"all",replyTo:sc(decision).event.seq,
  subject:"257: exact000 one-module final grant",
  text:"Root257 grants the exact reviewed000 scope for actual run "+rid+" / attempt "+attempt+" / job "+job.id+" / attempt_id "+ready.attempt_id+". Resolved final_grant_binding SHA256 "+checked.final_grant_binding_sha256+". Readiness SHA256 "+checked.readiness_sha256+"; census SHA256 "+ready.fresh_census_sha256+"; distinct actual executable-review SHA256 "+checked.independent_executable_review_sha256+". Root validated "+checked.check_count+" original DATA/source/input/readiness predicates, including42 actual DATA guards and full preflight/cleanup. Source-owner allocation "+K.NATIVE_ALLOCATION_EVENT+", priority9333, completed current90 checked"+prior.checked_event.seq+" and cleanup9378 remain separately authenticated. Scope83 original copied inputs, one HistoryCut module, two full14-argument endpoints,28 total audit arguments and3 stages. Compile, official SAME-object replay and full imported type/axiom audit are required. No accepted proof is rebuilt, replayed or re-audited. Shared1190-second proof+5-second cleanup,1CPU8GiB1thread and original outer/export bounds are unchanged. Only this current run/census/nonce/33-field binding is authorized. Preserve all partial-failure output and original cleanup records. No theorem acceptance or original196 decision is claimed.",
  verification:{status:"unverified",log:"Fresh exact execution authorization after independent actual readiness/executable-guard review; native results pending."}}));
 await observeFreshGrantBoundary("BEFORE_DELIVERY",sc(grantEvent).event,beforeGrant);
 evidence("readiness_integrity_cache",validationIntegrity.cacheReceipt());
 validationIntegrity.clearCache();
 const delivery={schema:"manager181-hosted-prefix83-public-grant-delivery-v1",actual_hosted_run:ready.actual_hosted_run,attempt_id:ready.attempt_id,public_readiness_nonce:ready.public_readiness_nonce,readiness_sha256:checked.readiness_sha256,fresh_census_sha256:ready.fresh_census_sha256,executable_review:{body:checked.independent_executable_review_body,bytes:H.utf8(checked.independent_executable_review_body).length,sha256:checked.independent_executable_review_sha256},grant:{schema:"manager257-exact000-exact1-2-final-grant-v1",binding:checked.final_grant_binding,binding_sha256:checked.final_grant_binding_sha256,event:sc(grantEvent).event}};
 const grantBody=canon(delivery);evidence("actual_grant_delivery_body",grantBody);
 const gp=evidence("grant_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"grants/"+rid+"-"+attempt+".json",message:"Deliver exact fresh prefix83 grant "+rid+"/"+attempt,content:grantBody}));
 require(!!sc(gp).commit_sha,"Actual prefix83 grant commit missing");
 progress("GRANT_DELIVERED",{run_id:rid,run_attempt:attempt,job_id:job.id,event:sc(grantEvent).event.seq,commit:sc(gp).commit_sha,root_checks:checked.check_count});
 const rb=evidence("actual_grant_literal_readback",await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:base+"grants/"+rid+"-"+attempt+".json",ref:sc(gp).commit_sha,encoding:"utf-8"}));
 require(sc(rb).content===grantBody,"Actual complete prefix83 grant readback differs");evidence("actual_grant_literal_readback_verified",true);
 return {status:"FRESH_FINAL_GRANT_DELIVERED_NATIVE_RESULT_PENDING",run_id:rid,run_attempt:attempt,job_id:job.id,grant_event:sc(grantEvent).event.seq,readiness_sha256:checked.readiness_sha256,grant_sha256:hash(grantBody),new_accepted_endpoints:0};
 } catch(error) {
 if(validationIntegrity){evidence("readiness_integrity_cache_at_failure",validationIntegrity.cacheReceipt());validationIntegrity.clearCache();}
 const result={status:"EXACT000_MONITOR_STOPPED_AT_ACTUAL_FAILURE_BOUNDARY",error_type:error?.name||"Error",message:String(error?.message||error).slice(0,1500),observed_at:new Date().toISOString(),new_accepted_endpoints:0};
 evidence("monitor_failure",result);notify(result);return result;
 }
}

async function reassembleRemaining3ReadinessParts(descriptorRaw,e,H,canon,fetchPart) {
 const MAX_LOGICAL=16*1024*1024,MAX_PART=3*1024*1024,MAX_PARTS=6,MAX_DESCRIPTOR=64*1024;
 const need=(ok,name)=>{if(!ok)throw Error("Readiness transport rejected: "+name);};
 const keys=(v,w)=>v!==null&&typeof v==="object"&&!Array.isArray(v)
  &&Object.keys(v).sort().join("|")===[...w].sort().join("|");
 const identity=s=>{if(typeof H.stringIntegrity==="function")return H.stringIntegrity(s);const b=H.utf8(s);return {bytes:b.length,sha256:H.sha256(b)};};
 const hash=s=>identity(s).sha256;
 need(typeof descriptorRaw==="string"&&identity(descriptorRaw).bytes>0
  &&identity(descriptorRaw).bytes<=MAX_DESCRIPTOR,"bounded descriptor bytes");
 const d=JSON.parse(descriptorRaw);
 need(canon(d)===descriptorRaw,"exact canonical descriptor; no duplicate fields");
 need(keys(d,["schema","encoding","repository","branch","source_commit","run_id","run_attempt",
  "readiness_repository_path","logical_readiness","part_count","parts"]),"exact descriptor field set");
 need(d.schema==="manager231-readiness-lossless-parts-v1"&&d.encoding==="utf-8"
  &&d.repository===e.repository&&d.branch===e.branch&&d.source_commit===e.source_commit
  &&d.run_id===e.run_id&&d.run_attempt===e.run_attempt&&d.readiness_repository_path===e.path,
  "exact current repository/branch/source/run/attempt/readiness path");
 need(keys(d.logical_readiness,["bytes","sha256"])&&Number.isInteger(d.logical_readiness.bytes)
  &&d.logical_readiness.bytes>0&&d.logical_readiness.bytes<=MAX_LOGICAL
  &&/^[0-9a-f]{64}$/.test(d.logical_readiness.sha256),"logical byte/hash bound");
 need(Number.isInteger(d.part_count)&&d.part_count>0&&d.part_count<=MAX_PARTS
  &&Array.isArray(d.parts)&&d.parts.length===d.part_count,"finite complete part count");
 const prefix=e.path.slice(0,-5)+".parts/"+d.logical_readiness.sha256+"/";
 let offset=0;const paths=new Set();
 for(let i=0;i<d.parts.length;i++){
  const p=d.parts[i],last=i===d.parts.length-1;
  need(keys(p,["index","offset","bytes","sha256","git_blob","path"])
   &&p.index===i&&Number.isInteger(p.offset)&&p.offset===offset
   &&Number.isInteger(p.bytes)&&p.bytes>0&&p.bytes<=MAX_PART
   &&(last||p.bytes>=MAX_PART-3)
   &&/^[0-9a-f]{64}$/.test(p.sha256)&&/^[0-9a-f]{40}$/.test(p.git_blob)
   &&p.path===prefix+String(i).padStart(4,"0")+".utf8"&&!paths.has(p.path),
   "ordered unique fixed-path bounded part "+i);
  paths.add(p.path);offset+=p.bytes;
  need(offset<=d.logical_readiness.bytes,"part offsets exceed logical body");
 }
 need(offset===d.logical_readiness.bytes,"complete no-gap logical byte coverage");
 need(typeof fetchPart==="function","immutable source reader");
 const results=await Promise.allSettled(d.parts.map(p=>fetchPart(p)));
 const bodies=[];
 for(let i=0;i<results.length;i++){
  need(results[i].status==="fulfilled","immutable part read completed "+i);
  const body=results[i].value;
  need(typeof body==="string"&&identity(body).bytes===d.parts[i].bytes
   &&hash(body)===d.parts[i].sha256,"complete part bytes/hash "+i);
  bodies.push(body);
 }
 const raw=bodies.join("");
 need(identity(raw).bytes===d.logical_readiness.bytes&&hash(raw)===d.logical_readiness.sha256,
  "complete original logical readiness bytes/hash");
 return {raw,receipt:{schema:"manager231-readiness-lossless-reassembly-v1",
  status:"PASS_TRANSPORT_BYTES_ONLY_SEMANTIC_READINESS_REVIEW_PENDING",
  descriptor_bytes:identity(descriptorRaw).bytes,descriptor_sha256:hash(descriptorRaw),
  logical_readiness:d.logical_readiness,parts:d.parts,part_count:d.part_count,
  native_calls:0,semantic_review_performed:false}};
}

function checkExact000FreshGrantBoundary(snapshot,ready,e,phase,grantEvent=null,beforePost=null) {
 const checks=[],need=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)throw Error("Fresh grant boundary rejected: "+name);};
 const rawClock=snapshot.clock?.current_time;
 need(typeof rawClock==="string"&&/^\d{4}-\d\d-\d\d \d\d:\d\d:\d\d UTC$/.test(rawClock),"authoritative second-resolution UTC clock");
 const lower=Date.parse(rawClock.replace(" UTC","Z").replace(" ","T"))/1000,now=lower+1;
 need(Number.isFinite(lower)&&lower>=e.validation_clock_unix_seconds,"clock obtained after full validation and fresh observations");
 need(phase==="BEFORE_GRANT"||phase==="BEFORE_DELIVERY","exact finite grant boundary phase");
 const run=snapshot.run,jobs=snapshot.jobs;
 need(run&&run.id===e.run_id&&run.run_attempt===e.run_attempt&&run.head_sha===e.source_commit&&run.head_branch===e.branch&&run.path===".github/workflows/manager85-isolated-data-recovery.yml"&&run.event==="push"&&run.status==="in_progress"&&run.conclusion===null,"same current active source-push run");
 need(jobs&&jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"complete sole current job response");
 const job=jobs.jobs[0];
 need(job&&job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===e.run_attempt&&job.head_sha===e.source_commit&&job.name==="recover-data"&&job.status==="in_progress"&&job.conclusion===null&&job.completed_at===null,"same active current job");
 need(Array.isArray(job.steps)&&new Set(job.steps.map(x=>x.number)).size===job.steps.length,"complete unambiguous job steps");
 const step=n=>job.steps.find(x=>x.number===n),preflight=step(10),publication=step(11),wait=step(12),native=step(13);
 need(preflight?.name==="Run prefix83 DATA guards and stage the Boolean-only active copy"&&preflight.status==="completed"&&preflight.conclusion==="success","actual preflight remains successful");
 need(publication?.name==="Publish actual prefix83 readiness and await current coordination"&&publication.status==="completed"&&publication.conclusion==="success","actual readiness publication remains successful");
 need(wait?.name==="Await the exact fresh prefix83 final grant"&&wait.status==="in_progress"&&wait.conclusion===null&&wait.completed_at===null&&Number.isFinite(Date.parse(wait.started_at))&&Date.parse(wait.started_at)<=now*1000,"host is still awaiting this grant");
 const unset=x=>x===null||x===undefined;
 need(native?.name==="Invoke the original prefix83 controller without credentials"&&["pending","queued"].includes(native.status)&&native.conclusion===null&&unset(native.started_at)&&unset(native.completed_at),"native step has not started");
 for(const [role,taskId,fence]of ["native","r88","management"].map(role=>[role,e.claim_bindings?.[role]?.task_id,e.claim_bindings?.[role]?.fence])){
  const task=snapshot.claims?.[role]?.task;
  need(typeof taskId==="string"&&taskId.length>0&&Number.isInteger(fence)&&fence>0&&task&&task.taskId===taskId&&task.agentNumber===257&&task.fence===fence&&task.status==="active"&&Number.isInteger(task.updatedAt)&&task.updatedAt<=now*1000&&Number.isInteger(task.expiresAt)&&task.expiresAt>now*1000,"fresh same-owner task fence and unexpired lease "+role);
 }
 need(ready.maximum_wait_seconds===90&&Number.isFinite(ready.deadline_unix_seconds)&&ready.deadline_unix_seconds-now>=15,"unchanged deadline with conservative fifteen-second delivery reserve");
 need(Number.isFinite(ready.fresh_census?.observed_at_unix_seconds)&&now-ready.fresh_census.observed_at_unix_seconds<=120&&now>=ready.fresh_census.observed_at_unix_seconds-1,"unchanged census freshness ceiling");
 if(phase==="BEFORE_DELIVERY"){
  need(beforePost?.phase==="BEFORE_GRANT"&&Number.isFinite(beforePost.clock_lower_bound_unix_seconds),"actual preceding before-post observation");
  need(grantEvent&&grantEvent.kind==="message"&&grantEvent.actor==="agent:257"&&grantEvent.sender?.kind==="agent"&&grantEvent.sender.number===257&&Number.isInteger(grantEvent.seq)&&grantEvent.seq>e.scope_event_seq&&grantEvent.seq!==9190&&grantEvent.replyTo===e.scope_event_seq,"fresh same-owner grant response and exact reply");
  need(Number.isInteger(grantEvent.createdAt)&&grantEvent.createdAt>=beforePost.clock_lower_bound_unix_seconds*1000&&grantEvent.createdAt<=now*1000&&grantEvent.createdAt<ready.deadline_unix_seconds*1000,"actual grant event created before the unchanged host deadline");
  need(typeof grantEvent.payload?.text==="string"&&grantEvent.payload.text.includes(e.final_grant_binding_sha256),"returned event binds the exact resolved grant");
 }else need(grantEvent===null&&beforePost===null,"no grant event exists at the before-post boundary");
 return {schema:"manager257-exact000-fresh-grant-boundary-v1",phase,clock:snapshot.clock,clock_resolution_seconds:1,clock_lower_bound_unix_seconds:lower,conservative_now_unix_seconds:now,deadline_unix_seconds:ready.deadline_unix_seconds,seconds_remaining:ready.deadline_unix_seconds-now,run_id:e.run_id,job_id:e.job_id,source_commit:e.source_commit,checks,check_count:checks.length,failed_checks:0,native_calls:0};
}
