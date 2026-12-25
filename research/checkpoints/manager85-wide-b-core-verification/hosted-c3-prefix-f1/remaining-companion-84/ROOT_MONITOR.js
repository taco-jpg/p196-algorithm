async function runHostedPrefix84RemainingCompanion1(tools,load,store,notify) {
 const repo="taco-jpg/p196-algorithm",branch="research/manager85-isolated-data-recovery";
 const base="research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/";
 const G1="p196-c3-prefix-three-terminals-native-2-9-r181",R88="p196-r88-empty-marker-one-joint-and-actual-native-2-2",MG="p196-manager85-current-ownership-verification-receipt-audit";
 const session=load("manager_join").session;
 const H=Function(load("manager85_cloud_integrity_library_source")+";return hashLibrary();")();
 const canon=Function(load("manager85_canonical_json_source")+";return canonical;")();
 const {validatePrefix83HostedReadiness:validate,prefix83ReadinessConstants:constants,prefix83LiveScopeBinding:liveScopeBinding}=Function(load("manager231_prefix84_remaining_readiness_validator_source")+";return {validatePrefix83HostedReadiness,prefix83ReadinessConstants,prefix83LiveScopeBinding};")();
 const hash=s=>H.sha256(H.utf8(s));
 const sleep=ms=>new Promise(r=>setTimeout(r,ms));
 function require(ok,msg){if(!ok)throw Error(msg);}
 function sc(r){require(r&&!r.isError,"Tool reported an error");return r.structuredContent;}
 function doc(r){const s=sc(r);require(typeof s.content==="string","Missing complete fetched body");return JSON.parse(s.content);}
 function evidence(key,v){store("manager231_prefix84_remaining1_"+key,v);return v;}
 const traces=[];let lastNotice=0;
 function progress(stage,extra={}){const p={stage,observed_at:new Date().toISOString(),...extra};traces.push(p);evidence("progress",traces);if(Date.now()-lastNotice>20000||stage==="GRANT_DELIVERED"){notify(p);lastNotice=Date.now();}}
 try {


 const candidate=load("manager231_prefix84_remaining_candidate"),attempt=1,commit=candidate?.commit_sha;
 const manifest=load("manager231_prefix84_remaining_manifest");
 require(candidate?.transport_review_passed===true&&candidate.validator_independent_review_passed===true
   &&candidate.source_repair_review_passed===true&&candidate.monitor_independent_review_passed===true
   &&candidate.native_task_id===G1&&candidate.native_fence===2,"Exact independently reviewed diagnostic candidate required");
 require(/^[0-9a-f]{40}$/.test(commit)&&/^[0-9a-f]{40}$/.test(candidate.parent_sha)
   &&/^[0-9a-f]{64}$/.test(candidate.bridge_sha256)&&/^[0-9a-f]{64}$/.test(candidate.workflow_sha256)
   &&candidate.job_name==="recover-data"&&candidate.preflight_step_name==="Run prefix83 DATA guards and stage the Boolean-only active copy"
   &&Number.isInteger(candidate.inspected_through_cursor)&&candidate.inspected_through_cursor>=8293,
   "Concrete diagnostic source and current hosted observation fields required");
 const K=constants(commit,manifest,H,canon);
 require(hash(canon(manifest))===K.INACTIVE_MANIFEST_SHA&&manifest.activation_enabled===false
   &&manifest.accepted_input_count===84&&manifest.execution_authority.native_task_id===G1
   &&manifest.execution_authority.native_fence===2&&manifest.execution_authority.native_owner_agent_number===231
   &&manifest.execution_authority.executor_agent_number===231&&manifest.execution_authority.native_allocation_event===K.NATIVE_ALLOCATION_EVENT
   &&candidate.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&K.NATIVE_ALLOCATION_EVENT===8282
   &&manifest.execution_authority.current_scope_event===null&&manifest.execution_authority.priority_order_event===null
   &&candidate.current_scope_event===null&&candidate.priority_order_event===null
   &&manifest.native_scope_sha256===K.NATIVE_SCOPE_SHA&&candidate.native_scope_sha256===K.NATIVE_SCOPE_SHA,
   "Exact fresh inactive diagnostic allocation and separately unbound live events required");
 require(manifest.targets.length===1&&manifest.targets[0].source_bytes===30358
   &&manifest.targets[0].source_sha256==="9402ff48e81f7ed3ef7f22198edeb0ecd920ee3bbcada7160cd2128e3bf3e8cc"
   &&manifest.targets[0].audit_sha256==="3095f7757f07652a96b36f881ce13f632fd74cbadc5ba5b8b35e10354bee6648"
   &&manifest.new_module_count===1&&manifest.endpoint_count===5&&manifest.new_native_stage_count_max===3
   &&manifest.same_witness_contract.explicit_argument_count===28
   &&manifest.accepted_imports.length===84&&manifest.accepted_imports[83].source_bytes===143889
   &&manifest.accepted_imports[83].source_sha256==="ae70bd7d34aeb8f191bb192da6b5fd1d2c5f1486237bf589c46e6607ea6b9f32"
   &&manifest.accepted_imports[83].object_bytes===8129992
   &&manifest.accepted_imports[83].object_sha256==="b0a26581b05ee70a1c00bf57fa7f27571898e6753bb917ecbf02ad4eab4c65b4"
   &&manifest.accepted_prefix.repeat_compile_or_replay===false
   &&manifest.accepted_prefix.checked_acceptance_event===candidate.accepted_first_checked_event
   &&candidate.accepted_first_checked_event===8260
   &&candidate.source_allocation_amendment_event===8293
   &&manifest.source_allocation_amendment.amendment_event===8293
   &&manifest.source_allocation_amendment.resolved_record.sha256==="8dc35ac166db40241868e2cb6820dd574aa374ecad44733591f06ce6dfc9da2b"
   &&K.NATIVE_SCOPE_SHA==="790ceaa11c7df7e1a2490c9263cd8130fb8eae104a33666b127e7f09bbe3c249",
   "Exact reviewed remaining companion and checked original first input required; no first reproof");
 const completionCheckpointRaw=load("manager231_prefix84_uniform_completion_checkpoint_body");
 require(typeof completionCheckpointRaw==="string"&&H.utf8(completionCheckpointRaw).length===65755
   &&hash(completionCheckpointRaw)==="8e4dbcad47e887c88f891c92448ce2ee9c021345459ccb84c0cddfeabab9b463",
   "Complete immutable V21 Uniform-completion checkpoint bytes required");
 const completed=JSON.parse(completionCheckpointRaw)?.current_claims?.uniform_completed;
 const completion={schema:"manager231-prefix84-restored-uniform-completion-evidence-v1",
   provenance:"RESTORED_IMMUTABLE_CHECKPOINT_NOT_A_SERVICE_RESPONSE",
   checkpoint:{git_blob:"ee79a8e6a2d7ce4b8314075f43f899ded9b6a5f8",bytes:65755,
     sha256:"8e4dbcad47e887c88f891c92448ce2ee9c021345459ccb84c0cddfeabab9b463"},
   original_record_path:"current_claims.uniform_completed",original_task:completed};
 require(completed?.taskId==="p196-c4-uniform-v2-native-2-6-r85"&&completed.agentNumber===181&&completed.fence===3
   &&completed.status==="completed"&&completed.resultEventId===7661,"Actual accepted Uniform foundation missing");
 const prior=manifest.predecessor;
 require(prior.start_event.seq===7641&&prior.release_event.seq===7652&&prior.checked_acceptance_event.seq===7661
   &&prior.checked_acceptance_event.actor==="agent:181"&&prior.checked_acceptance_event.kind==="result"
   &&prior.checked_acceptance_event.payload.verification.status==="checked"
   &&prior.terminal_metadata_sha256==="3bfa6f065930a25ab9147f31a040efcbe807671ab5635f6b726ddee08107f547",
   "Exact accepted Uniform foundation retained separately from latest operational cleanup");
 require(manifest.operational_predecessor&&candidate.operational_predecessor_release_event===8254
   &&candidate.operational_predecessor_handoff_sha256==="ba2aa1ef8a48f1013ce70211ad88d97de68c46a1247719f4c1ed7191c63a63e5"
   &&candidate.previous_failure_capsule_sha256==="8b71082e30b1848ddb7b3f7458873bc5c8784bbdb63355d8143c964e34bb0170",
   "Latest original partial-pair cleanup and separate checked first acceptance required");
 require(hash(load("manager231_prefix84_remaining_readiness_validator_source"))===candidate.validator_sha256
   &&hash(load("manager231_prefix84_remaining_monitor_source"))===candidate.monitor_sha256
   &&/^[0-9a-f]{64}$/.test(candidate.corrective_independent_review_sha256),
   "Exact independently reviewed validator and diagnostic monitor required");
 const activation=load("manager231_prefix84_remaining_activation_actual");
 require(activation?.status==="ACTUAL_PREFIX84_REMAINING_SOURCE_CAS_AND_REF_READBACK"
   &&activation.commit_sha===commit&&activation.parent_sha===candidate.parent_sha
   &&activation.force===false&&activation.full_tree_verified===true&&activation.actual_ref_readback===true,
   "Root's actual reviewed source activation receipt required; monitor cannot dispatch or retry");
 require(!load("manager231_prefix84_remaining1_monitor_started"),"Diagnostic monitor already started; inspect original state");
 function originalEvent(value){if(value?.structuredContent)value=value.structuredContent;if(value?.event)value=value.event;return value;}
 const predecessor=load("manager231_prefix84_operational_predecessor");
 const terminal=originalEvent(load("manager231_prefix84_terminal_observation_event"));
 const release=originalEvent(load("manager231_prefix84_terminal_release_event"));
 const checkedFirst=originalEvent(load("manager231_prefix84_first_checked_event"));
 require(predecessor?.terminal_observation_event===8253&&predecessor.terminal_release_event===8254
   &&predecessor.spent_final_grant_event===8235&&predecessor.actual_attempt_id==="prefix83_gh51840935001_a1_56db6d42"
   &&predecessor.original_outer?.sha256==="ba2aa1ef8a48f1013ce70211ad88d97de68c46a1247719f4c1ed7191c63a63e5",
   "Actual original partial-pair8253/release8254 and spent8235 required");
 require(terminal?.seq===8253&&terminal.actor==="agent:181"&&terminal.replyTo===8235
   &&release?.seq===8254&&release.actor==="agent:181"&&release.replyTo===8253
   &&manifest.operational_predecessor.terminal_observation_event.seq===8253
   &&hash(canon(manifest.operational_predecessor.terminal_observation_event))===hash(canon(terminal))
   &&hash(canon(manifest.operational_predecessor.release_event))===hash(canon(release)),
   "Complete genuine partial-pair terminal/release bodies must match the reviewed manifest");
 require(checkedFirst?.seq===8260&&checkedFirst.actor==="agent:181"&&checkedFirst.kind==="result"
   &&checkedFirst.replyTo===8254&&checkedFirst.payload?.verification?.status==="checked"
   &&hash(canon(checkedFirst))===manifest.accepted_prefix.checked_acceptance_record.sha256,
   "Genuine original8260 checked first1/4 acceptance must remain historical181 evidence");
 require(commit!=="77fb999c70399302dfba7e6e141b5f604b41e838"
   &&candidate.source_repair_review_sha256==="ec379a39440686956999d2ed197088805eb9fd6a185bbe28d29e2f71a77e3166",
   "Fresh reviewed remaining source commit and full247 repair review required; no old-run retry");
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
  progress("WAITING_FRESH_PREFIX84_REMAINING_PUSH_RUN",{commit});
  await sleep(2000);
 }
 require(Number.isSafeInteger(rid)&&rid!==51828435196&&rid!==51834006376&&rid!==51840935001,"A unique fresh exact20 source-push run is required; old native and DATA-reader runs are excluded");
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
   require(job.run_id===rid&&job.head_sha===commit&&job.id!==160169291561&&job.id!==160173890904&&job.id!==160231396302&&job.id!==160237892539&&job.id!==160249140367&&job.id!==160271286436,"Wrong fresh exact20 prefix83 job identity");
   evidence("actual_job_id",job.id);
   const ps=job.steps?.find(x=>x.name===candidate.preflight_step_name);
   if(ps?.status==="completed"&&ps.conclusion==="success"){preflightPassed=true;break;}
   require(job.status!=="completed"&&!(ps?.status==="completed"),"Prefix83 ended before successful preflight");
  }else require(run.status!=="completed","Prefix83 run completed without its expected job");
  progress("WAITING_ACTUAL_PREFIX83_PREFLIGHT",{run_id:rid,job_id:job?.id,current_steps:job?.steps?.filter(x=>x.status==="in_progress").map(x=>({number:x.number,name:x.name}))});
  await sleep(2000);
 }
 require(preflightPassed,"Actual prefix83 preflight not completed in bounded wait");
 const gr=evidence("prefix83_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:G1,fence:2}));
 const rr=evidence("r88_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:R88,fence:6}));
 require(sc(gr).task.taskId===G1&&sc(gr).task.agentNumber===231&&sc(gr).task.fence===2&&sc(gr).task.status==="active","Prefix83 current claim mismatch");
 require(sc(rr).task.taskId===R88&&sc(rr).task.agentNumber===231&&sc(rr).task.fence===6&&sc(rr).task.status==="active","Parked R88 current claim mismatch");
 const mr=evidence("management_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:MG,fence:10}));
 require(sc(mr).task.taskId===MG&&sc(mr).task.agentNumber===231&&sc(mr).task.fence===10&&sc(mr).task.status==="active","Current management claim mismatch");
 store("manager231_prefix84_native_claim_current",gr);store("manager231_prefix84_parked_r88_claim_current",rr);store("manager231_prefix84_management_claim_current",mr);
 const sync1=evidence("fresh_scope_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:candidate.inspected_through_cursor,limit:100}));
 require(!sc(sync1).hasMore,"Fresh scope sync was not completely read");


 const actualDataRun={repository:repo,branch,commit,run_id:String(rid),run_attempt:String(attempt)};
 const liveBinding=liveScopeBinding(manifest,K,actualDataRun),liveBindingBody=canon(liveBinding),liveBindingSHA=hash(liveBindingBody);
 evidence("actual_live_scope_binding",{binding:liveBinding,body:liveBindingBody,sha256:liveBindingSHA});
 const decision=evidence("scope_decision",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager231-hosted-prefix84-remaining-"+rid+"-a"+attempt+"-current-scope",kind:"message",target:"all",replyTo:candidate.native_allocation_event,
  subject:"231: remaining84 preflight passed; fresh current scope and priority",
  text:"Actual remaining-companion run "+rid+" / attempt "+attempt+" / job "+job.id+" / source "+commit+" completed unchanged DATA95 recovery, fresh exact77+6 original83 host admission, original accepted-first pair restoration, and current84 preparation/guards. Root231 holds the same overall task at fence2, management fence10 and parked R88 fence6. Under "+liveBinding.queue_selector+", select only "+G1+"; overlapping new allocations=[]. Accepted Uniform7661/release7652 remains the foundation. Latest operational predecessor is the partial pair observed8253 and released8254, with original outer SHA256ba2aa1ef8a48f1013ce70211ad88d97de68c46a1247719f4c1ed7191c63a63e5. First1/4 is checked by genuine8260 and reused as an original source/object input. Scope84 inputs,1 remaining companion,5 full endpoints,28 audit arguments,max3 native stages; no first-module rebuild/replay/audit or other old dependency work. Source allocation8282 plus explicit amendment8293 and scope "+candidate.native_scope_sha256+" remain exact. This genuine current231 event establishes current_scope and priority_order for "+liveBinding.schema+". Exact live binding SHA256 "+liveBindingSHA+". Complete live binding: "+liveBindingBody+". This decision concerns only root231's owned queue; historical6851 remains UNKNOWN. It does not grant execution. Actual readiness, independent executable guards and a fresh final grant remain required.",
  verification:{status:"unverified",log:"Fresh actual prefix83 task, scope and priority only; no native grant or new proof acceptance."}}));
 const scopeEvent=sc(decision).event;
 require(scopeEvent.actor==="agent:231"&&scopeEvent.sender?.kind==="agent"&&scopeEvent.sender.number===231
   &&scopeEvent.kind==="message"&&Number.isInteger(scopeEvent.seq)&&scopeEvent.seq>candidate.source_allocation_amendment_event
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
  session,requestId:"manager231-hosted-prefix84-remaining-"+rid+"-a"+attempt+"-final-grant-"+ready.public_readiness_nonce,kind:"message",target:"all",replyTo:sc(decision).event.seq,
  subject:"231: exact remaining-companion final grant",
  text:"Root231 grants the exact reviewed remaining-companion scope for actual run "+rid+" / attempt "+attempt+" / job "+job.id+" / attempt_id "+ready.attempt_id+". Resolved final_grant_binding SHA256 "+checked.final_grant_binding_sha256+". Actual readiness SHA256 "+checked.readiness_sha256+"; census SHA256 "+ready.fresh_census_sha256+"; independent executable-review SHA256 "+checked.independent_executable_review_sha256+". Root validated "+checked.check_count+" exact readiness/DATA/source/input/binding checks. Controller "+ready.controller_sha256+"; active manifest "+ready.active_manifest_sha256+"; inactive manifest "+ready.reviewed_inactive_manifest_sha256+". Actual source allocation8282 and narrow amendment8293; genuine current scope/priority event "+scopeEvent.seq+"; live binding "+liveBindingSHA+". Latest release8254 and checked first8260 remain distinct from accepted Uniform7661. Scope84 exact inputs,1 remaining module,5 full endpoints,28 audit arguments,max3 stages. Selected companion is30358B/9402ff48e81f7ed3ef7f22198edeb0ecd920ee3bbcada7160cd2128e3bf3e8cc, with the unchanged full5-endpoint audit and247-check source review. The accepted first143889B/ae70 source and8129992B/b0a object are immutable inputs and receive no new compile/replay/audit. Original1CPU/8GiB/1190s-per-module/5s-cleanup limits and native engine remain unchanged. The outer differs only by its independently reviewed COMMON_SHA pin; all process/cleanup statements and20853 gate cap remain exact. Preserve complete original resource/terminal records, including failure. Compile, official SAME-object replay and full intended-type/axiom audit remain required for companion acceptance. Only this fresh run/census/nonce/33-field binding is granted; no concurrent R88 allocation. Historical6851 remains UNKNOWN. No new theorem acceptance or original196 resolution is claimed.",
  verification:{status:"unverified",log:"Fresh exact execution authorization after independent actual readiness/executable-guard review; native results pending."}}));
 const delivery={schema:"manager181-hosted-prefix83-public-grant-delivery-v1",actual_hosted_run:ready.actual_hosted_run,attempt_id:ready.attempt_id,public_readiness_nonce:ready.public_readiness_nonce,readiness_sha256:checked.readiness_sha256,fresh_census_sha256:ready.fresh_census_sha256,executable_review:{body:checked.independent_executable_review_body,bytes:H.utf8(checked.independent_executable_review_body).length,sha256:checked.independent_executable_review_sha256},grant:{schema:"manager181-prefix84-remaining-companion-exact1-5-final-grant-v1",binding:checked.final_grant_binding,binding_sha256:checked.final_grant_binding_sha256,event:sc(grantEvent).event}};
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
