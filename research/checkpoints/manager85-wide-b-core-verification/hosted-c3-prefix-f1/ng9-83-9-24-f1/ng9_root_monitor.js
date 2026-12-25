async function runHostedNg9NineModule1(tools,load,store,notify) {
 const repo="taco-jpg/p196-algorithm",branch="research/manager85-isolated-data-recovery";
 const base="research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/ng9-83-9-24-f1/";
 const G1="p196-c3-nongrowing-bit-classification-native-9-24-r231",R88="p196-r88-empty-marker-one-joint-and-actual-native-2-2",MG="p196-manager85-current-ownership-verification-receipt-audit";
 const session=load("manager_recovery_join").session;
 const H=Function(load("manager85_cloud_integrity_library_source")+";return hashLibrary();")();
 const canon=Function(load("manager85_canonical_json_source")+";return canonical;")();
 const {validatePrefix83HostedReadiness:validate,prefix83ReadinessConstants:constants,prefix83LiveScopeBinding:liveScopeBinding}=Function(load("manager231_ng9_readiness_validator_source")+";return {validatePrefix83HostedReadiness,prefix83ReadinessConstants,prefix83LiveScopeBinding};")();
 const hash=s=>H.sha256(H.utf8(s));
 const sleep=ms=>new Promise(r=>setTimeout(r,ms));
 function require(ok,msg){if(!ok)throw Error(msg);}
 function sc(r){require(r&&!r.isError,"Tool reported an error");return r.structuredContent;}
 function doc(r){const s=sc(r);require(typeof s.content==="string","Missing complete fetched body");return JSON.parse(s.content);}
 function evidence(key,v){store("manager231_ng9_attempt1_"+key,v);return v;}
 const traces=[];let lastNotice=0;
 function progress(stage,extra={}){const p={stage,observed_at:new Date().toISOString(),...extra};traces.push(p);evidence("progress",traces);if(Date.now()-lastNotice>20000||stage==="GRANT_DELIVERED"){notify(p);lastNotice=Date.now();}}
 try {


 const candidate=load("manager231_ng9_candidate"),attempt=1,commit=candidate?.commit_sha;
 const manifest=load("manager231_ng9_manifest");
 require(candidate?.transport_review_passed===true&&candidate.validator_independent_review_passed===true
   &&candidate.source_review_passed===true&&candidate.monitor_independent_review_passed===true
   &&candidate.native_task_id===G1&&candidate.native_fence===1,"Exact independently reviewed NG9 candidate required");
 require(/^[0-9a-f]{40}$/.test(commit)&&/^[0-9a-f]{40}$/.test(candidate.parent_sha)
   &&/^[0-9a-f]{64}$/.test(candidate.bridge_sha256)&&/^[0-9a-f]{64}$/.test(candidate.workflow_sha256)
   &&candidate.job_name==="recover-data"&&candidate.preflight_step_name==="Run prefix83 DATA guards and stage the Boolean-only active copy"
   &&Number.isInteger(candidate.inspected_through_cursor)&&candidate.inspected_through_cursor>=8401,
   "Concrete NG9 source and current hosted observation fields required");
 const K=constants(commit,manifest,H,canon);
 require(hash(canon(manifest))===K.INACTIVE_MANIFEST_SHA&&manifest.activation_enabled===false
   &&manifest.accepted_input_count===83&&manifest.execution_authority.native_task_id===G1
   &&manifest.execution_authority.native_fence===1&&manifest.execution_authority.native_owner_agent_number===231
   &&manifest.execution_authority.executor_agent_number===231&&manifest.execution_authority.native_allocation_event===K.NATIVE_ALLOCATION_EVENT
   &&candidate.native_allocation_event===K.NATIVE_ALLOCATION_EVENT&&K.NATIVE_ALLOCATION_EVENT===8378
   &&manifest.execution_authority.current_scope_event===null&&manifest.execution_authority.priority_order_event===null
   &&candidate.current_scope_event===null&&candidate.priority_order_event===null
   &&manifest.native_scope_sha256===K.NATIVE_SCOPE_SHA&&candidate.native_scope_sha256===K.NATIVE_SCOPE_SHA,
   "Exact inactive source8378 allocation and separately unbound live events required");
 require(manifest.targets.length===9
   &&hash(canon(manifest.targets))==="077a5c8066d1d712dbb302a530d7d72a0429807954db187808f1475758be19d1"
   &&manifest.new_module_count===9&&manifest.endpoint_count===24&&manifest.new_native_stage_count_max===27
   &&manifest.full_audit_argument_count===262&&manifest.same_witness_contract.explicit_argument_count===262
   &&manifest.accepted_imports.length===83
   &&hash(canon(manifest.accepted_imports))==="bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e"
   &&manifest.old_dependency_builds===0&&manifest.old_dependency_replays===0
   &&manifest.historical_accepted_scopes.first_checked_event===8260
   &&manifest.historical_accepted_scopes.companion_checked_event===8353
   &&manifest.historical_accepted_scopes.first_and_companion_are_DAG_inputs===false
   &&candidate.queue_amendment_event===8401&&manifest.queue_amendment.event===8401
   &&manifest.queue_amendment.source_allocation_event===8378
   &&manifest.queue_amendment.supersedes_ordering_only_event===8365
   &&manifest.queue_amendment.native_execution_authorized===false
   &&candidate.source_review_sha256==="98c5d7fd9eeb844cd92643e422039d071f795797dad78dcec6c5e2d6226fce3c"
   &&manifest.source_reviews.existing_combined_review.sha256===candidate.source_review_sha256
   &&manifest.source_reviews.existing_source_dependency_report.sha256==="a9dd0f0153fb35838f8727d2225916acdfc50ee153997d0825081662c7685258"
   &&K.NATIVE_SCOPE_SHA==="9328008714bacdd0e8cbd0e2533ba60c68c70b42040b979f010037f6d9a31af9",
   "Exact reviewed NG9 sources/types and original83 inputs required; accepted first/companion remain history");
 const completionCheckpointRaw=load("manager231_ng9_uniform_completion_checkpoint_body");
 require(typeof completionCheckpointRaw==="string"&&H.utf8(completionCheckpointRaw).length===65755
   &&hash(completionCheckpointRaw)==="8e4dbcad47e887c88f891c92448ce2ee9c021345459ccb84c0cddfeabab9b463",
   "Complete immutable V21 Uniform-completion checkpoint bytes required");
 const completed=JSON.parse(completionCheckpointRaw)?.current_claims?.uniform_completed;
 const completion={schema:"manager231-ng9-restored-uniform-completion-evidence-v1",
   provenance:"RESTORED_IMMUTABLE_CHECKPOINT_NOT_A_SERVICE_RESPONSE",
   checkpoint:{git_blob:"ee79a8e6a2d7ce4b8314075f43f899ded9b6a5f8",bytes:65755,
     sha256:"8e4dbcad47e887c88f891c92448ce2ee9c021345459ccb84c0cddfeabab9b463"},
   original_record_path:"current_claims.uniform_completed",original_task:completed};
 require(completed?.taskId==="p196-c4-uniform-v2-native-2-6-r85"&&completed.agentNumber===181&&completed.fence===3
   &&completed.status==="completed"&&completed.resultEventId===7661,"Actual accepted Uniform foundation missing");
 const prior=manifest.historical_accepted_scopes.uniform_foundation;
 require(prior.start_event.seq===7641&&prior.release_event.seq===7652&&prior.checked_acceptance_event.seq===7661
   &&prior.checked_acceptance_event.actor==="agent:181"&&prior.checked_acceptance_event.kind==="result"
   &&prior.checked_acceptance_event.payload.verification.status==="checked"
   &&prior.terminal_metadata_sha256==="3bfa6f065930a25ab9147f31a040efcbe807671ab5635f6b726ddee08107f547",
   "Exact accepted Uniform foundation retained separately from latest operational cleanup");
 require(manifest.operational_predecessor&&candidate.operational_predecessor_release_event===8335
   &&candidate.operational_predecessor_handoff_sha256==="5983289e4f4ab47eb311c799f2468cff5f21f46e86bab9ba29bac8e4eb031b2c"
   &&candidate.operational_predecessor_sha256==="d283f2f9540450d366659d5e6211d540e67511f43e7952b5a22cc0e100a7e587"
   &&candidate.predecessor_custody_sha256==="7588f2ee8f95458e9f689f753d5f9fc5e0ab2b16a000305acdbd6d702fda14cb",
   "Original checked companion cleanup8335 and complete source/grant custody required");
 require(hash(load("manager231_ng9_readiness_validator_source"))===candidate.validator_sha256
   &&hash(load("manager231_ng9_monitor_source"))===candidate.monitor_sha256
   &&/^[0-9a-f]{64}$/.test(candidate.control_independent_review_sha256)
   &&candidate.bridge_sha256===K.BRIDGE_SHA&&candidate.workflow_sha256===K.WORKFLOW_SHA,
   "Exact independently reviewed validator, NG9 monitor, workflow and bridge required");
 const activation=load("manager231_ng9_activation_actual");
 require(activation?.status==="ACTUAL_NG9_SOURCE_CAS_AND_REF_READBACK"
   &&activation.commit_sha===commit&&activation.parent_sha===candidate.parent_sha
   &&activation.force===false&&activation.full_tree_verified===true&&activation.actual_ref_readback===true,
   "Root's actual reviewed source activation receipt required; monitor cannot dispatch or retry");
 require(!load("manager231_ng9_attempt1_monitor_started"),"NG9 monitor already started; inspect original state");
 function originalEvent(value){if(value?.structuredContent)value=value.structuredContent;if(value?.event)value=value.event;return value;}
 const predecessor=load("manager231_ng9_operational_predecessor");
 const terminal=originalEvent(load("manager231_ng9_terminal_observation_event"));
 const release=originalEvent(load("manager231_ng9_terminal_release_event"));
 const checkedPrefix=originalEvent(load("manager231_ng9_prefix_checked_event"));
 const sourceAllocation=originalEvent(load("manager231_ng9_source_allocation_event"));
 const queueAmendment=originalEvent(load("manager231_ng9_queue_amendment_event"));
 require(predecessor?.schema==="manager231-ng9-original-companion-predecessor-v1"
   &&predecessor.attempt_id==="prefix83_gh51849948985_a1_c3b65163"
   &&predecessor.observation_semantics==="ORIGINAL_EXECUTION_OBSERVED_AFTER_COMPLETION"
   &&predecessor.r88_cleanup_claimed===false
   &&predecessor.queue_selector==="ROOT231_NG9_NEXT_AFTER_CHECKED_PREFIX_ONLY"
   &&hash(canon(predecessor))===candidate.operational_predecessor_sha256
   &&canon(predecessor)===canon(manifest.operational_predecessor)
   &&predecessor.terminal_record.bytes===2698
   &&predecessor.terminal_record.sha256===candidate.operational_predecessor_handoff_sha256
   &&predecessor.authorization_record.bytes===2622
   &&predecessor.authorization_record.sha256==="aa0ee20a2708d4b73d83a140d4288c45c0cbea62210585e5619e7c13e909e4ea"
   &&predecessor.final_grant_record.bytes===11195
   &&predecessor.final_grant_record.sha256==="eaad94c6391851aee0b3915e9d0842dac9c1a06e95e87fb0edc18022fbb8e0a4",
   "Complete original companion predecessor and spent8325 grant required; no R88 cleanup inferred");
 require(terminal?.seq===8328&&terminal.actor==="agent:231"&&terminal.sender?.kind==="agent"&&terminal.sender.number===231
   &&terminal.kind==="message"&&terminal.replyTo===8325
   &&release?.seq===8335&&release.actor==="agent:231"&&release.sender?.kind==="agent"&&release.sender.number===231
   &&release.kind==="message"&&release.replyTo===8328
   &&hash(canon(manifest.operational_predecessor.terminal_observation_event))===hash(canon(terminal))
   &&hash(canon(manifest.operational_predecessor.release_event))===hash(canon(release))
   &&hash(canon(terminal))===predecessor.terminal_observation_record.sha256
   &&hash(canon(release))===predecessor.release_record.sha256,
   "Complete genuine8328 observation and8335 release bodies must match the reviewed manifest");
 require(checkedPrefix?.seq===8353&&checkedPrefix.actor==="agent:231"&&checkedPrefix.sender?.kind==="agent"&&checkedPrefix.sender.number===231
   &&checkedPrefix.kind==="result"&&checkedPrefix.replyTo===8335&&checkedPrefix.payload?.verification?.status==="checked"
   &&hash(canon(checkedPrefix))===predecessor.checked_acceptance_record.sha256
   &&canon(checkedPrefix)===canon(predecessor.checked_acceptance_event),
   "Genuine original8353 checked companion acceptance remains predecessor evidence, not an NG9 input");
 require(sourceAllocation?.seq===8378&&sourceAllocation.actor==="agent:82"&&sourceAllocation.sender?.kind==="agent"&&sourceAllocation.sender.number===82
   &&sourceAllocation.kind==="message"&&sourceAllocation.replyTo===8372
   &&hash(canon(sourceAllocation))===manifest.native_allocation_event_record.sha256
   &&queueAmendment?.seq===8401&&queueAmendment.actor==="agent:82"&&queueAmendment.sender?.kind==="agent"&&queueAmendment.sender.number===82
   &&queueAmendment.kind==="message"&&queueAmendment.replyTo===8391
   &&hash(canon(queueAmendment))===manifest.queue_amendment.event_record.sha256,
   "Genuine source-owner8378 allocation and8401 ordering amendment are required separately from future231 execution authority");
 require(commit!=="77fb999c70399302dfba7e6e141b5f604b41e838"
   &&commit!=="aa3ce3ec4e507def88199e2e35ecc72a5be54943",
   "A fresh reviewed NG9 source commit is required; no prior prefix run may be reused");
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
 require(Number.isSafeInteger(rid)&&rid!==51828435196&&rid!==51834006376&&rid!==51840935001&&rid!==51849948985,"A unique fresh NG9 source-push run is required; old native and DATA-reader runs are excluded");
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
   require(job.run_id===rid&&job.head_sha===commit&&job.id!==160169291561&&job.id!==160173890904&&job.id!==160231396302&&job.id!==160237892539&&job.id!==160249140367&&job.id!==160271286436&&job.id!==160300169734,"Wrong fresh NG9 job identity");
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
 const rr=evidence("r88_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:R88,fence:6}));
 require(sc(gr).task.taskId===G1&&sc(gr).task.agentNumber===231&&sc(gr).task.fence===1&&sc(gr).task.status==="active","Prefix83 current claim mismatch");
 require(sc(rr).task.taskId===R88&&sc(rr).task.agentNumber===231&&sc(rr).task.fence===6&&sc(rr).task.status==="active","Parked R88 current claim mismatch");
 const mr=evidence("management_claim",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session,taskId:MG,fence:10}));
 require(sc(mr).task.taskId===MG&&sc(mr).task.agentNumber===231&&sc(mr).task.fence===10&&sc(mr).task.status==="active","Current management claim mismatch");
 store("manager231_ng9_native_claim_current",gr);store("manager231_ng9_parked_r88_claim_current",rr);store("manager231_ng9_management_claim_current",mr);
 const sync1=evidence("fresh_scope_sync",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_sync({session,after:candidate.inspected_through_cursor,limit:100}));
 require(!sc(sync1).hasMore,"Fresh scope sync was not completely read");


 const actualDataRun={repository:repo,branch,commit,run_id:String(rid),run_attempt:String(attempt)};
 const liveBinding=liveScopeBinding(manifest,K,actualDataRun),liveBindingBody=canon(liveBinding),liveBindingSHA=hash(liveBindingBody);
 evidence("actual_live_scope_binding",{binding:liveBinding,body:liveBindingBody,sha256:liveBindingSHA});
 const decision=evidence("scope_decision",await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post({
  session,requestId:"manager231-hosted-ng9-"+rid+"-a"+attempt+"-current-scope",kind:"message",target:"all",replyTo:candidate.native_allocation_event,
  subject:"231: NG9 preflight passed; fresh current scope and priority",
  text:"Actual NG9 run "+rid+" / attempt "+attempt+" / job "+job.id+" / source "+commit+" completed unchanged DATA95 recovery, fresh exact77+6 original83 host admission, closed NG9 source preparation and DATA guards. Root231 holds "+G1+" at fence1, management fence10 and parked R88 fence6. Under "+liveBinding.queue_selector+", select only "+G1+"; overlapping new allocations=[]. Source-owner82 ordering amendment8401 supersedes only ordering8365: NG9 is next when reviewed controls and current authority are ready; R88 follows actual NG9 cleanup. No earlier R88 cleanup is inferred. Accepted Uniform7661/release7652 remains historical foundation. Latest operational predecessor is the completed companion observed8328, released8335 and checked8353, with original outer SHA2565983289e4f4ab47eb311c799f2468cff5f21f46e86bab9ba29bac8e4eb031b2c and separately retained spent8325 grant. The8328 event was observed after completion. Scope83 original inputs,9 targets,24 full endpoints,262 audit arguments,max27 native stages; accepted first8260 and companion8353 are not DAG inputs and receive no new compile/replay/audit. Source allocation8378, ordering amendment8401 and scope "+candidate.native_scope_sha256+" remain exact. This genuine current231 event establishes current_scope and priority_order for "+liveBinding.schema+". Exact live binding SHA256 "+liveBindingSHA+". Complete live binding: "+liveBindingBody+". This decision concerns only root231's owned queue; historical6851 remains UNKNOWN. It does not grant execution. Actual readiness, independent executable guards and a fresh final grant remain required.",
  verification:{status:"unverified",log:"Fresh actual prefix83 task, scope and priority only; no native grant or new proof acceptance."}}));
 const scopeEvent=sc(decision).event;
 require(scopeEvent.actor==="agent:231"&&scopeEvent.sender?.kind==="agent"&&scopeEvent.sender.number===231
   &&scopeEvent.kind==="message"&&Number.isInteger(scopeEvent.seq)&&scopeEvent.seq>candidate.queue_amendment_event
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
  session,requestId:"manager231-hosted-ng9-"+rid+"-a"+attempt+"-final-grant-"+ready.public_readiness_nonce,kind:"message",target:"all",replyTo:sc(decision).event.seq,
  subject:"231: exact NG9 final grant",
  text:"Root231 grants the exact reviewed NG9 scope for actual run "+rid+" / attempt "+attempt+" / job "+job.id+" / attempt_id "+ready.attempt_id+". Resolved final_grant_binding SHA256 "+checked.final_grant_binding_sha256+". Actual readiness SHA256 "+checked.readiness_sha256+"; census SHA256 "+ready.fresh_census_sha256+"; independent executable-review SHA256 "+checked.independent_executable_review_sha256+". Root validated "+checked.check_count+" exact readiness/DATA/source/input/binding checks. Controller "+ready.controller_sha256+"; active manifest "+ready.active_manifest_sha256+"; inactive manifest "+ready.reviewed_inactive_manifest_sha256+". Actual source allocation8378 and explicit ordering amendment8401; genuine current scope/priority event "+scopeEvent.seq+"; live binding "+liveBindingSHA+". Latest release8335 and checked companion8353 remain distinct from accepted first8260 and Uniform7661. Scope83 exact original inputs,9 new modules,24 full endpoints,262 audit arguments,max27 stages. Existing combined source review and exact topological source/type table remain source-only evidence; no old input, accepted first or companion is rebuilt or replayed. Original1CPU/8GiB/1190s-per-module/5s-cleanup limits and native engine remain unchanged. The independent3000s outer deadline is an additional total bound, with original60s grace/10s forced reap/15s pipe bounds; partial successful prefixes and all failure output must be preserved. There is no assertion that all27 stages finish. The outer differs only by its independently reviewed COMMON_SHA pin; all process/cleanup statements and20853 gate cap remain exact. Compile, official SAME-object replay and full intended-type/axiom audit remain required for each accepted module. Preserve original resource/terminal records; markers do not establish theorem acceptance. Only this fresh run/census/nonce/33-field binding is granted; no concurrent R88 allocation. R88 follows genuine NG9 cleanup under8401. Historical6851 remains UNKNOWN. No new theorem acceptance or original196 resolution is claimed.",
  verification:{status:"unverified",log:"Fresh exact execution authorization after independent actual readiness/executable-guard review; native results pending."}}));
 const delivery={schema:"manager181-hosted-prefix83-public-grant-delivery-v1",actual_hosted_run:ready.actual_hosted_run,attempt_id:ready.attempt_id,public_readiness_nonce:ready.public_readiness_nonce,readiness_sha256:checked.readiness_sha256,fresh_census_sha256:ready.fresh_census_sha256,executable_review:{body:checked.independent_executable_review_body,bytes:H.utf8(checked.independent_executable_review_body).length,sha256:checked.independent_executable_review_sha256},grant:{schema:"manager231-ng9-exact9-24-final-grant-v1",binding:checked.final_grant_binding,binding_sha256:checked.final_grant_binding_sha256,event:sc(grantEvent).event}};
 const grantBody=canon(delivery);evidence("actual_grant_delivery_body",grantBody);
 const gp=evidence("grant_publication",await tools.mcp__codex_apps__github_create_file({repository_full_name:repo,branch,path:base+"grants/"+rid+"-"+attempt+".json",message:"Deliver exact fresh prefix83 grant "+rid+"/"+attempt,content:grantBody}));
 require(!!sc(gp).commit_sha,"Actual prefix83 grant commit missing");
 progress("GRANT_DELIVERED",{run_id:rid,run_attempt:attempt,job_id:job.id,event:sc(grantEvent).event.seq,commit:sc(gp).commit_sha,root_checks:checked.check_count});
 const rb=evidence("actual_grant_literal_readback",await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:base+"grants/"+rid+"-"+attempt+".json",ref:sc(gp).commit_sha,encoding:"utf-8"}));
 require(sc(rb).content===grantBody,"Actual complete prefix83 grant readback differs");evidence("actual_grant_literal_readback_verified",true);
 return {status:"FRESH_FINAL_GRANT_DELIVERED_NATIVE_RESULT_PENDING",run_id:rid,run_attempt:attempt,job_id:job.id,grant_event:sc(grantEvent).event.seq,readiness_sha256:checked.readiness_sha256,grant_sha256:hash(grantBody),new_accepted_endpoints:0};
 } catch(error) {
 const result={status:"NG9_MONITOR_STOPPED_AT_ACTUAL_FAILURE_BOUNDARY",error_type:error?.name||"Error",message:String(error?.message||error).slice(0,1500),observed_at:new Date().toISOString(),new_accepted_endpoints:0};
 evidence("monitor_failure",result);notify(result);return result;
 }
}
