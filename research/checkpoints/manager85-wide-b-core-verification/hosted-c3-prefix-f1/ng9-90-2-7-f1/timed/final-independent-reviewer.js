async function reviewTimedMonitor(I) {
 const H=Function(I.hash_preimage+";return hashLibrary();")(),canon=Function(I.canonical_preimage+";return canonical;")();
 const checks=[],models=[],failures=[];
 const ok=(name,value,detail=null)=>{const row={name,pass:!!value};if(detail!==null)row.detail=detail;checks.push(row);if(!value)failures.push(row);};
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:H.gitBlob(s)});
 const eq=(a,b)=>canon(a)===canon(b),count=(s,a)=>a.length?s.split(a).length-1:0;
 const assert=(v,m)=>{if(!v)throw Error(m);};
 for(const [name,p]of Object.entries(I.pins)){const s=I[name];assert(typeof s==="string","Missing complete source "+name);ok("complete literal identity "+name,eq(pin(s),p));}
 const d=JSON.parse(I.source_delta),w=JSON.parse(I.workflow_delta),peer=JSON.parse(I.peer_cache_review);
 ok("monitor full preimage equals prior reviewed source",d.monitor.before===I.old_monitor);
 ok("monitor full postimage equals frozen current source",d.monitor.after===I.monitor);
 ok("helper full preimage equals prior reviewed helper",d.integrity.before===I.old_helper);
 ok("helper full postimage equals frozen current helper",d.integrity.after===I.helper);
 ok("exact helper addition preserves complete prior prefix",I.helper===I.old_helper+d.integrity.appendix);
 let forward=I.old_monitor;
 for(const [i,g]of d.monitor.groups.entries()){ok("monitor forward exact count "+i,count(forward,g.before)===g.count,{label:g.label});forward=forward.split(g.before).join(g.after);}
 forward+=d.monitor.appendix;ok("whole monitor forward equality",forward===I.monitor);
 let inverse=I.monitor;ok("monitor exact terminal appendix",inverse.endsWith(d.monitor.appendix));inverse=inverse.slice(0,-d.monitor.appendix.length);
 for(const [i,g]of [...d.monitor.groups].reverse().entries()){ok("monitor inverse exact count "+i,count(inverse,g.after)===g.count,{label:g.label});inverse=inverse.split(g.after).join(g.before);}
 ok("whole monitor inverse equality",inverse===I.old_monitor);
 ok("monitor group count finite and exact",d.monitor.groups.length===21);
 ok("all old namespace instances renamed",count(I.old_monitor,"manager257_ng9_remaining2_export2_")===19&&count(I.monitor,"manager257_ng9_remaining2_timed_")===19&&count(I.monitor,"manager257_ng9_remaining2_export2_")===0);
 ok("fresh entry and preserved session source",I.monitor.startsWith("async function runHostedNg9Remaining2TimedAttempt1(")&&I.monitor.includes('load("manager_successor_join").session'));
 ok("expired source explicitly excluded",I.monitor.includes('&&commit!=="ba04b5f980747c9bdc84fccbd29c13b2da70926e"'));
 ok("expired run explicitly excluded",I.monitor.includes("rid!==51931096580"));
 ok("expired job explicitly excluded",I.monitor.includes("job.id!==160560072775"));
 ok("expired grant explicitly excluded",I.monitor.includes("grantEvent.seq!==9190"));
 let r1Forward=I.old_r1;
 for(const [i,g]of [...d.r1.call_groups].sort((a,b)=>b.position-a.position).entries()){
  ok("R1 exact original positional span "+i,r1Forward.slice(g.position,g.position+g.before.length)===g.before);
  r1Forward=r1Forward.slice(0,g.position)+g.after+r1Forward.slice(g.position+g.before.length);
 }
 r1Forward+=d.r1.appendix;ok("cached R1 before workflow pin exact identity",eq(pin(r1Forward),d.r1.cache_only_pin));
 const wg=d.r1.workflow_group;
 ok("R1 workflow old pin unique",count(r1Forward,wg.before)===wg.count&&wg.count===1);
 r1Forward=r1Forward.split(wg.before).join(wg.after);ok("R1 exact whole forward postimage",r1Forward===I.r1);
 let r1Inverse=I.r1;ok("R1 workflow new pin unique",count(r1Inverse,wg.after)===1);r1Inverse=r1Inverse.replace(wg.after,wg.before);
 ok("R1 workflow-only inverse to peer-reviewed cache source",eq(pin(r1Inverse),d.r1.cache_only_pin));
 ok("R1 exact appended fallback",r1Inverse.endsWith(d.r1.appendix));r1Inverse=r1Inverse.slice(0,-d.r1.appendix.length);
 for(const g of [...d.r1.call_groups].sort((a,b)=>a.position-b.position)){
  ok("R1 inverse positional span "+g.position,r1Inverse.slice(g.position,g.position+g.after.length)===g.after);
  r1Inverse=r1Inverse.slice(0,g.position)+g.before+r1Inverse.slice(g.position+g.after.length);
 }
 ok("R1 whole inverse to prior reviewed source",r1Inverse===I.old_r1);
 ok("exact finite R1 projection groups",d.r1.call_groups.length===56);
 for(const role of ["enabled","disabled"]){
  const old=w.before[role],now=w.after[role],source=I["workflow_"+role];
  ok("workflow full "+role+" identity",eq(pin(old.body),{bytes:old.bytes,sha256:old.sha256,git_blob:old.git_blob})&&eq(pin(now.body),{bytes:now.bytes,sha256:now.sha256,git_blob:now.git_blob})&&source===now.body);
  ok("workflow first-line label-only forward "+role,old.body.replace(w.replacement.before,w.replacement.after)===now.body&&count(old.body,w.replacement.before)===1);
  ok("workflow label-only inverse "+role,now.body.replace(w.replacement.after,w.replacement.before)===old.body&&count(now.body,w.replacement.after)===1);
  ok("workflow executable tail unchanged "+role,old.body.slice(old.body.indexOf("\n"))===now.body.slice(now.body.indexOf("\n")));
 }
 const dl=I.workflow_disabled.split("\n"),el=I.workflow_enabled.split("\n"),diff=dl.map((line,i)=>line===el[i]?null:{index:i,before:line,after:el[i]}).filter(Boolean);
 ok("enabled workflow differs only in sole Boolean job gate",dl.length===el.length&&diff.length===1&&/false/.test(diff[0].before)&&diff[0].before.replace("false","true")===diff[0].after,diff);
 ok("final R1 binds actual enabled workflow digest",wg.after===I.pins.workflow_enabled.sha256);
 ok("workflow retains actual preflight invocation and current90 staging paths",I.workflow_enabled.includes('python3 -I -B "$BRIDGE_ROOT/prefix83_preflight.py"')&&I.workflow_enabled.includes("workflow/prefix83-preflight-result.json")&&I.workflow_enabled.includes("original89-host-admission")&&I.workflow_enabled.includes("zeroone-original"));
 const api=Function(I.r1+";return {K:prefix83FixedConstants(),identity:prefix83ReadinessIdentity};")(),oldApi=Function(I.old_r1+";return {K:prefix83FixedConstants(),identity:prefix83ReadinessIdentity};")();
 ok("all actual R1 fixed constants unchanged except workflow digest",eq(api.K,{...oldApi.K,WORKFLOW_SHA:I.pins.workflow_enabled.sha256}));
 const identityInverse=String(api.identity).replaceAll("prefix83StringIntegrity(H,s).sha256","H.sha256(H.utf8(s))").replaceAll("prefix83StringIntegrity(H,seedRaw).bytes","H.utf8(seedRaw).length");
 ok("original identity predicates exact after reviewed integrity projection inverse",identityInverse===String(oldApi.identity));
 ok("scope90/2/7/95/max6 and no old native work",eq(api.K.NATIVE_SCOPE,{accepted_first_selected_count:0,accepted_input_count:90,accepted_ng9_prefix_selected_count:6,accepted_zeroone_selected_count:1,delta6_selected_count:6,endpoint_count:7,full_audit_argument_count:95,new_module_count:2,new_native_stages_max:6,old_dependency_builds:0,old_dependency_replays:0,original95_selected_count:77}));
 ok("actual47 guard and separate executable-review constructors preserved by whole inverse",r1Inverse===I.old_r1&&I.r1.includes("executable_guard_checks_completed")&&I.r1.includes("manager257-ng9-remaining2-hosted-data-guards-v1"));
 ok("peer final cache verdict binds all exact current sources",peer.status==="PASS_SOURCE_DATA_EXACT_STRING_CACHE_WITH_FINAL_MONITOR_LINKAGE"&&I.peer_cache_review.includes(I.pins.monitor.git_blob)&&I.peer_cache_review.includes(I.pins.r1.git_blob)&&I.peer_cache_review.includes(I.pins.helper.git_blob));
 ok("historical whole3798 result retained without invocation",I.historical_equivalence.includes("3798")&&I.historical_equivalence.includes("1f05f33a01d5360926d3d5becd5d6e446d1aee4156b0d11c97442ef400cf1172"));
 const start=I.monitor.indexOf(' const t2=evidence("readiness_validation_clock"'),end=I.monitor.indexOf(" } catch(error) {",start);assert(start>=0&&end>start,"Exact postvalidation segment missing");
 const segment=I.monitor.slice(start,end),gate=I.monitor.slice(I.monitor.indexOf("function checkRemaining2FreshGrantBoundary"));
 ok("extracted segment one grant post and one Git delivery",count(segment,"serotine_private_agent_workspace_serotine_post(")===1&&count(segment,"mcp__codex_apps__github_create_file(")===1);
 ok("extracted pure gate complete frozen appendix",("\n"+gate)===d.monitor.appendix);
 ok("fresh clock follows awaited fresh provider observations",segment.indexOf("const freshClock=")>segment.indexOf("const observedJobs=")&&segment.indexOf("const observedJobs=")>segment.indexOf("await Promise.allSettled"));
 ok("first fresh boundary follows full validation",segment.indexOf("const beforeGrant=await observeFreshGrantBoundary")>segment.indexOf("const checked=validate("));
 ok("second boundary follows post return before delivery",segment.indexOf('await observeFreshGrantBoundary("BEFORE_DELIVERY"')>segment.indexOf("const grantEvent=")&&segment.indexOf('await observeFreshGrantBoundary("BEFORE_DELIVERY"')<segment.indexOf("const delivery="));
 ok("original identity rerun at conservative fresh time",segment.includes("readinessIdentity(ready,expected,seedBody,manifest,K,validationIntegrity,canon,boundary.conservative_now_unix_seconds"));
 ok("deadline90 census120 and15second reserve exact",gate.includes("ready.maximum_wait_seconds===90")&&gate.includes("ready.deadline_unix_seconds-now>=15")&&gate.includes("now-ready.fresh_census.observed_at_unix_seconds<=120"));
 ok("second-resolution clock conservatively rounded up",gate.includes("now=lower+1")&&gate.includes("clock_resolution_seconds:1"));
 ok("three exact task/fence leases checked at both boundaries",segment.includes('[["native",G1,2],["r88",R88,7],["management",MG,11]]')&&gate.includes("task.agentNumber===257")&&gate.includes("task.fence===fence")&&gate.includes("task.expiresAt>now*1000"));
 ok("failed boundary clears cache and preserves failure",I.monitor.includes('if(validationIntegrity){evidence("readiness_integrity_cache_at_failure",validationIntegrity.cacheReceipt());validationIntegrity.clearCache();}')&&I.monitor.includes('status:"NG9_MONITOR_STOPPED_AT_ACTUAL_FAILURE_BOUNDARY"'));
 const names=["tools","load","evidence","require","sc","doc","validate","readinessIdentity","rawReady","expected","seedBody","manifest","K","validationIntegrity","canon","hash","H","ready","restoredReadiness","session","G1","R88","MG","repo","branch","base","rid","attempt","job","commit","scopeEvent","decision","liveBindingSHA","progress"];
 const runSegment=Function("E","const {"+names.join(",")+"}=E;\n"+gate+"\nreturn (async function(){\n"+segment+"\n})();");
 const cases=[
  {name:"nominal16_257second_validation",seconds:16.257,post:1,git:1},
  {name:"reported48_3617_remaining_validation73seconds",seconds:73,post:0,git:0,error:"fifteen-second"},
  {name:"job_completes_during_validation",seconds:16,mutation:"job_complete",post:0,git:0,error:"same active current job"},
  {name:"run_completes_during_validation",seconds:16,mutation:"run_complete",post:0,git:0,error:"same current active source-push run"},
  {name:"native_fence_changes_during_validation",seconds:16,mutation:"fence",post:0,git:0,error:"task fence"},
  {name:"lease_expires_during_validation",seconds:16,mutation:"expired",post:0,git:0,error:"task fence"},
  {name:"claim_owner_changes_during_validation",seconds:16,mutation:"owner",post:0,git:0,error:"task fence"},
  {name:"grant_wait_finishes_during_validation",seconds:16,mutation:"wait_complete",post:0,git:0,error:"still awaiting"},
  {name:"native_step_already_started",seconds:16,mutation:"native_started",post:0,git:0,error:"native step has not started"},
  {name:"fresh_provider_observation_rejects",seconds:16,mutation:"provider_reject",post:0,git:0,error:"Both fresh current"},
  {name:"fresh_clock_is_older_than_validation_clock",seconds:16,mutation:"stale_clock",post:0,git:0,error:"clock obtained after"},
  {name:"returned_claim_is_for_another_task",seconds:16,mutation:"task",post:0,git:0,error:"task fence"},
  {name:"fresh_census_is_expired",seconds:16,censusAge:121,post:0,git:0,error:"census freshness"},
  {name:"post_returns_after_host_deadline",seconds:16,postDelay:50,post:1,git:0,error:"fifteen-second"},
  {name:"post_return_consumes_delivery_reserve",seconds:16,postDelay:18,post:1,git:0,error:"fifteen-second"},
  {name:"job_completes_while_post_is_pending",seconds:16,mutation:"job_complete",afterPost:true,post:1,git:0,error:"same active current job"},
  {name:"lease_fence_changes_while_post_is_pending",seconds:16,mutation:"fence",afterPost:true,post:1,git:0,error:"task fence"},
  {name:"returned_event_has_wrong_reply",seconds:16,eventMutation:"reply",post:1,git:0,error:"exact reply"},
  {name:"returned_event_is_expired_grant9190",seconds:16,eventMutation:"expired",scope:9000,post:1,git:0,error:"exact reply"},
  {name:"returned_event_predates_fresh_boundary",seconds:16,eventMutation:"predates",post:1,git:0,error:"created before"},
  {name:"returned_event_binds_another_digest",seconds:16,eventMutation:"digest",post:1,git:0,error:"exact resolved grant"},
  {name:"fresh_original_identity_rejects_before_post",seconds:16,identityReject:"before",post:0,git:0,error:"Fresh original readiness identity"},
  {name:"fresh_original_identity_rejects_before_delivery",seconds:16,identityReject:"after",post:1,git:0,error:"Fresh original readiness identity"},
  {name:"full_upstream_validation_rejects",seconds:16,validationReject:true,post:0,git:0,error:"MODEL full validation rejected"},
  {name:"exact_fifteen_second_conservative_reserve",seconds:33,deadlineOffset:49,postDelay:0,post:1,git:1},
  {name:"less_than_fifteen_second_conservative_reserve",seconds:33,deadlineOffset:48.999,post:0,git:0,error:"fifteen-second"}
 ];
 for(const spec of cases){
  const T0=1798279008,state={time:T0,post:0,git:0,clock:0,identity:0,cleared:0,trace:[],evidence:{},grantBody:null};
  const log=(call,detail={})=>state.trace.push({order:state.trace.length,call,virtual_unix_seconds:state.time,...detail});
  const copy=v=>JSON.parse(JSON.stringify(v)),activeMutation=()=>!!spec.mutation&&(!spec.afterPost||state.post>0);
  const roleTasks={native:["p196-c3-nongrowing-bit-classification-native-9-24-r231",2],r88:["p196-r88-empty-marker-one-joint-and-actual-native-2-2",7],management:["p196-manager85-current-ownership-verification-receipt-audit",11]};
  const rid=99000000001,jobId=99000000002,commit="a".repeat(40),branch="research/manager85-isolated-data-recovery";
  const scope=spec.scope||10000,deadline=T0+(spec.deadlineOffset===undefined?48.3617778:spec.deadlineOffset);
  const ready={schema:"MODEL_ONLY_NOT_A_HOST_RECORD",maximum_wait_seconds:90,deadline_unix_seconds:deadline,
   fresh_census:{observed_at_unix_seconds:T0-(spec.censusAge===undefined?5:spec.censusAge)},
   final_grant_binding_template:{schema:"MODEL_ONLY_NOT_AUTHORITY",independent_review_sha256:null},
   actual_hosted_run:{run_id:rid,run_attempt:1,job_id:jobId,source_commit:commit},attempt_id:"MODEL_ONLY_ATTEMPT",
   public_readiness_nonce:"MODEL_ONLY_NONCE",fresh_census_sha256:"c".repeat(64),controller_sha256:"d".repeat(64),
   active_manifest_sha256:"e".repeat(64),reviewed_inactive_manifest_sha256:"f".repeat(64)};
  const review={schema:"MODEL_ONLY_VALIDATION_CALLBACK_RESULT",executable_guard_checks_completed:true,actual_host:false};
  const reviewBody=canon(review),reviewSHA=H.sha256(reviewBody),binding={...ready.final_grant_binding_template,independent_review_sha256:reviewSHA};
  const checked={status:"PASS_ACTUAL_PREFIX83_READINESS_METADATA_NO_NEW_PROOF",check_count:1,
   independent_executable_review:review,independent_executable_review_body:reviewBody,independent_executable_review_sha256:reviewSHA,
   final_grant_binding:binding,final_grant_binding_sha256:H.sha256(canon(binding)),readiness_sha256:"1".repeat(64),
   data_values:{MODEL_ONLY:{}},successor_values:{MODEL_ONLY:{}}};
  const run=()=>({id:rid,run_attempt:1,head_sha:commit,head_branch:branch,path:".github/workflows/manager85-isolated-data-recovery.yml",event:"push",
   status:activeMutation()&&spec.mutation==="run_complete"?"completed":"in_progress",conclusion:activeMutation()&&spec.mutation==="run_complete"?"failure":null});
  const jobs=()=>{
   const j={id:jobId,run_id:rid,run_attempt:1,head_sha:commit,name:"recover-data",status:"in_progress",conclusion:null,completed_at:null,steps:[
    {number:10,name:"Run prefix83 DATA guards and stage the Boolean-only active copy",status:"completed",conclusion:"success"},
    {number:11,name:"Publish actual prefix83 readiness and await current coordination",status:"completed",conclusion:"success"},
    {number:12,name:"Await the exact fresh prefix83 final grant",status:"in_progress",conclusion:null,completed_at:null,started_at:new Date((T0-40)*1000).toISOString()},
    {number:13,name:"Invoke the original prefix83 controller without credentials",status:"pending",conclusion:null,started_at:null,completed_at:null}]};
   if(activeMutation()&&spec.mutation==="job_complete"){j.status="completed";j.conclusion="failure";j.completed_at=new Date(state.time*1000).toISOString();}
   if(activeMutation()&&spec.mutation==="wait_complete"){j.steps[2].status="completed";j.steps[2].conclusion="failure";j.steps[2].completed_at=new Date(state.time*1000).toISOString();}
   if(activeMutation()&&spec.mutation==="native_started"){j.steps[3].status="in_progress";j.steps[3].started_at=new Date(state.time*1000).toISOString();}
   return {total_count:1,jobs:[j]};
  };
  const tools=Object.freeze({
   clock__curr_time:async()=>{state.clock++;let seconds=Math.floor(state.time);if(state.clock>1&&activeMutation()&&spec.mutation==="stale_clock")seconds=T0-1;log("clock",{clock_number:state.clock,returned_unix_seconds:seconds});return {current_time:new Date(seconds*1000).toISOString().slice(0,19).replace("T"," ")+" UTC"};},
   mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew:async a=>{
    const role=Object.keys(roleTasks).find(k=>roleTasks[k][0]===a.taskId);assert(role,"Unexpected modeled task");
    const task={taskId:a.taskId,agentNumber:257,fence:a.fence,status:"active",updatedAt:Math.floor(state.time*1000),expiresAt:Math.floor((state.time+600)*1000)};
    if(activeMutation()&&role==="native"){if(spec.mutation==="fence")task.fence++;if(spec.mutation==="owner")task.agentNumber=231;if(spec.mutation==="expired")task.expiresAt=Math.floor(state.time*1000);if(spec.mutation==="task")task.taskId="MODEL_OTHER_TASK";}
    log("renew",{role});return {structuredContent:{task}};
   },
   mcp__codex_apps__github_fetch:async a=>{const isJobs=a.url.endsWith("/jobs");log(isJobs?"jobs_observation":"run_observation");if(activeMutation()&&spec.mutation==="provider_reject"&&isJobs)throw Error("MODEL provider rejection");return {structuredContent:{content:JSON.stringify(isJobs?jobs():run())}};},
   mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_post:async a=>{
    state.post++;log("grant_post_start");const createdAt=Math.floor(state.time*1000);state.time+=spec.postDelay===undefined?0.2:spec.postDelay;
    const event={kind:"message",actor:"agent:257",sender:{kind:"agent",number:257},seq:10001,replyTo:scope,createdAt,payload:{text:a.text}};
    if(spec.eventMutation==="reply")event.replyTo=scope-1;if(spec.eventMutation==="expired")event.seq=9190;if(spec.eventMutation==="predates")event.createdAt=(Math.floor(createdAt/1000)-2)*1000;if(spec.eventMutation==="digest")event.payload.text="MODEL WRONG DIGEST";
    log("grant_post_return",{returned_event:copy(event)});return {structuredContent:{event}};
   },
   mcp__codex_apps__github_create_file:async a=>{state.git++;state.grantBody=a.content;log("git_delivery");return {structuredContent:{commit_sha:"b".repeat(40)}};},
   mcp__codex_apps__github_fetch_file:async()=>{log("git_literal_readback");return {structuredContent:{content:state.grantBody}};}
  });
  const E={tools,H,canon,hash:s=>H.sha256(H.utf8(s)),require:assert,
   sc:r=>{assert(r&&!r.isError,"MODEL tool error");return r.structuredContent;},doc:r=>JSON.parse(r.structuredContent.content),
   load:key=>{assert(["manager85_original_input_recovery_contract","manager85_runtime_materialization_contract_parsed"].includes(key),"Unexpected model load");return {schema:"MODEL_ONLY_UPSTREAM_INPUT"};},
   evidence:(k,v)=>{state.evidence[k]=v;log("evidence",{key:k});return v;},progress:(stage,v)=>log("progress",{stage}),
   validate:(...args)=>{log("full_validation_start",{classification:"MODEL_ONLY_CALLBACK_NOT_R1_EXECUTION"});state.time+=spec.seconds;log("full_validation_end");if(spec.validationReject)throw Error("MODEL full validation rejected");return copy(checked);},
   readinessIdentity:(...args)=>{state.identity++;log("fresh_original_identity_callback",{now:args[7],classification:"MODEL_ONLY_CALLBACK"});const reject=spec.identityReject===(state.post?"after":"before");args[8](!reject,"MODEL_ONLY_IDENTITY_RESULT");},
   rawReady:"MODEL_ONLY",expected:{model_only:true},seedBody:"MODEL_ONLY",manifest:{model_only:true},K:{model_only:true},
   validationIntegrity:{cacheReceipt:()=>({model_only:true}),clearCache:()=>{state.cleared++;log("cache_clear");}},
   ready,restoredReadiness:{receipt:{logical_readiness:{model_only:true},descriptor_sha256:"2".repeat(64),part_count:1}},
   session:"MODEL_ONLY_NO_SESSION",G1:roleTasks.native[0],R88:roleTasks.r88[0],MG:roleTasks.management[0],
   repo:"taco-jpg/p196-algorithm",branch,base:"MODEL_ONLY/",rid,attempt:1,job:{id:jobId},commit,
   scopeEvent:{seq:scope},decision:{structuredContent:{event:{seq:scope}}},liveBindingSHA:"3".repeat(64)};
  let result=null,error=null;try{result=await runSegment(E);}catch(e){error={name:e.name,message:e.message};log("model_boundary_rejected",{message:e.message});}
  const resultOK=state.post===spec.post&&state.git===spec.git&&(spec.error?!!error&&error.message.includes(spec.error):!error&&result?.status==="FRESH_FINAL_GRANT_DELIVERED_NATIVE_RESULT_PENDING");
  const ordered=[],addOrder=(name,v)=>ordered.push({name,pass:!!v});
  const validationEnd=state.trace.findIndex(t=>t.call==="full_validation_end"),postStart=state.trace.findIndex(t=>t.call==="grant_post_start"),postReturn=state.trace.findIndex(t=>t.call==="grant_post_return"),delivery=state.trace.findIndex(t=>t.call==="git_delivery");
  const freshClocks=state.trace.filter(t=>t.call==="clock"&&t.clock_number>1);
  for(const [i,c]of freshClocks.entries()){const begin=i===0?validationEnd:postReturn,preceding=state.trace.filter(t=>t.order>begin&&t.order<c.order);addOrder("fresh_clock_"+i+"_after_three_renewals",preceding.filter(t=>t.call==="renew").length===3);addOrder("fresh_clock_"+i+"_after_complete_run_jobs",preceding.some(t=>t.call==="run_observation")&&preceding.some(t=>t.call==="jobs_observation"));}
  if(state.post){const c=freshClocks[0];addOrder("post_after_fresh_clock_and_identity",c&&c.order<postStart&&state.trace.some(t=>t.call==="fresh_original_identity_callback"&&t.order>c.order&&t.order<postStart));}
  if(state.git){const c=freshClocks[1];addOrder("delivery_after_second_fresh_clock_and_identity",c&&postReturn<c.order&&c.order<delivery&&state.trace.some(t=>t.call==="fresh_original_identity_callback"&&t.order>c.order&&t.order<delivery));addOrder("cache_cleared_before_delivery",state.trace.some(t=>t.call==="cache_clear"&&t.order<delivery));}
  if(state.post&&!state.git)addOrder("returned_post_event_retained_without_delivery",!!state.evidence.actual_final_grant_event&&state.grantBody===null);
  const pass=resultOK&&ordered.every(r=>r.pass);
  const record={name:spec.name,classification:"MODEL_ONLY_SOURCE_EXTRACTED_POSTVALIDATION_CONTROL_FLOW",input:spec,
   clock_origin_unix_seconds:T0,original_failure_deadline_unix_seconds:1798279056.3617778,synthetic_run_id:rid,synthetic_job_id:jobId,
   actual_full_validator_invocations:0,actual_monitor_invocations:0,real_provider_calls:0,real_grant_posts:0,real_git_mutations:0,
   modeled_grant_posts:state.post,modeled_git_deliveries:state.git,passed:pass,error,ordered_checks:ordered,
   exact_source_segment_pin:pin(segment),exact_pure_gate_pin:pin(gate),trace:state.trace,retained_after_post_event:state.evidence.actual_final_grant_event||null};
  models.push(record);if(!pass)failures.push({name:"ordered model "+spec.name,pass:false,detail:record});
 }
 return {schema:"manager257-current90-independent-timed-monitor-source-review-v1",
 status:failures.length?"FAIL_SOURCE_OR_ORDERED_MODEL":"PASS_SOURCE_AND_ORDERED_MODELS_NO_CURRENT_AUTHORITY",
 source_checks:checks,source_check_count:checks.length,ordered_models:models,ordered_model_count:models.length,
 positive_ordered_models:models.filter(m=>m.passed&&!m.error).length,rejecting_ordered_models:models.filter(m=>m.passed&&m.error).length,
 failed_checks:failures.length,blockers:failures,scope:{accepted_inputs:90,new_modules:2,endpoints:7,audit_arguments:95,max_stages:6},source_tuple:I.pins,
 reused_evidence:{cache_review:I.pins.peer_cache_review,historical_equivalence:I.pins.historical_equivalence,
 prior_export2_combined_review:"485a9df3cab0b25e5101ed66be38f16fee1055b8",current90_terminal_review:"04113f92aa998bc373595e18d62909b21c612a7d"},
 execution_limits:{cloud_js_source_and_models_only:true,actual_full_validator_invocations:0,actual_monitor_invocations:0,host_process_calls:0,native_calls:0,provider_original_calls:0,grant_posts:0,ref_mutations:0},
 limitations:["Models execute the exact source-extracted temporal segment and pure gate with mocked tools and explicitly modeled upstream validation/identity callbacks.",
 "The full3798 historical validator comparison and cache functional suite are reused, not repeated.",
 "This source review supplies no current host readiness, lease, final grant, native result or theorem acceptance."]};
}
