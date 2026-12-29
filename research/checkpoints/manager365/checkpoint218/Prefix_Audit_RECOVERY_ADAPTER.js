
return function makeStageCustody212(tools,load,store){
 const repo="taco-jpg/p196-algorithm",commentId=8044958808;
 const h=Function(load("manager365ChecksumHelper").content)();
 const begin="<!-- BEGIN MANAGER365 GENUINEPREFIX212 -->",end="<!-- END MANAGER365 GENUINEPREFIX212 -->";
 function U(v){while(v?.structuredContent&&typeof v.content!=="string")v=v.structuredContent;return v}
 function identity(raw){const z=h.ident(raw);return {bytes:z.bytes,sha256:z.sha256,git_blob:z.git_blob}}
 function check(ok,message){if(!ok)throw Error(message)}
 async function readBlob(sha){const r=U(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:sha}));check(typeof r.content==="string","Missing text blob "+sha);check(identity(r.content).git_blob===sha,"Blob identity mismatch "+sha);return r.content}
 async function publish(raw,label="artifact"){
  const id=identity(raw),r=U(await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:raw,encoding:"utf-8"}));
  check(r.sha===id.git_blob,"Create identity mismatch");check(await readBlob(id.git_blob)===raw,"Literal readback mismatch");
  const pub={...id,literal_readback:true,repository:repo};store("Stage212Published:"+id.git_blob,{raw,id,publication:pub,label});return pub;
 }
 async function publishCarrier(raw,label="carrier"){
  if(raw.length<=1200000)return publish(raw,label);
  const id=identity(raw),made=U(await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:raw,encoding:"utf-8"}));
  check(made.sha===id.git_blob,"Whole carrier create mismatch");
  const chunks=[];let combined="";
  for(let offset=0;offset<raw.length;offset+=900000){
   const body=raw.slice(offset,offset+900000),pub=await publish(body,label+" part "+chunks.length);
   chunks.push({ordinal:chunks.length,offset,characters:body.length,...pub});combined+=load("Stage212Published:"+pub.git_blob).raw;
  }
  check(combined===raw&&identity(combined).git_blob===id.git_blob,"Whole reconstructed readback mismatch");
  const transport=await publish(JSON.stringify({schema:"p196-stage212-complete-carrier-parts-v1",whole:id,parts:chunks,literal_reconstruction:true},null,2)+"\n",label+" transport");
  const pub={...id,literal_readback:true,repository:repo,readback_method:"complete literal chunk reconstruction",transport};
  store("Stage212Published:"+id.git_blob,{raw,id,publication:pub,label});return pub;
 }
 async function readComment(){
  const r=U(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/issues/comments/"+commentId}));
  const v=typeof r.content==="string"?JSON.parse(r.content):r;
  check(v.id===commentId&&typeof v.body==="string","Comment response mismatch");return v;
 }
 function findBlock(body){
  const a=body.indexOf(begin),b=body.indexOf(end);
  if(a<0&&b<0)return null;
  check(a>=0&&b>a&&body.indexOf(begin,a+1)<0&&body.indexOf(end,b+1)<0,"Invalid owned stage span");
  const text=body.slice(a,b+end.length),m=text.match(/P196_STAGE_INDEX_BLOB=([0-9a-f]{40})/);
  check(!!m,"Owned index locator missing");return {a,b:b+end.length,text,sha:m[1]};
 }
 async function readIndex(){
  const comment=await readComment(),block=findBlock(comment.body);
  if(!block)return {comment,index:null,id:null,block:null};
  const raw=await readBlob(block.sha),index=JSON.parse(raw);
  check(index.schema==="p196-root365-genuine-prefix-stage-index-v1","Wrong index schema");
  return {comment,index,id:identity(raw),block};
 }
 async function updateIndex(globalACT,event){
  const before=await readIndex();
  const repair=event.kind==="EXPLICIT_SOURCE_REPAIR_ACTIVATION";
  const noSpawn=event.kind==="EXPLICIT_NO_SPAWN_PREFLIGHT_RECOVERY";
  const sameObject=event.kind==="EXPLICIT_SAME_OBJECT_REPLAY_AUDIT_CONTINUATION";
  const acknowledgedNoSpawn=event.kind==="EXPLICIT_ACKNOWLEDGED_REPLAY_AUDIT_PREFLIGHT_RECOVERY";
  if(before.index && noSpawn){
   check(before.index.global_ACT.git_blob===event.previous_global_ACT.git_blob,"Preflight previous ACT mismatch");
   check(before.index.unresolved_dispatches.length===1&&before.index.unresolved_dispatches[0].stage_id==="01"&&before.index.acknowledged_stages.length===0,"Only the first unstarted stage is eligible");
   const c=JSON.parse(await readBlob(event.no_spawn_complete.git_blob)),t=JSON.parse(await readBlob(event.terminal_transport.git_blob));
   const previousACT=JSON.parse(await readBlob(event.previous_global_ACT.git_blob)),freshACT=JSON.parse(await readBlob(globalACT.git_blob));
   check(c.global_ACT.git_blob===event.previous_global_ACT.git_blob&&c.stage_id==="01","Wrong preflight capsule");
   check(c.original_started===null&&c.original_process_outcome===null&&c.original_stage_result===null&&c.new_products.length===0&&Object.keys(c.original_json_decode_errors).length===0,"Post-spawn evidence blocks recovery");
   const recordNames=["PRELAUNCH.json","STARTED.json","PROCESS_OUTCOME.json","stdout","stderr","CONTEXT_AFTER.json","DURABILITY.json","RESULT.json"];
   const pre=c.record_identities["PRELAUNCH.json"];
   check(JSON.stringify(Object.keys(c.record_identities).sort())===JSON.stringify(recordNames.slice().sort()),"Exact no-spawn record inventory required");
   check(pre!==null&&typeof pre==="object"&&Number.isInteger(pre.bytes)&&pre.bytes>0&&/^[0-9a-f]{64}$/.test(pre.sha256)&&/^[0-9a-f]{40}$/.test(pre.git_blob),"Genuine prelaunch identity required");
   check(["bytes","sha256","git_blob"].every(k=>c.records["attempt/PRELAUNCH.json"]?.identity?.[k]===pre[k])&&recordNames.slice(1).every(k=>c.record_identities[k]===null),"Incomplete no-spawn record");
   check(t.terminal===true&&t.responses.at(-1).exit_code===1&&t.responses.at(-1).output.includes("INSUFFICIENT_FREE_SPACE_BEFORE_NATIVE_STAGE")&&!t.responses.some(r=>r.output?.includes("P196_STAGE_STARTED_V1")),"No exact terminal pre-Popen disk assertion");
   for(const k of ["module","plan_git_blob","runner_git_blob","prior_selected_scope_active","prior_selected_scope_cleanup"])check(freshACT[k]===previousACT[k],"Preflight recovery changed "+k);
   for(const k of ["input","source","audit","stage_capture_script"])check(freshACT[k].git_blob===previousACT[k].git_blob,"Preflight recovery changed "+k);
   check(freshACT.authorized===true&&!!event.independent_no_spawn_review?.git_blob&&!!event.disk_cleanup?.git_blob,"Explicit reviewed no-spawn recovery required");
  }else if(before.index && repair){
   check(before.index.global_ACT.git_blob===event.previous_global_ACT.git_blob,"Repair previous activation mismatch");
   check(before.index.unresolved_dispatches.length===0,"Unknown dispatch cannot be retried");
   const last=before.index.acknowledged_stages.at(-1);
   check(last?.status==="FAILED","Only a recorded failed attempt permits explicit source repair");
   const prior=JSON.parse(await readBlob(event.previous_result.git_blob));
   const freshACT=JSON.parse(await readBlob(globalACT.git_blob));
   check(prior.status==="FAILED_OR_INCOMPLETE"&&prior.activation.git_blob===event.previous_global_ACT.git_blob,"Wrong prior original result");
   check(prior.cumulative_scope_active_seconds===last.ack.cumulative_active_seconds&&prior.cumulative_scope_cleanup_seconds===last.ack.cumulative_cleanup_seconds,"Prior result/ACK debit mismatch");
   check(freshACT.module===before.index.module&&freshACT.authorized===true,"Repair target or authority mismatch");
   check(freshACT.source.git_blob!==prior.source.git_blob&&freshACT.audit.git_blob===prior.audit.git_blob,"Repair must change source and preserve audit");
   check(freshACT.prior_selected_scope_active===prior.cumulative_scope_active_seconds&&freshACT.prior_selected_scope_cleanup===prior.cumulative_scope_cleanup_seconds,"Source repair cannot erase failed costs");
   check(!!event.source_inverse?.git_blob&&!!event.independent_source_review?.git_blob,"Repair evidence is required");
  }else if(before.index && sameObject){
   const sameId=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
   const prior=JSON.parse(await readBlob(event.previous_result.git_blob));
   const previousACT=JSON.parse(await readBlob(event.previous_global_ACT.git_blob)),freshACT=JSON.parse(await readBlob(globalACT.git_blob));
   const oldP=JSON.parse(await readBlob(previousACT.plan_git_blob)),P=JSON.parse(await readBlob(freshACT.plan_git_blob));
   const input=JSON.parse(await readBlob(freshACT.input.git_blob)),grant=JSON.parse(await readBlob(freshACT.Root_authority.git_blob));
   check(sameId(before.id,event.previous_index)&&sameId(before.index.global_ACT,event.previous_global_ACT),"Continuation previous index or ACT mismatch");
   check(before.index.unresolved_dispatches.length===0,"Unknown dispatch blocks same-object continuation");
   check(before.index.acknowledged_stages.length===2&&before.index.acknowledged_stages[0].stage_id==="01"&&before.index.acknowledged_stages[0].status==="PASS"&&before.index.acknowledged_stages[1].stage_id==="02"&&before.index.acknowledged_stages[1].status==="FAILED","Exact compilePASS/replayFAILED prefix required");
   const first=before.index.acknowledged_stages[0],last=before.index.acknowledged_stages[1],c=prior.results?.[0],r=prior.results?.[1];
   check(prior.status==="FAILED_OR_INCOMPLETE"&&prior.native_calls===2&&prior.results.length===2&&sameId(prior.activation,event.previous_global_ACT),"Wrong prior original aggregate");
   check(prior.stage_acknowledgements.length===2&&sameId(prior.stage_acknowledgements[0],first.ack_identity)&&sameId(prior.stage_acknowledgements[1],last.ack_identity)&&sameId(last.ack_identity,event.previous_ACK),"Original ACK chain mismatch");
   check(c.id==="01"&&c.kind==="compile"&&c.status==="PASS"&&c.exit_code===0&&c.limit_reason===null&&c.exception===null&&c.cleanup_error===null&&c.group_vacancy_checked===true&&c.remaining_live_group_members.length===0,"Original compile is not a clean PASS");
   check(r.id==="02"&&r.kind==="official_default_replay"&&r.status==="FAILED"&&r.exit_code===-9&&r.limit_reason==="MODULE_ACTIVE_LIMIT"&&r.exception===null&&r.cleanup_error===null&&r.group_vacancy_checked===true&&r.remaining_live_group_members.length===0&&r.output_products.length===0,"Only the measured, terminated allocation-limit replay failure is eligible");
   check(c.output_products.length===2&&prior.retained_products.length===2&&event.reused_products.length===2&&input.reuse_products.length===2,"Exact compiled pair required");
   check(c.output_products.map(x=>x.git_blob).join(",")==="cdca642eb7470e6c33c76748d03d78c516839f87,9feac2aa43c8d585386dc88a48d4ce94c59b379a","Unexpected compiled pair");
   check(c.output_products.every((x,i)=>sameId(x,prior.retained_products[i])&&sameId(x,event.reused_products[i])&&sameId(x,input.reuse_products[i]))&&sameId(r.input_identity,c.output_products[0]),"Compiled/replay/reuse object identity mismatch");
   check(prior.source.git_blob==="52a500bf4b1e545750f20d95b9ac075c88a6fa91"&&prior.audit.git_blob==="d4ec11f77c93c0528ffd1e4b1598de070981a7dd"&&sameId(freshACT.source,prior.source)&&sameId(freshACT.audit,prior.audit)&&sameId(P.source,prior.source)&&sameId(P.audit,prior.audit),"Same source and full audit are required");
   check(prior.cumulative_scope_active_seconds===449.829017026002&&prior.cumulative_scope_cleanup_seconds===0.12353768699949796&&last.ack.cumulative_active_seconds===prior.cumulative_scope_active_seconds&&last.ack.cumulative_cleanup_seconds===prior.cumulative_scope_cleanup_seconds&&r.cumulative_active_seconds===prior.cumulative_scope_active_seconds&&r.cumulative_cleanup_seconds===prior.cumulative_scope_cleanup_seconds,"Prior measured debit mismatch");
   for(const x of [P,input])check(x.charged_active_before===prior.cumulative_scope_active_seconds&&x.charged_cleanup_before===prior.cumulative_scope_cleanup_seconds,"Continuation cannot erase charged costs");
   check(freshACT.prior_selected_scope_active===prior.cumulative_scope_active_seconds&&freshACT.prior_selected_scope_cleanup===prior.cumulative_scope_cleanup_seconds&&grant.prior_active===prior.cumulative_scope_active_seconds&&grant.prior_cleanup===prior.cumulative_scope_cleanup_seconds,"ACT or grant debit mismatch");
   check(freshACT.authorized===true&&grant.authorized===true&&freshACT.module===before.index.module&&grant.module===before.index.module&&grant.issuer_manager===769&&grant.executing_worker===392,"Explicit Root continuation authority required");
   for(const key of ["taskId","agentNumber","owner","fence"])check(freshACT.task[key]===previousACT.task[key]&&grant.task[key]===freshACT.task[key]&&P.task[key]===freshACT.task[key],"Task or fence changed: "+key);
   check(freshACT.task.status==="active"&&grant.task.status==="active"&&freshACT.task.resultEventId===null&&grant.task.resultEventId===null,"Active unfinished task required");
   check(grant.continuation_mode==="replay_audit"&&freshACT.native_job_count===2&&grant.calls.compile===0&&grant.calls.default_same_object_replay===1&&grant.calls.full_imported_audit===1&&Object.keys(grant.calls).length===3,"Only the two suffix calls may be granted");
   check(grant.stop_first_failure===true&&grant.implicit_retries===false&&grant.provider_rebuilds===0&&grant.source_or_audit_edits===0&&grant.serial_native===true,"Stop, serial and no-rebuild controls required");
   check(grant.prior_original_aggregate.git_blob===event.previous_result.git_blob&&grant.prior_failed_ACK.git_blob===event.previous_ACK.git_blob&&grant.prior_index.git_blob===event.previous_index.git_blob&&grant.input.git_blob===freshACT.input.git_blob&&grant.plan.git_blob===freshACT.plan_git_blob&&grant.runner.git_blob===freshACT.runner_git_blob,"Grant must bind exact prior evidence and selected controls");
   check(input.mode==="replay_audit"&&P.continuation_mode==="replay_audit"&&P.jobs.length===2&&P.jobs.map(x=>x.id).join(",")==="02,03"&&P.jobs.map(x=>x.kind).join(",")==="official_default_replay,full_imported_audit","Only exact02/03 replay-audit suffix allowed");
   check(P.cwd==="/workspace/scratch/p196-manager365-native-recovery/genuine-prefix-replay-continuation217","Unexpected continuation directory");
   const rebase=x=>JSON.parse(JSON.stringify(x).split(oldP.cwd).join(P.cwd));
   check(JSON.stringify(P.jobs)===JSON.stringify(rebase(oldP.jobs.slice(1)))&&JSON.stringify(P.environment)===JSON.stringify(rebase(oldP.environment)),"Original argv, flags, outputs or environment changed");
   check(JSON.stringify(P.runtime)===JSON.stringify(oldP.runtime)&&JSON.stringify(P.dependency_graph)===JSON.stringify(oldP.dependency_graph)&&P.source_nodes===oldP.source_nodes&&P.source_edges===oldP.source_edges,"Runtime or source graph changed");
   const base=P.support.filter(x=>!x.reused_current_module),reuse=P.support.filter(x=>x.reused_current_module);
   check(base.length===oldP.support.length&&base.every((x,i)=>x.module===oldP.support[i].module&&x.extension===oldP.support[i].extension&&sameId(x.origin,oldP.support[i].origin)&&sameId(x.destination,oldP.support[i].destination)),"Provider context changed");
   check(reuse.length===2&&reuse.every((x,i)=>sameId(x.origin,c.output_products[i])&&sameId(x.destination,c.output_products[i])),"Prepared context omits the exact pair");
   check(oldP.bounds.module_active_seconds===450&&P.bounds.module_active_seconds===650&&P.bounds.module_cleanup_seconds===5&&P.bounds.replay_seconds===180&&P.bounds.sampled_group_rss_bytes===3221225472&&P.bounds.address_space_bytes===8589934592,"Only the explicit450-to650 allocation is allowed");
   for(const key of Object.keys(P.bounds))check(grant.bounds[key]===P.bounds[key]&&freshACT.per_target_bounds[key]===P.bounds[key],"Grant or ACT bound mismatch: "+key);
   check(!!event.controller_inverse?.git_blob&&!!event.adapter_inverse?.git_blob&&!!event.independent_control_review?.git_blob&&event.independent_prior_actual_review?.git_blob==="7ea542dd5fbe2958ce3862085401c2bd9fc4681a","Independent continuation and actual evidence required");
  }else if(before.index && acknowledgedNoSpawn){
   const sameId=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
   check(sameId(before.id,event.previous_index)&&sameId(before.index.global_ACT,globalACT)&&sameId(globalACT,event.previous_global_ACT),"Preflight recovery must retain the same exact ACT and index");
   check(before.index.acknowledged_stages.length===1&&before.index.acknowledged_stages[0].stage_id==="02"&&before.index.acknowledged_stages[0].ordinal===0&&before.index.acknowledged_stages[0].status==="PASS","Exactly one acknowledged replayPASS required");
   check(before.index.expected_stage_ids?.join(",")==="02,03"&&before.index.unresolved_dispatches.length===1&&before.index.unresolved_dispatches[0].stage_id==="03","Only the sole unstarted audit03 is eligible");
   check(!(before.index.acknowledged_preflight_recoveries||[]).some(x=>x.complete.git_blob===event.no_spawn_complete.git_blob),"The same preflight failure cannot be recovered twice");
   const ack=before.index.acknowledged_stages[0];
   check(sameId(ack.ack_identity,event.replay_ACK)&&ack.ack.cumulative_active_seconds===553.2166837920026&&ack.ack.cumulative_cleanup_seconds===0.12469721000024947,"Replay ACK or measured debit changed");
   const c=JSON.parse(await readBlob(event.no_spawn_complete.git_blob)),t=JSON.parse(await readBlob(event.terminal_transport.git_blob));
   const G=JSON.parse(await readBlob(globalACT.git_blob)),P=JSON.parse(await readBlob(G.plan_git_blob));
   const pre=JSON.parse(await readBlob(event.original_PRELAUNCH.git_blob)),authority=JSON.parse(await readBlob(event.recovery_authority.git_blob));
   const archive=JSON.parse(await readBlob(event.archive_receipt.git_blob)),nextA=JSON.parse(await readBlob(event.next_stage_authorization.git_blob));
   await readBlob(event.disk_evidence.git_blob);
   check(G.authorized===true&&G.continuation_mode==="replay_audit"&&P.continuation_mode==="replay_audit"&&P.jobs.length===2&&P.jobs[0].id==="02"&&P.jobs[1].id==="03","Exact replay-audit context required");
   check(P.source.git_blob==="52a500bf4b1e545750f20d95b9ac075c88a6fa91"&&P.audit.git_blob==="d4ec11f77c93c0528ffd1e4b1598de070981a7dd"&&sameId(c.node.source,G.source)&&sameId(c.node.audit,G.audit),"Source or full audit changed");
   check(P.support.filter(x=>x.reused_current_module).map(x=>x.origin.git_blob).join(",")==="cdca642eb7470e6c33c76748d03d78c516839f87,9feac2aa43c8d585386dc88a48d4ce94c59b379a","Same compiled pair required");
   check(c.stage_id==="03"&&sameId(c.global_ACT,globalACT)&&c.plan.git_blob===G.plan_git_blob&&JSON.stringify(c.job)===JSON.stringify(P.jobs[1]),"Wrong no-spawn target or command");
   check(c.original_started===null&&c.original_process_outcome===null&&c.original_stage_result===null&&c.new_products.length===0&&Object.keys(c.original_json_decode_errors).length===0,"Any post-spawn evidence blocks this recovery");
   const names=["PRELAUNCH.json","STARTED.json","PROCESS_OUTCOME.json","stdout","stderr","CONTEXT_AFTER.json","DURABILITY.json","RESULT.json"];
   check(JSON.stringify(Object.keys(c.record_identities).sort())===JSON.stringify(names.slice().sort())&&sameId(c.record_identities[names[0]],event.original_PRELAUNCH)&&names.slice(1).every(k=>c.record_identities[k]===null),"Only original PRELAUNCH may exist");
   check(sameId(c.records["attempt/PRELAUNCH.json"]?.identity,event.original_PRELAUNCH)&&JSON.stringify(pre.job)===JSON.stringify(P.jobs[1])&&pre.plan.git_blob===G.plan_git_blob&&sameId(pre.activation,globalACT)&&pre.spent_before===553.2166837920026&&pre.cleanup_before===0.12469721000024947,"Original prelaunch binding changed");
   check(t.terminal===true&&t.responses.at(-1).exit_code===1&&t.responses.at(-1).output.includes("INSUFFICIENT_FREE_SPACE_BEFORE_NATIVE_STAGE")&&!t.responses.some(r=>r.output?.includes("P196_STAGE_STARTED_V1"))&&t.command.cmd==="python RUN_NATIVE.py run_stage 03"&&t.command.workdir===P.cwd,"Exact terminal pre-Popen disk failure required");
   check(authority.authorized===true&&authority.issuer_manager===769&&authority.executing_worker===392&&authority.kind===event.kind&&sameId(authority.global_ACT,globalACT)&&authority.plan_git_blob===G.plan_git_blob&&authority.runner_git_blob===G.runner_git_blob,"Explicit same-G Root recovery authority required");
   for(const key of ["taskId","agentNumber","owner","fence"])check(authority.task[key]===G.task[key]&&nextA.task[key]===G.task[key],"Recovery task/fence changed: "+key);
   check(authority.task.status==="active"&&authority.task.resultEventId===null&&authority.prior_active===553.2166837920026&&authority.prior_cleanup===0.12469721000024947,"Recovery cannot reset charges");
   check(authority.calls.compile===0&&authority.calls.default_same_object_replay===0&&authority.calls.full_imported_audit===1&&Object.keys(authority.calls).length===3,"Only the unstarted audit can be dispatched");
   check(P.bounds.module_active_seconds===650&&P.bounds.module_cleanup_seconds===5&&P.bounds.replay_seconds===180,"Recovery bounds changed");
   for(const key of Object.keys(P.bounds))check(authority.bounds[key]===P.bounds[key]&&nextA.per_target_bounds[key]===P.bounds[key],"Recovery authority bound changed: "+key);
   check(sameId(authority.no_spawn_complete,event.no_spawn_complete)&&sameId(authority.terminal_transport,event.terminal_transport)&&sameId(authority.replay_ACK,event.replay_ACK)&&sameId(authority.disk_evidence,event.disk_evidence),"Recovery authority must bind exact original and disk evidence");
   check(authority.minimum_free_bytes===134217728&&authority.observed_free_bytes>=134217728&&archive.observed_free_bytes>=134217728&&sameId(archive.disk_evidence,event.disk_evidence),"Fresh Root disk evidence and measured archive-space check required");
   check(archive.status==="ARCHIVED_NO_SPAWN_ORIGINALS"&&sameId(archive.global_ACT,globalACT)&&archive.plan_git_blob===G.plan_git_blob&&sameId(archive.original_PRELAUNCH,event.original_PRELAUNCH)&&sameId(archive.original_complete,event.no_spawn_complete)&&sameId(archive.original_stage_authorization,c.stage_authorization),"Exact archived originals required");
   check(JSON.stringify(archive.moved_sources)===JSON.stringify(["attempts/03","stage_custody/stages/03","stage_authorizations/03.json","stage_authorizations/03.publication.json"])&&archive.remaining_attempt_ids.join(",")==="02"&&archive.native_calls===0,"Original03 must be preserved outside the fresh attempt slot");
   check(nextA.authorized===true&&nextA.execution_protocol==="DURABLE_ACKNOWLEDGED_STAGE_V1"&&sameId(nextA.global_ACT,globalACT)&&nextA.plan_git_blob===G.plan_git_blob&&nextA.runner_git_blob===G.runner_git_blob&&nextA.stage_id==="03"&&nextA.ordinal===1&&JSON.stringify(nextA.job)===JSON.stringify(P.jobs[1])&&sameId(nextA.previous_ack,event.replay_ACK),"Exact next audit authority required");
   check(nextA.charged_before_active===553.2166837920026&&nextA.charged_before_cleanup===0.12469721000024947&&nextA.task.status==="active","Next audit debit changed");
   check(!!event.adapter_inverse?.git_blob&&!!event.independent_no_spawn_review?.git_blob&&sameId(authority.independent_no_spawn_review,event.independent_no_spawn_review),"Independent recovery review required");
  }else if(before.index)check(before.index.global_ACT.git_blob===globalACT.git_blob,"Different target activation");
  else check(event.kind==="INITIAL_BINDING","Index must be initialized explicitly");
  const old=before.index||{schema:"p196-root365-genuine-prefix-stage-index-v1",module:"P196.Direct196Nongrowth.KFourUnitFourGenuinePrefixCore",global_ACT:globalACT,entries:[],acknowledged_stages:[],unresolved_dispatches:[],original29:"UNBOUND",P196:"UNDECIDED"};
  const next=JSON.parse(JSON.stringify(old));next.previous_index=before.id;next.sequence=old.entries.length;next.entries.push(event);
  if(repair){
   next.prior_attempts=(old.prior_attempts||[]).concat([{index:before.id,global_ACT:old.global_ACT,terminal_ack:old.acknowledged_stages.at(-1).ack_identity,original_result:event.previous_result}]);
   next.global_ACT=globalACT;next.acknowledged_stages=[];next.unresolved_dispatches=[];
  }
  if(sameObject){
   next.same_object_continuations=(old.same_object_continuations||[]).concat([{index:before.id,global_ACT:old.global_ACT,acknowledged_stages:old.acknowledged_stages,original_result:event.previous_result,reused_products:event.reused_products,prior_active:449.829017026002,prior_cleanup:0.12353768699949796,total_active:650,mode:"replay_audit"}]);
   next.global_ACT=globalACT;next.acknowledged_stages=[];next.unresolved_dispatches=[];next.expected_stage_ids=["02","03"];
  }
  if(noSpawn){
   next.preflight_recoveries=(old.preflight_recoveries||[]).concat([{index:before.id,global_ACT:old.global_ACT,complete:event.no_spawn_complete,transport:event.terminal_transport,review:event.independent_no_spawn_review,native_calls:0}]);
   next.global_ACT=globalACT;next.unresolved_dispatches=[];
  }
  if(acknowledgedNoSpawn){
   next.acknowledged_preflight_recoveries=(old.acknowledged_preflight_recoveries||[]).concat([{index:before.id,global_ACT:old.global_ACT,replay_ACK:event.replay_ACK,complete:event.no_spawn_complete,transport:event.terminal_transport,archive:event.archive_receipt,disk:event.disk_evidence,Root_authority:event.recovery_authority,review:event.independent_no_spawn_review,native_calls:0}]);
   next.unresolved_dispatches=[];
  }
  if(event.kind==="STAGE_DISPATCH_INTENT"){
   check(!next.unresolved_dispatches.length,"An earlier dispatch remains unresolved");
   check(next.acknowledged_stages.every(x=>x.status==="PASS"),"A failed stage blocks subsequent dispatch");
   check(!next.acknowledged_stages.some(x=>x.stage_id===event.stage_id),"Acknowledged stage cannot repeat");
   if(next.expected_stage_ids)check(event.stage_id===next.expected_stage_ids[next.acknowledged_stages.length],"Wrong suffix dispatch order");
   next.unresolved_dispatches.push({stage_id:event.stage_id,authority:event.authority});
  }
  if(event.kind==="STAGE_ACK"){
   check(next.unresolved_dispatches.length===1&&next.unresolved_dispatches[0].stage_id===event.stage_id,"ACK has no unique matching dispatch");
   const ar=await readBlob(event.ack.git_blob),ack=JSON.parse(ar);
   check(ack.global_ACT.git_blob===globalACT.git_blob&&ack.stage_id===event.stage_id,"ACK activation mismatch");
   check(ack.ordinal===next.acknowledged_stages.length,"Nonconsecutive ACK");
   check(ack.previous_ack?.git_blob===next.acknowledged_stages.at(-1)?.ack_identity.git_blob,"ACK predecessor mismatch");
   next.acknowledged_stages.push({stage_id:event.stage_id,ordinal:ack.ordinal,status:ack.stage_status,ack_identity:identity(ar),ack,original_stage_result:event.original_stage_result});
   next.unresolved_dispatches=[];
  }
  const raw=JSON.stringify(next,null,2)+"\n",publication=await publish(raw,"durable stage index");
  const fresh=await readComment(),freshBlock=findBlock(fresh.body);
  check((freshBlock?.sha||null)===(before.id?.git_blob||null),"Concurrent index change");
  const expectedCount=next.expected_stage_ids?.length||3;
  const state=next.unresolved_dispatches.length?"DISPATCH_UNRESOLVED":next.acknowledged_stages.some(x=>x.status!=="PASS")?"FAILED_STAGE_RETAINED_STOP":next.acknowledged_stages.length===expectedCount?(expectedCount===2?"TWO_SUFFIX_STAGES_ACKNOWLEDGED_ADMISSION_PENDING":"THREE_STAGES_ACKNOWLEDGED_ADMISSION_PENDING"):"READY_FOR_NEXT_BOUND_STAGE";
  const block=begin+"\n### Genuine-prefix verification\n\nP196_STAGE_INDEX_BLOB="+publication.git_blob+"\n\nStatus: "+state+". Acknowledged stages: "+next.acknowledged_stages.length+"/"+expectedCount+". Original29: UNBOUND. P196: UNDECIDED.\n\nExact index: https://api.github.com/repos/"+repo+"/git/blobs/"+publication.git_blob+"\n"+end;
  const wanted=freshBlock?fresh.body.slice(0,freshBlock.a)+block+fresh.body.slice(freshBlock.b):fresh.body+"\n\n"+block;
  const changed=U(await tools.mcp__codex_apps__github_update_issue_comment({repo_full_name:repo,comment_id:commentId,comment:wanted}));
  check(!changed.error&&!changed.error_code,"Comment update rejected");
  const after=await readComment();check(after.body===wanted,"Full comment readback mismatch");
  const receipt={acknowledged:true,index:publication,comment_id:commentId,comment_updated_at:after.updated_at,comment_body:identity(after.body),foreign_content_preserved:true};
  store("Stage212CurrentIndex",{raw,id:identity(raw),value:next,receipt});
  store("Stage212IndexTransaction:"+publication.git_blob,{before_body:fresh.body,after_body:after.body,receipt,event});return receipt;
 }
 return {identity,check,readBlob,publish,publishCarrier,readIndex,updateIndex};
}
