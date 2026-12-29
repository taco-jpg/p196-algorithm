
return function makeOuterStepImageStageCustody215(tools,load,store){
 const repo="taco-jpg/p196-algorithm",commentId=8044958808;
 const h=Function(load("manager365ChecksumHelper").content)();
 const begin="<!-- BEGIN MANAGER769 OUTERSTEPIMAGE215 -->",end="<!-- END MANAGER769 OUTERSTEPIMAGE215 -->";
 function U(v){while(v?.structuredContent&&typeof v.content!=="string")v=v.structuredContent;return v}
 function identity(raw){const z=h.ident(raw);return {bytes:z.bytes,sha256:z.sha256,git_blob:z.git_blob}}
 function check(ok,message){if(!ok)throw Error(message)}
 async function readBlob(sha){const r=U(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:sha}));check(typeof r.content==="string","Missing text blob "+sha);check(identity(r.content).git_blob===sha,"Blob identity mismatch "+sha);return r.content}
 async function publish(raw,label="artifact"){
  const id=identity(raw),r=U(await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:raw,encoding:"utf-8"}));
  check(r.sha===id.git_blob,"Create identity mismatch");check(await readBlob(id.git_blob)===raw,"Literal readback mismatch");
  const pub={...id,literal_readback:true,repository:repo};store("OuterStepImage215Published:"+id.git_blob,{raw,id,publication:pub,label});return pub;
 }
 async function publishCarrier(raw,label="carrier"){
  if(raw.length<=1200000)return publish(raw,label);
  const id=identity(raw),made=U(await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:raw,encoding:"utf-8"}));
  check(made.sha===id.git_blob,"Whole carrier create mismatch");
  const chunks=[];let combined="";
  for(let offset=0;offset<raw.length;offset+=900000){
   const body=raw.slice(offset,offset+900000),pub=await publish(body,label+" part "+chunks.length);
   chunks.push({ordinal:chunks.length,offset,characters:body.length,...pub});combined+=load("OuterStepImage215Published:"+pub.git_blob).raw;
  }
  check(combined===raw&&identity(combined).git_blob===id.git_blob,"Whole reconstructed readback mismatch");
  const transport=await publish(JSON.stringify({schema:"p196-outerstepimage215-complete-carrier-parts-v1",whole:id,parts:chunks,literal_reconstruction:true},null,2)+"\n",label+" transport");
  const pub={...id,literal_readback:true,repository:repo,readback_method:"complete literal chunk reconstruction",transport};
  store("OuterStepImage215Published:"+id.git_blob,{raw,id,publication:pub,label});return pub;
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
  const text=body.slice(a,b+end.length),m=text.match(/P196_OUTERSTEPIMAGE_STAGE_INDEX_BLOB=([0-9a-f]{40})/);
  check(!!m,"Owned index locator missing");return {a,b:b+end.length,text,sha:m[1]};
 }
 async function readIndex(){
  const comment=await readComment(),block=findBlock(comment.body);
  if(!block)return {comment,index:null,id:null,block:null};
  const raw=await readBlob(block.sha),index=JSON.parse(raw);
  check(index.schema==="p196-root769-outerstepimage-stage-index-v1","Wrong index schema");
  return {comment,index,id:identity(raw),block};
 }
 async function updateIndex(globalACT,event){
  const before=await readIndex();
  const repair=event.kind==="EXPLICIT_SOURCE_REPAIR_ACTIVATION";
  const noSpawn=event.kind==="EXPLICIT_NO_SPAWN_PREFLIGHT_RECOVERY";
  const prefixNoSpawn=event.kind==="ACKNOWLEDGED_PREFIX_NO_SPAWN_RECOVERY";
  const replayNoSpawn=event.kind==="ACKNOWLEDGED_COMPILE_NO_SPAWN_REPLAY_RECOVERY";
  if(before.index && replayNoSpawn){
   check(globalACT.git_blob===before.index.global_ACT.git_blob&&event.previous_global_ACT.git_blob===globalACT.git_blob,"Acknowledged compile requires unchanged global ACT");
   check(before.index.acknowledged_stages.length===1&&before.index.acknowledged_stages[0].stage_id==="01"&&before.index.acknowledged_stages[0].status==="PASS","Exact passed compile prefix required");
   check(before.index.unresolved_dispatches.length===1&&before.index.unresolved_dispatches[0].stage_id==="02","Only unstarted replay is eligible");
   check(before.index.unresolved_dispatches[0].authority.git_blob===event.previous_stage_authority.git_blob,"Original replay authority mismatch");
   const c=JSON.parse(await readBlob(event.no_spawn_complete.git_blob)),t=JSON.parse(await readBlob(event.terminal_transport.git_blob)),G=JSON.parse(await readBlob(globalACT.git_blob));
   check(c.global_ACT.git_blob===globalACT.git_blob&&c.stage_id==="02"&&c.stage_authorization.git_blob===event.previous_stage_authority.git_blob,"Wrong replay no-spawn capsule");
   check(c.plan.git_blob===G.plan_git_blob&&c.node.module===G.module&&c.source.identity.git_blob===G.source.git_blob&&c.audit.identity.git_blob===G.audit.git_blob,"Replay source/plan binding mismatch");
   check(c.original_started===null&&c.original_process_outcome===null&&c.original_stage_result===null&&c.new_products.length===0&&Object.keys(c.original_json_decode_errors).length===0,"Post-spawn evidence blocks replay recovery");
   const names=["PRELAUNCH.json","STARTED.json","PROCESS_OUTCOME.json","stdout","stderr","CONTEXT_AFTER.json","DURABILITY.json","RESULT.json"],pre=c.record_identities["PRELAUNCH.json"];
   check(JSON.stringify(Object.keys(c.record_identities).sort())===JSON.stringify(names.slice().sort()),"Exact original record inventory required");
   check(pre&&Number.isInteger(pre.bytes)&&pre.bytes>0&&["bytes","sha256","git_blob"].every(k=>c.records["attempt/PRELAUNCH.json"]?.identity?.[k]===pre[k])&&names.slice(1).every(k=>c.record_identities[k]===null),"Only original positive prelaunch may exist");
   const previous=before.index.acknowledged_stages[0];
   check(c.authority.previous_ack.git_blob===previous.ack_identity.git_blob&&c.authority.charged_before_active===previous.ack.cumulative_active_seconds&&c.authority.charged_before_cleanup===previous.ack.cumulative_cleanup_seconds,"Retained prefix/debit mismatch");
   check(c.authority.global_ACT.git_blob===globalACT.git_blob&&c.authority.plan_git_blob===G.plan_git_blob&&c.authority.runner_git_blob===G.runner_git_blob&&c.authority.stage_id==="02"&&c.authority.ordinal===1,"Original stage binding mismatch");
   check(JSON.stringify(c.authority.per_target_bounds)===JSON.stringify(G.per_target_bounds),"Original bounds mismatch");
   check(t.terminal===true&&t.responses.at(-1).exit_code===1&&t.responses.at(-1).output.includes("INSUFFICIENT_FREE_SPACE_BEFORE_NATIVE_STAGE")&&!t.responses.some(r=>r.output?.includes("P196_STAGE_STARTED_V1")),"Exact pre-Popen terminal disk assertion required");
   check(!!event.independent_no_spawn_review?.git_blob&&!!event.adapter_review?.git_blob&&!!event.disk_cleanup?.git_blob&&!!event.Root_recovery_authority?.git_blob,"Explicit reviewed recovery evidence required");
  }else if(before.index && prefixNoSpawn){
   check(globalACT.git_blob===before.index.global_ACT.git_blob&&event.previous_global_ACT.git_blob===globalACT.git_blob,"Acknowledged prefix requires unchanged global ACT");
   check(before.index.acknowledged_stages.length===2&&before.index.acknowledged_stages.every((x,i)=>x.stage_id===["01","02"][i]&&x.status==="PASS"),"Exact passed compile/replay prefix required");
   check(before.index.unresolved_dispatches.length===1&&before.index.unresolved_dispatches[0].stage_id==="03","Only unstarted final audit is eligible");
   check(before.index.unresolved_dispatches[0].authority.git_blob===event.previous_stage_authority.git_blob,"Original audit authority mismatch");
   const c=JSON.parse(await readBlob(event.no_spawn_complete.git_blob)),t=JSON.parse(await readBlob(event.terminal_transport.git_blob)),G=JSON.parse(await readBlob(globalACT.git_blob));
   check(c.global_ACT.git_blob===globalACT.git_blob&&c.stage_id==="03"&&c.stage_authorization.git_blob===event.previous_stage_authority.git_blob,"Wrong audit no-spawn capsule");
   check(c.plan.git_blob===G.plan_git_blob&&c.node.module===G.module&&c.source.identity.git_blob===G.source.git_blob&&c.audit.identity.git_blob===G.audit.git_blob,"Audit source/plan binding mismatch");
   check(c.original_started===null&&c.original_process_outcome===null&&c.original_stage_result===null&&c.new_products.length===0&&Object.keys(c.original_json_decode_errors).length===0,"Post-spawn evidence blocks audit recovery");
   const names=["PRELAUNCH.json","STARTED.json","PROCESS_OUTCOME.json","stdout","stderr","CONTEXT_AFTER.json","DURABILITY.json","RESULT.json"],pre=c.record_identities["PRELAUNCH.json"];
   check(JSON.stringify(Object.keys(c.record_identities).sort())===JSON.stringify(names.slice().sort()),"Exact original record inventory required");
   check(pre&&Number.isInteger(pre.bytes)&&pre.bytes>0&&["bytes","sha256","git_blob"].every(k=>c.records["attempt/PRELAUNCH.json"]?.identity?.[k]===pre[k])&&names.slice(1).every(k=>c.record_identities[k]===null),"Only original positive prelaunch may exist");
   const previous=before.index.acknowledged_stages[1];
   check(c.authority.previous_ack.git_blob===previous.ack_identity.git_blob&&c.authority.charged_before_active===previous.ack.cumulative_active_seconds&&c.authority.charged_before_cleanup===previous.ack.cumulative_cleanup_seconds,"Retained prefix/debit mismatch");
   check(c.authority.global_ACT.git_blob===globalACT.git_blob&&c.authority.plan_git_blob===G.plan_git_blob&&c.authority.runner_git_blob===G.runner_git_blob&&c.authority.stage_id==="03"&&c.authority.ordinal===2,"Original stage binding mismatch");
   check(JSON.stringify(c.authority.per_target_bounds)===JSON.stringify(G.per_target_bounds),"Original bounds mismatch");
   check(t.terminal===true&&t.responses.at(-1).exit_code===1&&t.responses.at(-1).output.includes("INSUFFICIENT_FREE_SPACE_BEFORE_NATIVE_STAGE")&&!t.responses.some(r=>r.output?.includes("P196_STAGE_STARTED_V1")),"Exact pre-Popen terminal disk assertion required");
   check(!!event.independent_no_spawn_review?.git_blob&&!!event.adapter_review?.git_blob&&!!event.disk_cleanup?.git_blob&&!!event.Root_recovery_authority?.git_blob,"Explicit reviewed recovery evidence required");
  }else if(before.index && noSpawn){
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
  }else if(before.index)check(before.index.global_ACT.git_blob===globalACT.git_blob,"Different target activation");
  else check(event.kind==="INITIAL_BINDING","Index must be initialized explicitly");
  const old=before.index||{schema:"p196-root769-outerstepimage-stage-index-v1",module:"P196.Direct196Nongrowth.KFourOuterStepImage",global_ACT:globalACT,entries:[],acknowledged_stages:[],unresolved_dispatches:[],original29:"UNBOUND",P196:"UNDECIDED"};
  const next=JSON.parse(JSON.stringify(old));next.previous_index=before.id;next.sequence=old.entries.length;next.entries.push(event);
  if(repair){
   next.prior_attempts=(old.prior_attempts||[]).concat([{index:before.id,global_ACT:old.global_ACT,terminal_ack:old.acknowledged_stages.at(-1).ack_identity,original_result:event.previous_result}]);
   next.global_ACT=globalACT;next.acknowledged_stages=[];next.unresolved_dispatches=[];
  }
  if(noSpawn){
   next.preflight_recoveries=(old.preflight_recoveries||[]).concat([{index:before.id,global_ACT:old.global_ACT,complete:event.no_spawn_complete,transport:event.terminal_transport,review:event.independent_no_spawn_review,native_calls:0}]);
   next.global_ACT=globalACT;next.unresolved_dispatches=[];
  }
  if(replayNoSpawn){
   next.preflight_recoveries=(old.preflight_recoveries||[]).concat([{index:before.id,global_ACT:old.global_ACT,stage_id:"02",complete:event.no_spawn_complete,transport:event.terminal_transport,review:event.independent_no_spawn_review,adapter_review:event.adapter_review,native_calls:0,retained_prefix:old.acknowledged_stages.map(x=>x.ack_identity)}]);
   next.unresolved_dispatches=[];
  }
  if(prefixNoSpawn){
   next.preflight_recoveries=(old.preflight_recoveries||[]).concat([{index:before.id,global_ACT:old.global_ACT,stage_id:"03",complete:event.no_spawn_complete,transport:event.terminal_transport,review:event.independent_no_spawn_review,adapter_review:event.adapter_review,native_calls:0,retained_prefix:old.acknowledged_stages.map(x=>x.ack_identity)}]);
   next.unresolved_dispatches=[];
  }
  if(event.kind==="STAGE_DISPATCH_INTENT"){
   check(!next.unresolved_dispatches.length,"An earlier dispatch remains unresolved");
   check(next.acknowledged_stages.every(x=>x.status==="PASS"),"A failed stage blocks subsequent dispatch");
   check(!next.acknowledged_stages.some(x=>x.stage_id===event.stage_id),"Acknowledged stage cannot repeat");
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
  const state=next.unresolved_dispatches.length?"DISPATCH_UNRESOLVED":next.acknowledged_stages.some(x=>x.status!=="PASS")?"FAILED_STAGE_RETAINED_STOP":next.acknowledged_stages.length===3?"THREE_STAGES_ACKNOWLEDGED_ADMISSION_PENDING":"READY_FOR_NEXT_BOUND_STAGE";
  const block=begin+"\n### OuterStepImage verification\n\nP196_OUTERSTEPIMAGE_STAGE_INDEX_BLOB="+publication.git_blob+"\n\nStatus: "+state+". Acknowledged stages: "+next.acknowledged_stages.length+"/3. Original29: UNBOUND. P196: UNDECIDED.\n\nExact index: https://api.github.com/repos/"+repo+"/git/blobs/"+publication.git_blob+"\n"+end;
  const wanted=freshBlock?fresh.body.slice(0,freshBlock.a)+block+fresh.body.slice(freshBlock.b):fresh.body+"\n\n"+block;
  const changed=U(await tools.mcp__codex_apps__github_update_issue_comment({repo_full_name:repo,comment_id:commentId,comment:wanted}));
  check(!changed.error&&!changed.error_code,"Comment update rejected");
  const after=await readComment();check(after.body===wanted,"Full comment readback mismatch");
  const receipt={acknowledged:true,index:publication,comment_id:commentId,comment_updated_at:after.updated_at,comment_body:identity(after.body),foreign_content_preserved:true};
  store("OuterStepImage215CurrentIndex",{raw,id:identity(raw),value:next,receipt});
  store("OuterStepImage215IndexTransaction:"+publication.git_blob,{before_body:fresh.body,after_body:after.body,receipt,event});return receipt;
 }
 return {identity,check,readBlob,publish,publishCarrier,readIndex,updateIndex};
}
