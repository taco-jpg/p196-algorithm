async function saveRollingPairOneBatch(n) {
  const id=load("rollingPairCurrentAttemptId"),sum=load(id+"_summary");
  if (!Number.isSafeInteger(n) || n<2 || sum?.batch!==n || load(id+"_saved") || load("provider_rate_limit_hold")) throw Error("Unexpected batch save state");
  const tp=load(id+"_transportPin"),br=load(id+"_blob_result");if(br?.sha!==tp.git_blob)throw Error("Confirmed transport custody required");
  const T=Function(load("third_profile_checkpoint_transport_source"))(),restore=Function("return ("+load("rollingPairRestoreSource")+")")(),H=Function(load("length3AsciiHashSource"))();
  const delta=T.unpackThirdProfileCheckpoint(load(id+"_transportRaw"));if(delta!==load(id+"_deltaRaw"))throw Error("New delta mismatch");
  const full=restore(load("rollingPairCurrentCheckpointRaw"),delta);if(full!==JSON.stringify(load("rollingPairCurrentState"))+"\n")throw Error("New full reconstruction mismatch");
  const fp=H.pinAsciiText(full),previous=load("rollingPairCurrentPublication");
  const cp={schema:"P196_ROLLING_PAIR_FOCUSED_EXACT_CONTINUATION_CHECKPOINT_V1",attempt:id,status:sum.status,batch:n,source:load("rollingPairSearchPublicationFinal").commit,construction:load("rollingPairConstructionPublicationFinal").commit,Lean_source:load("rollingPairSourcePublicationFinal").commit,base_full_identity:load("rollingPairCurrentCheckpointPin"),full_identity:fp,full_custody:"COMPUTED_FROM_ORDERED_DURABLE_TRANSPORTS_NOT_RAW_FULL_GIT_BLOB",transport:{...tp,actual_created_git:br.sha,kind:"append_delta"},exact_delta_roundtrip:true,previous_checkpoint_commit:previous.commit,previous_checkpoint_prefix:previous.prefix,next_attempt:sum.status==="RUNNING"?"rolling_pair16_focused385_0001_batch_"+String(n+1).padStart(4,"0"):null,counters:sum.cumulative,continuation_helpers:{run:load("rollingPairRunOnePin"),save:load("rollingPairSaveOnePin"),custody:"Exact helper sources first attached to batch_6"},compiler_invocations:0,original_calls:0,old_proof_replays:0,Lean_status:"UNCOMPILED",full_kernel_acceptance:false,P196:"UNRESOLVED"};
  store(id+"_checkpoint",cp);store(id+"_checkpointRaw",JSON.stringify(cp,null,2)+"\n");store(id+"_verifiedFullRaw",full);store(id+"_verifiedFullPin",fp);
  const prefix="reproduction/actual196_candidate110_split21_41ada/rolling_pair_residue_refinement_0001/trial_0001/batch_"+n,aliases=[{path:"checkpoint_transport.json",mode:"100644",...tp}];
  const texts={"result.json":load(id+"_summaryRaw"),"checkpoint.json":load(id+"_checkpointRaw")};
  if(n===6){texts["continuation_run.js"]=load("rollingPairRunOneSource");texts["continuation_save.js"]=load("rollingPairSaveOneSource");}
  const publish=Function('"use strict";return ('+load("rootPublishTextsFn")+');')(),read=Function('"use strict";return ('+load("rootReadImmutablePublicationFn")+');')();
  const p=await publish({key:"rollingPairTrial"+n+"Publication",parent:previous.commit,base_tree:previous.tree,prefix,texts,additional:aliases,message:"Preserve rolling-suffix candidate batch "+n+" without replay"});
  const r=await read({key:"rollingPairTrial"+n+"Readback",commit:p.commit,tree:p.tree,parent:previous.commit,prefix,rows:[...p.rows,...aliases],complete_scope:true});
  store(id+"_saved",true);store("rollingPairCurrentCheckpointRaw",full);store("rollingPairCurrentCheckpointPin",fp);store(id+"_verifiedFullRaw",null);store("rollingPairCurrentPublication",{...p,prefix});
  return {commit:p.commit,tree:p.tree,paths:r.paths,batch:n,status:sum.status,full_identity:fp,transport:tp};
}