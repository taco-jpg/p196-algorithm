async function saveRolling32OneBatch(n) {
  const id=load("rolling32CurrentAttemptId"),sum=load(id+"_summary");
  if (!Number.isSafeInteger(n) || n<1 || sum?.batch!==n || load(id+"_saved") ||
      load("provider_rate_limit_hold")) throw Error("Unexpected current batch save state");
  const tp=load(id+"_transportPin"),br=load(id+"_blob_result");
  if(br?.sha!==tp.git_blob)throw Error("Confirmed exact transport custody required");
  const slots=Function("return ("+load("rolling32TupleCodecSource")+");")()(1158929494060800);
  const T=Function("return ("+load("rolling32TransportSource")+");")()(slots);
  const restore=Function("return ("+load("rolling32RestoreSource")+");")();
  const H=Function(load("length3AsciiHashSource"))();
  const restored=T.unpackRolling32Checkpoint(load(id+"_transportRaw"));
  if(restored!==load(id+"_transportInputRaw"))throw Error("Current transport exact text mismatch");
  const full=n===1?restored:restore(load("rolling32CurrentCheckpointRaw"),restored);
  if(full!==JSON.stringify(load("rolling32CurrentState"))+"\n")throw Error("Current full reconstruction mismatch");
  const fp=H.pinAsciiText(full),previous=n===1?load("rolling32ControlPublicationFinal"):load("rolling32CurrentPublication");
  const cp={schema:"P196_ROLLING32_TUPLE_EXACT_CONTINUATION_CHECKPOINT_V1",
    attempt:id,status:sum.status,batch:n,source:load("rolling32SourcePublicationFinal").commit,
    construction:load("rolling32ConstructionPublicationFinal").commit,
    control:load("rolling32ControlPublicationFinal").commit,
    input_manifest:load("rolling32InputManifestPin"),
    base_full_identity:load(id+"_basePin"),full_identity:fp,
    full_custody:"COMPUTED_FROM_DURABLE_INITIAL_STATE_AND_ORDERED_APPEND_TRANSPORTS_NOT_RAW_FULL_GIT_BLOB",
    transport:{...tp,actual_created_git:br.sha,kind:load(id+"_transportKind")},
    exact_roundtrip:true,previous_checkpoint_commit:previous.commit,
    previous_checkpoint_prefix:previous.prefix,
    next_attempt:sum.status==="RUNNING"?"rolling_pair32_tuple_0001_batch_"+String(n+1).padStart(4,"0"):null,
    counters:sum.cumulative,terminal_slots:"canonical state,centerSlot text tuples",
    slotCountDecimal:"12748224434668800",Number_slot_packing:false,
    continuation_helpers:{run:load("rolling32RunOnePin"),save:load("rolling32SaveOnePin"),
      transport:load("rolling32TransportPin"),restore:load("rolling32RestorePin")},
    compiler_invocations:0,original_calls:0,old_proof_replays:0,
    Lean_status:"UNCOMPILED",numeric_base_to_typed_DFA_correspondence:"PENDING_INHERITED_GAP",
    full_kernel_acceptance:false,P196:"UNRESOLVED"};
  store(id+"_checkpoint",cp);store(id+"_checkpointRaw",JSON.stringify(cp,null,2)+"\n");
  store(id+"_verifiedFullRaw",full);store(id+"_verifiedFullPin",fp);
  const prefix="reproduction/actual196_candidate110_split21_41ada/rolling_pair_residue_refinement_0001/rolling32_trial_0001/batch_"+n;
  const aliases=[{path:"checkpoint_transport.json",mode:"100644",...tp}];
  const texts={"result.json":load(id+"_summaryRaw"),"checkpoint.json":load(id+"_checkpointRaw")};
  const publish=Function('"use strict";return ('+load("rootPublishTextsFn")+');')();
  const read=Function('"use strict";return ('+load("rootReadImmutablePublicationFn")+');')();
  const p=await publish({key:"rolling32Trial"+n+"Publication",parent:previous.commit,base_tree:previous.tree,
    prefix,texts,additional:aliases,message:"Preserve exact tuple rolling32 candidate batch "+n+" without replay"});
  const r=await read({key:"rolling32Trial"+n+"Readback",commit:p.commit,tree:p.tree,parent:previous.commit,
    prefix,rows:[...p.rows,...aliases],complete_scope:true});
  store(id+"_saved",true);store("rolling32CurrentCheckpointRaw",full);
  store("rolling32CurrentCheckpointPin",fp);store(id+"_verifiedFullRaw",null);
  store("rolling32CurrentPublication",{...p,prefix});
  if(sum.status!=="RUNNING")store("rolling32CandidateClosed",true);
  return {commit:p.commit,tree:p.tree,paths:r.paths,batch:n,status:sum.status,
    full_identity:fp,transport:tp};
}