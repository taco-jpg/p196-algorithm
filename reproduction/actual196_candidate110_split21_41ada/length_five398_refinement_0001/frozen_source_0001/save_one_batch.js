async function saveLengthFive398OneBatch(n) {
  const id=load("lengthFiveCurrentAttemptId"),sum=load(id+"_summary");
  if (!Number.isSafeInteger(n) || n<1 || sum?.batch!==n || load(id+"_saved") ||
      load("provider_rate_limit_hold")) throw Error("Unexpected current batch save state");
  const tp=load(id+"_transportPin"),br=load(id+"_blob_result");
  if(br?.sha!==tp.git_blob)throw Error("Confirmed exact transport custody required");
  const slots=Function("return ("+load("lengthFiveTupleCodecSource")+");")()(5990310891379200);
  const T=Function("return ("+load("lengthFiveTransportSource")+");")()(slots);
  const restore=Function("return ("+load("lengthFiveRestoreSource")+");")();
  const H=Function(load("length3AsciiHashSource"))();
  const restored=T.unpackLengthFive398Checkpoint(load(id+"_transportRaw"));
  if(restored!==load(id+"_transportInputRaw"))throw Error("Current transport exact text mismatch");
  const full=n===1?restored:restore(load("lengthFiveCurrentCheckpointRaw"),restored);
  if(full!==JSON.stringify(load("lengthFiveCurrentState"))+"\n")throw Error("Current full reconstruction mismatch");
  const fp=H.pinAsciiText(full),previous=n===1?load("lengthFiveControlPublicationFinal"):load("lengthFiveCurrentPublication");
  const cp={schema:"P196_LENGTH_FIVE398_TUPLE_EXACT_CONTINUATION_CHECKPOINT_V1",
    attempt:id,status:sum.status,batch:n,source:load("lengthFiveSearchPublicationFinal").commit,
    construction:load("lengthFiveConstructionPublicationFinal").commit,
    control:load("lengthFiveControlPublicationFinal").commit,
    input_manifest:load("lengthFiveInputManifestPin"),
    base_full_identity:load(id+"_basePin"),full_identity:fp,
    full_custody:"COMPUTED_FROM_DURABLE_INITIAL_STATE_AND_ORDERED_APPEND_TRANSPORTS_NOT_RAW_FULL_GIT_BLOB",
    transport:{...tp,actual_created_git:br.sha,kind:load(id+"_transportKind")},
    exact_roundtrip:true,previous_checkpoint_commit:previous.commit,
    previous_checkpoint_prefix:previous.prefix,
    next_attempt:sum.status==="RUNNING"?"length_five398_tuple_0001_batch_"+String(n+1).padStart(4,"0"):null,
    counters:sum.cumulative,terminal_slots:"canonical state,centerSlot text tuples",
    slotCountDecimal:"65893419805171200",Number_slot_packing:false,
    continuation_helpers:{run:load("lengthFiveRunOnePin"),save:load("lengthFiveSaveOnePin"),
      transport:load("lengthFiveTransportPin"),restore:load("lengthFiveRestorePin")},
    compiler_invocations:0,original_calls:0,old_proof_replays:0,
    Lean_status:"UNCOMPILED",numeric_base_to_typed_DFA_correspondence:"PENDING_INHERITED_GAP",
    full_kernel_acceptance:false,P196:"UNRESOLVED"};
  store(id+"_checkpoint",cp);store(id+"_checkpointRaw",JSON.stringify(cp,null,2)+"\n");
  store(id+"_verifiedFullRaw",full);store(id+"_verifiedFullPin",fp);
  const prefix="reproduction/actual196_candidate110_split21_41ada/length_five398_refinement_0001/trial_0001/batch_"+n;
  const aliases=[{path:"checkpoint_transport.json",mode:"100644",...tp}];
  const texts={"result.json":load(id+"_summaryRaw"),"checkpoint.json":load(id+"_checkpointRaw")};
  const publish=Function('"use strict";return ('+load("rootPublishTextsFn")+');')();
  const read=Function('"use strict";return ('+load("rootReadImmutablePublicationFn")+');')();
  const p=await publish({key:"lengthFiveTrial"+n+"Publication",parent:previous.commit,base_tree:previous.tree,
    prefix,texts,additional:aliases,message:"Preserve exact tuple lengthFive candidate batch "+n+" without replay"});
  const r=await read({key:"lengthFiveTrial"+n+"Readback",commit:p.commit,tree:p.tree,parent:previous.commit,
    prefix,rows:[...p.rows,...aliases],complete_scope:true});
  store(id+"_saved",true);store("lengthFiveCurrentCheckpointRaw",full);
  store("lengthFiveCurrentCheckpointPin",fp);store(id+"_verifiedFullRaw",null);
  store("lengthFiveCurrentPublication",{...p,prefix});
  if(sum.status!=="RUNNING")store("lengthFiveCandidateClosed",true);
  return {commit:p.commit,tree:p.tree,paths:r.paths,batch:n,status:sum.status,
    full_identity:fp,transport:tp};
}