function invokeReservedCorrected398(raw, mark) {
  const counters={runtime_source_initializations:0,tuple_codec_source_initializations:0,tuple_factory_calls:0,constructor_body_invocations:0,search_calls:0,physical_evaluations:0,old_DFA_word_runs:0,old_product_replays:0,old_proof_replays:0,parse_only_replays:0,retries:0};
  let phase="ENTERED";
  const began=Date.now();
  function checkpoint(next){phase=next;mark({phase,counters:{...counters},closed:false});}
  try {
    counters.runtime_source_initializations=1;
    checkpoint("CORRECTED_SOURCE_INITIALIZATION_ENTERED");
    const makeConstructor=new Function(raw.source+"\nreturn constructNineAlias398Candidate;");
    const constructor=makeConstructor();
    checkpoint("VERIFIED_ARGUMENT_JSON_PARSE_ENTERED");
    const previous=JSON.parse(raw.previous);
    const diagnosis=JSON.parse(raw.diagnosis);
    const acceptedCollision=JSON.parse(raw.accepted_collision);
    counters.tuple_codec_source_initializations=1;
    checkpoint("PINNED_TUPLE_CODEC_INITIALIZATION_ENTERED");
    const makeTupleFactory=new Function(raw.tuple_codec+"\nreturn makeRolling32TupleSlots;");
    const tupleFactory=makeTupleFactory();
    counters.tuple_factory_calls=1;
    checkpoint("RESERVED_TUPLE_FACTORY_ENTERED");
    const tupleSlots=tupleFactory(1198062178275840);
    counters.constructor_body_invocations=1;
    checkpoint("SOLE_CORRECTED_CONSTRUCTOR_BODY_ENTERED");
    const value=constructor(previous,diagnosis,tupleSlots,acceptedCollision);
    checkpoint("COMPLETE_RETURN_VALUE_SERIALIZATION_ENTERED");
    const rawOutput=JSON.stringify(value,null,2)+"\n";
    const outcome={status:"RETURNED_COMPLETE_SERIALIZED_OUTPUT_REVIEW_PENDING",closed:true,phase:"COMPLETE_RETURN_VALUE_SERIALIZED",counters:{...counters},elapsed_milliseconds:Date.now()-began,output_semantic_interpretation_performed:false};
    mark(outcome);
    return {outcome,rawOutput};
  } catch(error) {
    const outcome={status:"CLOSED_CORRECTED_CONSTRUCTOR_ATTEMPT_FAILURE",closed:true,phase,counters:{...counters},elapsed_milliseconds:Date.now()-began,error:{name:String(error?.name||"Error"),message:String(error?.message||error),stack:String(error?.stack||"")},output_semantic_interpretation_performed:false};
    mark(outcome);
    return {outcome,rawOutput:null};
  }
}
return invokeReservedCorrected398;
