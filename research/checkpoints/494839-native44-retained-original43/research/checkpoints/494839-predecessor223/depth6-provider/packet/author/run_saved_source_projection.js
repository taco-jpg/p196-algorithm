function runSavedDepth6SourceProjection(H, emit, payload, state) {
  if (state.read("invoked")) throw new Error("SOURCE_PROJECTION_ALREADY_INVOKED");
  state.write("invoked", {emitter:H.pin(payload.emitter_text), result:payload.result_pin});
  const outcome=emit(payload,H,record=>{
    if(record.stage==="EMITTED_FILE_RETAINED")
      state.write("file:"+record.item.path,record.item);
    else state.write("stage:"+record.stage,record);
  });
  state.write("outcome",outcome);
  return outcome;
}
