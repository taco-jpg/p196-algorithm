function runFreshResidual36Through45Once(bundle, hashPin, retain) {
  "use strict";
  const assert=(ok,message)=>{if(!ok)throw new Error(message);};
  const expected={
    "boundary": {
      "git_blob": "9ad323f63435f0e1172cd93f048806cf433b8cc5",
      "bytes": 6491,
      "sha256": "adc688c71fa3667bb1c3ae38841186ee35b5bfff22143ab8b9eb3381b8a3c71e"
    },
    "program": {
      "git_blob": "f3101a91b8f77433d46e67e06ac2f204dd8e16bc",
      "bytes": 15681,
      "sha256": "0a2ee1b99adf4931a03656a42a8e22930f36a141df592be8c22d8cb6cde07897"
    },
    "input": {
      "git_blob": "a1e12aa011aeaa3592e189035c27de8da4172511",
      "bytes": 70075,
      "sha256": "87ca08f686433c6b580306fafdf1a87bab50cf923d64230d62da902992752a2e"
    }
  };
  const samePin=(actual,wanted)=>actual.git_blob===wanted.git_blob &&
    actual.bytes===wanted.bytes && actual.sha256===wanted.sha256;
  assert(typeof hashPin==="function" && typeof retain==="function","CONTROL_HELPERS_REQUIRED");
  assert(samePin(hashPin(bundle.boundary_text),expected.boundary),"BOUNDARY_PIN");
  assert(samePin(hashPin(bundle.program_text),expected.program),"PROGRAM_PIN");
  assert(samePin(hashPin(bundle.input_text),expected.input),"INPUT_PIN");
  assert(bundle.activation_artifact && samePin(hashPin(bundle.activation_text),bundle.activation_artifact),
    "ACTIVATION_IDENTITY");
  assert(bundle.consumed_artifact && samePin(hashPin(bundle.consumed_text),bundle.consumed_artifact),
    "CONSUMED_IDENTITY");
  assert(bundle.driver_artifact && samePin(hashPin(bundle.driver_text),bundle.driver_artifact),
    "DRIVER_IDENTITY");
  assert(bundle.activation_remote_full_readback===true &&
    bundle.consumed_remote_full_readback===true,"REMOTE_MARKERS_REQUIRED");
  const boundary=JSON.parse(bundle.boundary_text),release=JSON.parse(bundle.activation_text),
    consumed=JSON.parse(bundle.consumed_text);
  assert(boundary.attempt==="fresh-residual36-through45-01","ATTEMPT");
  assert(release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION" &&
    release.attempt===boundary.attempt,"PARENT_RELEASE_REQUIRED");
  assert(consumed.status==="CONSUMED_BEFORE_INVOCATION" &&
    consumed.attempt===boundary.attempt,"CONSUMED_MARKER_REQUIRED");
  for(const name of ["boundary","program","input"]){
    assert(samePin(release[name]||{},expected[name]),"RELEASE_"+name);
    assert(samePin(consumed[name]||{},expected[name]),"CONSUMED_"+name);
  }
  assert(samePin(consumed.activation_artifact||{},bundle.activation_artifact),"CONSUMED_RELEASE");
  assert(samePin(release.driver||{},bundle.driver_artifact),"RELEASE_DRIVER");
  assert(bundle.calls_before===0 && bundle.retries===0,"SINGLE_CALL_ONLY");
  let entered=false;
  try {
    const evaluator=(0,eval)("("+bundle.program_text+")");
    assert(typeof evaluator==="function","PROGRAM_FUNCTION");
    entered=true;
    const outcome=evaluator(JSON.parse(bundle.input_text),retain);
    retain({stage:"FINAL_OUTCOME",outcome});
    return {entered,original_calls:1,retries:0,outcome};
  } catch(error) {
    const failure={entered,original_calls:entered?1:0,retries:0,
      status:"FAILED_NO_AUTOMATIC_RETRY",error:String(error?.stack||error)};
    retain({stage:"DRIVER_FAILURE",failure});
    return failure;
  }
}
