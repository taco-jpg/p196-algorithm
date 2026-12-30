function runFresh84Phase45MembershipOnce(bundle, hashPin, retain) {
  "use strict";
  const assert=(ok,message)=>{if(!ok)throw new Error(message);};
  const expected={
    "boundary": {
      "git_blob": "bf43c659a6ab48a92ec1cfd686432b8aa170e8e6",
      "bytes": 3673,
      "sha256": "3b09b09c0a2bc571dd65ac65ada5461825be1f3015787b287b9bb346a9683f29"
    },
    "program": {
      "git_blob": "e4abf0c94e39f6f29da72a8d80e3a826ab022f4b",
      "bytes": 3341,
      "sha256": "ae9ff53dee0a741e014fb26007ef596f86bdb4aa02634ed9e67ba817e51ecb6b"
    },
    "input": {
      "git_blob": "8218650a85ecac831d7697d2ae9f85e1f2bd627d",
      "bytes": 120329,
      "sha256": "1e59839a48b7087ed33561fe8750b6d6890cb25f0cc879960357c49b79e28a93"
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
  assert(boundary.attempt==="fresh84-phase45-membership-01","ATTEMPT");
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
