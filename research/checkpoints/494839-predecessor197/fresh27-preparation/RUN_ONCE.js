function runFreshResidual27Through36Once(bundle, hashPin, retain) {
  "use strict";
  const assert=(ok,message)=>{if(!ok)throw new Error(message);};
  const expected={
    boundary:{"git_blob":"20158d9869576368bbfa087b6f4bd454302b75ec","bytes":4875,"sha256":"355d89ec39f6c0df4f10c657cfc66b36f6f8bd82d450d0e4e34156c0669f3973"},
    program:{"git_blob":"eb6c2d8ae7ddd1b81f7c091c91352345df8658ce","bytes":11505,"sha256":"6a707802ad0fa9273b483f74d5b32284694def19c2bae1b9eebc0f25985e0485"},
    input:{"git_blob":"bc9ee3093d4630c85772c683db0a5a275d29b8dc","bytes":7893,"sha256":"4275d2b293f91ca0ae9d6ac99ae71af0e06ef977baef0e1b2c30e43b8b2baeee"}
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
  assert(boundary.attempt==="fresh-residual27-through36-01","ATTEMPT");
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
