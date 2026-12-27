function runFresh36ProviderMembershipOnce(bundle, hashPin, retain) {
  "use strict";
  const assert=(ok,message)=>{if(!ok)throw new Error(message);};
  const expected={
    "boundary": {
      "git_blob": "464a6308d99a4fa7f0fba9900075a47b354bcae7",
      "bytes": 4211,
      "sha256": "a4c18619146d0710b138e8a54a39a80c0f213bea0e3ee466032014dfb234cdd7"
    },
    "program": {
      "git_blob": "d2f8469854bd8389b3d8fd89e480f7471ad20cd9",
      "bytes": 3627,
      "sha256": "989e1de9fb37d70ec73f6b797b0f6501b89d76c7a1372e8c809b8a8311aa94ec"
    },
    "input": {
      "git_blob": "7a4678aa179c6f40fe2d56a8223073f1af66d76e",
      "bytes": 291238,
      "sha256": "69db87318b5c80cdd9122a58e9ea7706b94caaf4952b7c0ac675d1342c9bde86"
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
  assert(boundary.attempt==="fresh36-three-provider-membership-01","ATTEMPT");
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
    const outcome=evaluator(JSON.parse(bundle.input_text));
    retain({stage:"FINAL_OUTCOME",outcome});
    return {entered,original_calls:1,retries:0,outcome};
  } catch(error) {
    const failure={entered,original_calls:entered?1:0,retries:0,
      status:"FAILED_NO_AUTOMATIC_RETRY",error:String(error?.stack||error)};
    retain({stage:"DRIVER_FAILURE",failure});
    return failure;
  }
}
