function prepareBoundaryFailureInspection(input,pin) {
  const base=input.baseline,cfg=input.cfg,patches={controller:[],workflow:[]};
  function replace(text,old,value,reason,list) {
    const offset=text.indexOf(old);
    if(offset<0||text.indexOf(old,offset+old.length)>=0)throw Error("Nonunique patch: "+reason);
    list.push({reason,offset,old,new:value});
    return text.slice(0,offset)+value+text.slice(offset+old.length);
  }
  let controller=base["inspect_failure.py"].content;
  controller=replace(controller,
    '"""Read only the fixed profile16 transport-failure artifact. No original proof archive access."""',
    '"""Read only the fixed Boundary transport-failure artifact. No original proof archive access."""',
    "Case display label only",patches.controller);
  const oldFailure=controller.match(/^FAILURE_ARTIFACT = \{[\s\S]*?^\}/m)[0];
  controller=replace(controller,oldFailure,"FAILURE_ARTIFACT = "+JSON.stringify(cfg.failure,null,4),
    "Exact saved failed-transport wrapper identity",patches.controller);
  const original=input.frozenRequest.parsed.original;
  const oldOriginal=controller.match(/^ORIGINAL_IDENTITY = \{[\s\S]*?^\}/m)[0];
  controller=replace(controller,oldOriginal,"ORIGINAL_IDENTITY = "+JSON.stringify(original,null,4),
    "Original native identity for receipt comparison only",patches.controller);
  controller=replace(controller,controller.match(/^CARRIER_PREFIX = .*$/m)[0],
    "CARRIER_PREFIX = "+JSON.stringify(input.frozenRequest.parsed.carrier_prefix),
    "Expected original carrier path in saved receipt",patches.controller);
  controller=replace(controller,'receipt["error"] == "RemoteDisconnected"',
    'receipt["error"] == "API_HTTP_422"',"Exact saved failure error; no phase inferred",patches.controller);
  let workflow=base["research-serotine95-classifier-failure-inspection.yml.txt"].content;
  workflow=replace(workflow,"name: Inspect fixed profile16 transport failure metadata",
    "name: Inspect fixed Boundary transport failure metadata","Case workflow display label",patches.workflow);
  workflow=replace(workflow,"Inspect only the fixed 7115-byte failure artifact",
    "Inspect only the fixed 1440-byte failure artifact","Observed wrapper byte-size display label",patches.workflow);
  function inverse(text,list) {
    for(const p of [...list].reverse()) {
      if(text.slice(p.offset,p.offset+p.new.length)!==p.new)throw Error("Inverse preimage: "+p.reason);
      text=text.slice(0,p.offset)+p.old+text.slice(p.offset+p.new.length);
    }
    return text;
  }
  if(inverse(controller,patches.controller)!==base["inspect_failure.py"].content)throw Error("Controller inverse");
  if(inverse(workflow,patches.workflow)!==base["research-serotine95-classifier-failure-inspection.yml.txt"].content)throw Error("Workflow inverse");
  const request=JSON.parse(base["REQUEST.json"].content);
  Object.assign(request,{status:"UNFROZEN",source_snapshot:null,activation_base:null,root_control_review:null,
    failure_artifact:cfg.failure,original_identity_for_metadata_comparison_only:original,
    prior_connector_failure_artifact_acquisitions:0,prior_connector_file_id:null,
    prior_connector_materialization_unpacked:false,planned_failure_artifact_acquisitions:1,
    planned_new_failure_artifact_acquisition_reason:"First acquisition of the fixed 1440-byte Boundary transport-failure wrapper only. The original proof artifact acquisition and preservation state remains unknown until the genuine receipt is read.",
    original_artifact_requests:0,native_proof_commands:0,git_mutations:0,
    controller:pin(controller),workflow_template:pin(workflow)});
  const contract=JSON.parse(base["CONTROL_REVIEW_CONTRACT.json"].content);
  Object.assign(contract,{reviewed_commit:null,failure_artifact:cfg.failure,
    prior_connector_failure_artifact_acquisitions:0,planned_failure_artifact_acquisitions:1,
    controller:{path:cfg.prefix+"/inspect_failure.py",...pin(controller)},
    workflow_template:{path:cfg.prefix+"/research-serotine95-classifier-failure-inspection.yml.txt",...pin(workflow)},
    blockers:[],actual_review_received:false,root_control_review:null,activation_base:null});
  return {controller,workflow,request,contract,patches,original};
}
