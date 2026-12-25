function prepareProfile16FailureInspection(input, pin) {
  const base = input.baseline;
  const cfg = input.cfg;
  const patches = {controller: [], workflow: []};
  function replace(text, old, value, reason, list) {
    const at = text.indexOf(old);
    if (at < 0 || text.indexOf(old, at + old.length) >= 0) throw Error("Nonunique exact patch: " + reason);
    list.push({reason, offset:at, old, new:value});
    return text.slice(0,at) + value + text.slice(at + old.length);
  }
  let controller = base["inspect_failure.py"].content;
  controller = replace(controller,
    '"""Read only the fixed classifier transport-failure artifact. No original proof archive access."""',
    '"""Read only the fixed profile16 transport-failure artifact. No original proof archive access."""',
    "Case label only", patches.controller);
  const oldFailure = controller.match(/^FAILURE_ARTIFACT = \{[\s\S]*?^\}/m)[0];
  const newFailure = "FAILURE_ARTIFACT = " + JSON.stringify(cfg.failure, null, 4);
  controller = replace(controller, oldFailure, newFailure, "Exact observed failed transport artifact", patches.controller);
  const original = input.frozenRequest.parsed.original;
  const oldOriginal = controller.match(/^ORIGINAL_IDENTITY = \{[\s\S]*?^\}/m)[0];
  controller = replace(controller, oldOriginal, "ORIGINAL_IDENTITY = " + JSON.stringify(original, null, 4),
    "Original native identity for receipt comparison only; no request endpoint", patches.controller);
  const oldCarrier = controller.match(/^CARRIER_PREFIX = .*$/m)[0];
  controller = replace(controller, oldCarrier,
    "CARRIER_PREFIX = " + JSON.stringify(input.frozenRequest.parsed.carrier_prefix),
    "Expected original carrier prefix in failure receipt", patches.controller);
  controller = replace(controller,
    'need(request["prior_connector_failure_artifact_acquisitions"] == 1, "PRIOR_ACQUISITION_NOT_DISCLOSED")',
    'need(request["prior_connector_failure_artifact_acquisitions"] == 0, "PRIOR_ACQUISITION_NOT_DISCLOSED")',
    "Truthful no prior profile16 failure-wrapper acquisition", patches.controller);
  controller = replace(controller,
    'need(review["prior_connector_failure_artifact_acquisitions"] == 1',
    'need(review["prior_connector_failure_artifact_acquisitions"] == 0',
    "Current root review must confirm prior zero", patches.controller);
  controller = replace(controller,
    '"failure_artifact": FAILURE_ARTIFACT, "prior_connector_failure_artifact_acquisitions": 1,',
    '"failure_artifact": FAILURE_ARTIFACT, "prior_connector_failure_artifact_acquisitions": 0,',
    "State records prior zero without borrowing classifier acquisition history", patches.controller);
  controller = replace(controller,
    '"prior_connector_materialization_file_id": "file_00000000002492a7b943cbed3c7c8dcd",',
    '"prior_connector_materialization_file_id": None,',
    "No profile16 connector materialization exists", patches.controller);
  let workflow = base["research-serotine95-classifier-failure-inspection.yml.txt"].content;
  workflow = replace(workflow, "name: Inspect fixed classifier transport failure metadata",
    "name: Inspect fixed profile16 transport failure metadata", "Case workflow display label", patches.workflow);
  workflow = replace(workflow, "Inspect only the fixed 11085-byte failure artifact",
    "Inspect only the fixed 7115-byte failure artifact", "Exact small failure-wrapper size label", patches.workflow);
  function inverse(text, list) {
    for (const p of [...list].reverse()) {
      if (text.slice(p.offset,p.offset+p.new.length)!==p.new) throw Error("Inverse preimage");
      text=text.slice(0,p.offset)+p.old+text.slice(p.offset+p.new.length);
    }
    return text;
  }
  if(inverse(controller,patches.controller)!==base["inspect_failure.py"].content)throw Error("Controller inverse");
  if(inverse(workflow,patches.workflow)!==base["research-serotine95-classifier-failure-inspection.yml.txt"].content)throw Error("Workflow inverse");
  const request=JSON.parse(base["REQUEST.json"].content);
  Object.assign(request,{
    status:"UNFROZEN",source_snapshot:null,activation_base:null,root_control_review:null,
    failure_artifact:cfg.failure,original_identity_for_metadata_comparison_only:original,
    prior_connector_failure_artifact_acquisitions:0,prior_connector_file_id:null,
    prior_connector_materialization_unpacked:false,planned_failure_artifact_acquisitions:1,
    planned_new_failure_artifact_acquisition_reason:"First acquisition of the fixed 7115-byte profile16 failure wrapper only. Root confirms no prior wrapper acquisition; the original proof artifact acquisition status is unknown until this receipt is read.",
    original_artifact_requests:0,native_proof_commands:0,git_mutations:0,
    controller:pin(controller),workflow_template:pin(workflow)
  });
  const contract=JSON.parse(base["CONTROL_REVIEW_CONTRACT.json"].content);
  Object.assign(contract,{reviewed_commit:null,failure_artifact:cfg.failure,
    prior_connector_failure_artifact_acquisitions:0,planned_failure_artifact_acquisitions:1,
    controller:{path:cfg.prefix+"/inspect_failure.py",...pin(controller)},
    workflow_template:{path:cfg.prefix+"/research-serotine95-classifier-failure-inspection.yml.txt",...pin(workflow)},
    blockers:[],actual_review_received:false,root_control_review:null,activation_base:null});
  return {controller,workflow,request,contract,patches,original};
}
