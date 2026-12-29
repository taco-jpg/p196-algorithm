function buildStatic237(files,H) {
  const delta=JSON.parse(files["STATIC_CONTROLLER_DELTA.json"]);
  function apply(raw,groups) {
    for(const group of groups) for(const e of (group.edits||[group])) {
      if(raw.split(e.before).length-1!==e.occurrences)throw Error("Exact preimage mismatch: "+group.label);
      raw=raw.split(e.before).join(e.after);
    }
    return raw;
  }
  const runner=apply(files["baseline/HOSTED_RUNNER.py"],delta.runner_groups);
  const workflow=apply(files["baseline/HOSTED_WORKFLOW.yml.txt"],delta.workflow_groups);
  if(H.canon(H.fingerprint(runner))!==H.canon(delta.draft_runner)||
     H.canon(H.fingerprint(workflow))!==H.canon(delta.draft_workflow))throw Error("Wrong draft bytes");
  return {"draft/HOSTED_RUNNER.py.txt":runner,"draft/HOSTED_WORKFLOW.yml.txt":workflow};
}
