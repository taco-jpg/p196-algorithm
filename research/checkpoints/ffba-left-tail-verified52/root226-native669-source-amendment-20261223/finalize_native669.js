function finalizeNative669(templateFiles, workflowTemplate, attachments, authorEvidence, peerEvidence, H, J) {
  function require(ok, message) { if (!ok) throw Error(message); }
  const planSlot = "__P196_NATIVE669_PLAN_SHA256__", manifestSlot = "__P196_NATIVE669_MANIFEST_SHA256__", files = {...templateFiles};
  const templatePlan = JSON.parse(templateFiles["target_plan.json"]);
  require(templatePlan.base_authority.commit === "06e9a03147735e8dfd2e812a95a642755785b9fc", "Frozen Root212 differs");
  require(templatePlan.accepted_catalog_unchanged === 730 && templatePlan.targets.length === 10 &&
    templatePlan.authority.accepted_pairs === 382 && templatePlan.providers.length === 1 &&
    templatePlan.providers[0].id === "original668" &&
    templatePlan.targets.reduce((n,t) => n+t.source_bytes,0) === 281108 &&
    templatePlan.targets.reduce((n,t) => n+t.theorem_body_count,0) === 120 &&
    templatePlan.targets.reduce((n,t) => n+t.expected_audits.length,0) === 69, "Fixed scope differs");
  for (const [path, text] of Object.entries(attachments)) {
    require(path.startsWith("adopted_peers/") && path.endsWith(".json") &&
      !path.includes("\\") && !path.split("/").some(x => x === "." || x === ".." || x === "") &&
      !(path in files) && typeof text === "string", "New documentary attachment required");
    files[path] = text;
  }
  function evidence(e) {
    for (const key of ["report", "binding", "index"]) {
      const r = e[key] || (key === "index" ? e.transport_index || e.transport : undefined);
      require(r && typeof r.path === "string" && typeof files[r.path] === "string", "Complete documentary evidence absent");
      const got = H.id(files[r.path]);
      require(got.git_blob === r.git_blob && got.sha256 === r.sha256 && got.bytes === r.bytes, "Evidence text identity differs");
    }
  }
  evidence(authorEvidence); evidence(peerEvidence);
  const plan = JSON.parse(templateFiles["target_plan.json"]);
  plan.status = "FINAL_ROOT_BOUND_FIXED10_INPUTS_ACTUAL_CANDIDATE_GATE_PENDING";
  plan.current_control_logic_review.author_evidence = authorEvidence;
  plan.current_control_logic_review.peer_evidence = peerEvidence;
  plan.current_control_logic_review.status = "CURRENT_AUTHOR_AND_COMPLETE_INDEPENDENT_CONTROL_PEER_SEALED_ACTUAL_CANDIDATE_GATE_PENDING";
  plan.current_control_logic_review.final_digest_substitution_complete = true;
  plan.current_control_logic_review.actual_candidate_review_pending = true;
  files["target_plan.json"] = J(plan);
  const planSha = H.id(files["target_plan.json"]).sha256;
  for (const path of ["run_new_targets.py", "restore_runtime36.py"]) {
    const needle = 'PLAN_SHA = "' + planSlot + '"', replacement = 'PLAN_SHA = "' + planSha + '"';
    require(files[path].split(needle).length === 2, "Exactly one plan slot required");
    files[path] = files[path].replace(needle, replacement);
    require(files[path].replace(replacement, needle) === templateFiles[path], "Plan digest inverse differs");
  }
  const manifest = JSON.parse(templateFiles["controls_manifest.json"]);
  manifest.status = "FINAL_ROOT_BOUND_INPUTS_ACTUAL_CANDIDATE_GATE_PENDING";
  manifest.final_binding_required = {
    owner: "Root", two_PLAN_SHA_slots_completed: true,
    workflow_manifest_digest_substituted_after_manifest_serialization: true,
    current_author_and_independent_peer_documents_attached: true,
    actual_candidate_preservation_and_unique_activation_gate_pending: true
  };
  manifest.files = Object.entries(files).filter(([p]) => p !== "controls_manifest.json")
    .sort(([a],[b]) => a.localeCompare(b)).map(([path,text]) => ({path, ...H.id(text)}));
  files["controls_manifest.json"] = J(manifest);
  const manifestSha = H.id(files["controls_manifest.json"]).sha256;
  const needle = "--manifest-sha " + manifestSlot, replacement = "--manifest-sha " + manifestSha;
  require(workflowTemplate.split(needle).length === 2, "Exactly one workflow manifest slot required");
  const workflow = workflowTemplate.replace(needle, replacement);
  require(workflow.replace(replacement, needle) === workflowTemplate, "Workflow digest inverse differs");
  const restoredPlan = JSON.parse(files["target_plan.json"]);
  restoredPlan.status = templatePlan.status;
  restoredPlan.current_control_logic_review = templatePlan.current_control_logic_review;
  require(J(restoredPlan) === templateFiles["target_plan.json"], "Non-documentary plan delta");
  for (const [path,text] of Object.entries(templateFiles)) {
    if (!["target_plan.json","run_new_targets.py","restore_runtime36.py","controls_manifest.json"].includes(path))
      require(files[path] === text, "An unaffected control text changed");
  }
  require(J(plan.resources) === J(templatePlan.resources) &&
    J(plan.targets) === J(templatePlan.targets) && J(plan.providers) === J(templatePlan.providers),
    "Scope, provider or resource delta");
  return {
    schema: "p196-native669-pure-finalization-result/v1",
    base_commit: "06e9a03147735e8dfd2e812a95a642755785b9fc",
    base_tree: "eed3ba77ead432bc1f99e7b4cce23b90129bf15c",
    files, workflow,
    plan: H.id(files["target_plan.json"]),
    manifest: H.id(files["controls_manifest.json"]),
    workflow_identity: H.id(workflow),
    complete_inverse_verified: true,
    candidate_ref_native_original_actions: 0,
    actual_candidate_and_unique_activation_gate_owner: "Root"
  };
}
