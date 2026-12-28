function validate(F, R, O, P, H, previousPlan, correctedDrafts) {
  const checks = [];
  const eq = (a,b) => {
    const s = x => Array.isArray(x) ? x.map(s) : x && typeof x === "object" ? Object.fromEntries(Object.keys(x).sort().map(k=>[k,s(x[k])])) : x;
    return JSON.stringify(s(a)) === JSON.stringify(s(b));
  };
  const check = (name, pass) => { checks.push({name, pass:pass===true}); };
  const idok = (text, row) => { const id=H.id(text); return id.bytes===row.bytes && id.sha256===row.sha256 && id.git_blob===row.git_blob; };
  const plan=JSON.parse(F["target_plan.json"]), pi=H.id(F["target_plan.json"]), c=JSON.parse(P["consumer_contract.json"]), provider=plan.providers[0];
  check("exact-one-provider",plan.providers.length===1 && provider.id==="original657");
  check("exact-frozen-base",plan.base_authority.commit==="dc12c3299bdb63ee9ebe6a457977eb3eca5b89fd" && plan.base_authority.tree==="d736b1c59048ce5bb8ba760a063f5ecae59fb642");
  check("exact21-targets",plan.targets.length===21);
  check("exact260-bodies",plan.targets.reduce((s,t)=>s+t.theorem_body_count,0)===260);
  check("exact143-audits",plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===143);
  check("exact661427-source-bytes",plan.targets.reduce((s,t)=>s+t.source_bytes,0)===661427);
  check("target-records-literal",eq(plan.targets,JSON.parse(F["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"])));
  check("resource-guards-literal",eq(plan.resources,previousPlan.resources));
  check("runner-plan-only-binding",F["run_new_targets.py"]===correctedDrafts.runner.replace("PENDING_FINAL_PLAN_SHA_658",pi.sha256));
  check("runtime-plan-only-binding",F["restore_runtime36.py"]===correctedDrafts.runtime.replace("PENDING_FINAL_PLAN_SHA_658",pi.sha256));
  check("preflight-literal-reviewed",F["validate_static.py"]===correctedDrafts.preflight);
  check("provider-receipt-contract-literal",eq(provider.receipt_expected,c.receipt_expected));
  check("provider-runtime-contract-literal",eq(provider.runtime_archive,c.runtime_archive));
  check("provider-zero-counters-literal",eq(provider.zero_counters,c.zero_counters));
  check("provider-script-pin",idok(P[c.script],provider.source_identity));
  check("provider-consumer-pin",idok(P["consumer_contract.json"],provider.consumer_contract));
  check("provider-member-interface",provider.members_file===c.members_file && provider.members_sha256_field===c.members_sha256_field && provider.receipt_file===c.receipt_file);
  const wrapper=JSON.parse(F[provider.input_manifest_file]);
  check("provider-wrapper-plan-digest",H.id(F[provider.input_manifest_file]).sha256===provider.input_manifest_sha256);
  check("provider-wrapper-exact42",wrapper.files.length===42 && new Set(wrapper.files.map(x=>x.path)).size===42);
  check("provider-wrapper-ASTs",eq(wrapper.python_asts,[c.script,"historical_inventory_downloader.py"]));
  for(const row of wrapper.files)check("provider-input:"+row.path,idok(P[row.path],row));
  const input=JSON.parse(P["INPUT_MANIFEST.json"]);
  check("provider-wrapper-sealed-input",idok(P["INPUT_MANIFEST.json"],wrapper.sealed_provider_input_manifest));
  const inputRows=Array.isArray(input.files)?input.files:Object.entries(input.files).map(([path,r])=>({path,...r}));
  check("provider-wrapper-operational-map",eq(wrapper.files.map(r=>({path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})).sort((a,b)=>a.path.localeCompare(b.path)),inputRows.map(r=>({path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})).sort((a,b)=>a.path.localeCompare(b.path))));
  check("core710-pin",H.id(F["core710.json"]).sha256===plan.authority.core_sha256);
  check("closure371-pin",H.id(F["accepted371_closure.json"]).sha256===plan.authority.closure_sha256);
  check("catalog371-pin",idok(F["provider_catalog.json"],plan.provider_catalog));
  for(const t of plan.targets){
    check("source:"+t.position,idok(F[t.source_file],{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
    check("position:"+t.position,plan.targets[t.position-1]===t);
    const p=t.source_review;
    check("source-peer:"+t.position,R[p.path]?.git_blob===p.git_blob && R[p.path]?.sha256===p.sha256 && R[p.path]?.bytes===p.bytes);
  }
  check("workflow-inventory-pin",H.id(F["inherited_workflow_inventory.json"]).sha256===plan.base_authority.inventory_sha256);
  check("root-commit-pin",idok(F["root_authority/ROOT181_COMMIT.json"],plan.base_authority.current_root181_commit));
  check("root-tree-pin",idok(F["root_authority/ROOT181_TREE.json"],plan.base_authority.current_root181_tree));
  check("old-row-count",Object.keys(O).length===1528);
  for(const [path,row]of Object.entries(O)){
    const a=R[path], b=R["history/native657_fixed/"+path];
    check("old-preserved:"+path,[a,b].some(r=>r && r.git_blob===row.git_blob && r.sha256===row.sha256 && r.bytes===row.bytes && r.mode===row.mode));
  }
  for(const [path,text]of Object.entries(F))check("current-row:"+path,!!R[path] && idok(text,R[path]));
  const cm=JSON.parse(F["controls_manifest.json"]);
  check("controls-manifest-self-excluded",!cm.files.some(r=>["controls_manifest.json","workflow.template.yml.txt","MANIFEST.json","BINDING.json"].includes(r.path)));
  check("controls-manifest-unique",new Set(cm.files.map(r=>r.path)).size===cm.files.length);
  for(const r of cm.files)check("runtime-row:"+r.path,R[r.path]?.git_blob===r.git_blob && R[r.path]?.sha256===r.sha256 && R[r.path]?.bytes===r.bytes);
  check("workflow-manifest-only-binding",F["workflow.template.yml.txt"]===correctedDrafts.workflow.replace("PENDING_FINAL_MANIFEST_SHA_658",H.id(F["controls_manifest.json"]).sha256));
  check("exact-active-branch",F["workflow.template.yml.txt"].includes("refs/heads/"+plan.activation_branch));
  check("single-workflow-original-attempt",F["workflow.template.yml.txt"].includes("github.run_attempt == 1"));
  check("runtime-tool-pins-literal",plan.runtime.lean_sha256===previousPlan.runtime.lean_sha256 && plan.runtime.checker_sha256===previousPlan.runtime.checker_sha256 && plan.runtime.zip_sha256===previousPlan.runtime.zip_sha256 && plan.runtime.manifest_sha256===previousPlan.runtime.manifest_sha256);
  check("exact-transport-join",plan.runtime.transport.transport_artifact_id===c.receipt_expected.artifact_id && plan.runtime.transport.transport_zip_sha256===c.receipt_expected.actual_zip_sha256);
  check("no-current-placeholder",!["target_plan.json","run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"].some(path=>F[path].includes("PENDING_FINAL_")));
  return {schema:"p196-native658-final-binding-validation/v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),native_calls:0,original_endpoint_calls:0,accepted_proof_replays:0,source_proofs_reexecuted:0};
}
