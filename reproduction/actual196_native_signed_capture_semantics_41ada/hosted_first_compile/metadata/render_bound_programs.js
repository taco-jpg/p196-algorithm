"use strict";
/* Pure rendering of exact reviewed source templates after actual FULL metadata binding. */
return function renderBoundPrograms(F,D,T,B,H,actual) {
  const files={},derivations=[];
  const gate=D.files["lookup_full_gate.json"];
  const actualFull={gate_raw:gate.raw,gate_pin:gate.id,
    records:Object.fromEntries(Object.entries(actual.records).filter(([k])=>k!=="independent_full_review").map(([k,v])=>[k,{raw:v.raw,pin:v.id}])),
    independent_review:{raw:actual.records.independent_full_review.raw,pin:actual.records.independent_full_review.id}};
  const index=JSON.parse(D.files["checkout_payload_index.json"].raw);
  const slots={
    __P196_ACCEPTED_IMPORTS_SHA256__:D.files["accepted_imports.json"].id.sha256,
    __P196_CHECKOUT_COUNT__:index.entry_count,
    __P196_CHECKOUT_INDEX_BYTES__:D.files["checkout_payload_index.json"].id.bytes,
    __P196_CHECKOUT_INDEX_SHA256__:D.files["checkout_payload_index.json"].id.sha256,
    __P196_CHECKOUT_MAX_BYTES__:index.maximum_payload_bytes,
    __P196_CHECKOUT_TOTAL_BYTES__:index.total_payload_bytes,
    __P196_CHECKOUT_TREE__:index.git_tree,
    __P196_DISTINCT_PAYLOADS__:D.counts.distinct_payloads,
    __P196_EXECUTION_INPUTS_SHA256__:D.files["compile_source/harness/execution_inputs.json"].id.sha256,
    __P196_PROTECTED_COUNT__:201,
    __P196_REQUIREMENTS_SHA256__:D.files["requirements.json"].id.sha256
  };
  function render(name) {
    const required=Array.from(new Set(T[name].raw.match(/__P196_[A-Z0-9_]+__/g)||[]));
    const values=Object.fromEntries(required.map(k=>[k,slots[k]]));
    const r=B.renderOne(name,T[name].raw,values,actualFull,H);
    files[name]={raw:r.raw,id:r.pin,origin:{template:name,source_only:true}};
    derivations.push({name,source_template:r.source_template,result:r.pin,substitutions:r.substitutions});
  }
  render("require_actual_dependencies.py");
  render("compile_source/harness/compile_new_module.py");
  const contract=JSON.parse(F["data/future_compile_contract.template.json"].raw);
  Object.assign(contract,{status:"FROZEN_REVIEWED_SIGNED_CAPTURE_SOURCE_LOOKUP_FULL_GATE_REQUIRED",
    accepted_dependencies:90,pending_full_dependencies:0,lookup_full_acceptance_pending:false,
    lookup_full_acceptance_sha256:actual.records.root_full_acceptance.id.sha256,
    lookup_full_gate_sha256:gate.id.sha256,
    accepted_import_receipt_sha256:D.files["accepted_imports.json"].id.sha256,
    endpoint_plan_sha256:D.files["compile_source/harness/endpoint_plan.json"].id.sha256,
    execution_inputs_sha256:D.files["compile_source/harness/execution_inputs.json"].id.sha256,
    harness_sha256:files["compile_source/harness/compile_new_module.py"].id.sha256,
    inventory_sha256:D.files["compile_source/harness/import_inventory.json"].id.sha256,
    requirements_sha256:D.files["requirements.json"].id.sha256});
  const contractRaw=H.json(contract);
  files["compile_source/first_compile_contract.json"]={raw:contractRaw,id:H.identity(contractRaw),
    origin:{template:"data/future_compile_contract.template.json"}};
  slots.__P196_COMPILE_CONTRACT_SHA256__=files["compile_source/first_compile_contract.json"].id.sha256;
  render("install_new_source.py");
  render("restore_inputs.py");
  render("print_retained_diagnostics.py");
  render("workflow.yml.draft");
  return {files,slots,derivations,actual_full_input:actualFull,coordinator_pending_plan:true,
    python_calls:0,lean_calls:0,subject_calls:0,proof_calls:0,original_calls:0,ref_calls:0};
};
