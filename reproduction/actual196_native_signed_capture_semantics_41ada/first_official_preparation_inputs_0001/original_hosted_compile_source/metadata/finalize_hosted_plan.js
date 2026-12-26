"use strict";
/* Pure final-plan materialization; actual execution and dispatch remain Root-owned. */
return function finalizeHostedPlan(F,D,P,T,B,H,decoder,decoderReview,actual) {
  function need(ok,label){if(!ok)throw new Error(label);}
  need(decoderReview&&decoderReview.raw&&/^[0-9a-f]{40}$/.test(decoderReview.commit),"genuine decoder source review required");
  const review=JSON.parse(decoderReview.raw),rpin=H.identity(decoderReview.raw);
  need(rpin.sha256===decoderReview.id.sha256&&rpin.bytes===decoderReview.id.bytes&&rpin.git_blob===decoderReview.id.git_blob,
    "exact durable decoder review");
  need(review.status==="PASS_NATIVE_SIGNED_CAPTURE_SEMANTICS_OWNED_FIRST_COMPILE_STDOUT_DECODER_SOURCE"&&
    review.decoder_sha256===decoder.id.sha256&&review.decoder_bytes===decoder.id.bytes&&review.decoder_git_blob===decoder.id.git_blob&&
    review.producer_sha256===P.files["print_retained_diagnostics.py"].id.sha256&&review.fixed_roles===23&&
    review.decoder_calls===0&&review.original_log_reads===0&&review.compiler_calls===0&&review.proof_calls===0,
    "accepted unchanged decoder source and zero original invocation");
  const files={...D.files,...P.files};
  const plan=JSON.parse(F["data/future_hosted_plan.template.json"].raw);
  function sha(path){need(files[path],"final raw path: "+path);return files[path].id.sha256;}
  const index=JSON.parse(files["checkout_payload_index.json"].raw);
  Object.assign(plan,{
    status:"BOUND_FULL_IMPORTS_AND_ROOT_SOURCE_API_FIRST_COMPILE_PENDING_ACTIVATION",
    accepted_dependencies:90,pending_full_dependencies:0,lookup_full_acceptance_pending:false,
    actual_lookup_full_acceptance:{commit:actual.records.root_full_acceptance.commit,...actual.records.root_full_acceptance.id},
    actual_lookup_official_receipt:{commit:actual.records.official_receipt.commit,...actual.records.official_receipt.id},
    distinct_payloads:D.counts.distinct_payloads,
    checkout_original_records_unchanged:true,
    checkout_payload_count:index.entry_count,checkout_payload_bytes:index.total_payload_bytes,
    checkout_maximum_payload_bytes:index.maximum_payload_bytes,checkout_payload_tree:index.git_tree,
    checkout_payload_index_sha256:sha("checkout_payload_index.json"),
    checkout_transport_contract_sha256:sha("checkout_transport_contract.json"),
    lookup_full_gate_sha256:sha("lookup_full_gate.json"),
    acceptance_contracts_sha256:sha("acceptance_contracts.json"),
    accepted_import_receipt_sha256:sha("accepted_imports.json"),
    dependency_binding_sha256:sha("dependency_binding.json"),
    dependency_guard_sha256:sha("require_actual_dependencies.py"),
    requirements_sha256:sha("requirements.json"),
    compile_contract_sha256:sha("compile_source/first_compile_contract.json"),
    harness_sha256:sha("compile_source/harness/compile_new_module.py"),
    execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),
    endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),
    inventory_sha256:sha("compile_source/harness/import_inventory.json"),
    installer_sha256:sha("install_new_source.py"),restorer_sha256:sha("restore_inputs.py"),
    workflow_sha256:sha("workflow.yml.draft")
  });
  const names=["NativeSignedCaptureSemantics.lean.txt","independent_source_API_review.json","first_compile_contract.json",
    "harness/compile_new_module.py","harness/execution_inputs.json","harness/import_inventory.json","harness/endpoint_plan.json"];
  plan.compile_source_files=names.map(path=>({path,sha256:sha("compile_source/"+path),bytes:files["compile_source/"+path].id.bytes}));
  plan.owned_stdout_decoder={
    status:"SOURCE_REVIEW_ACCEPTED_CURRENT_OPERATIONS_BINDING_FOLLOWS_FROZEN_COMMIT",
    source:{commit:"70a6f0d9b90ba142b7f71e34ffdafa6443947ed0",
      prefix:"reproduction/actual196_native_signed_capture_semantics_41ada/owned_first_compile_decoder_source",
      path:"decode_owned_original.js",...decoder.id},
    source_review:{commit:decoderReview.commit,path:"reference/owned_decoder/source_review.json",...rpin},
    source_review_historical_unbound_contract_preserved:true,
    current_producer_unchanged:true,
    final_metadata_binding_required_before_intake:true,
    actual_binding:null,decoder_invocations:0,original_log_reads:0
  };
  const raw=H.json(plan);files["plan.json"]={raw,id:H.identity(raw),origin:{template:"data/future_hosted_plan.template.json"}};
  const slots={...P.slots,__P196_PLAN_SHA256__:files["plan.json"].id.sha256};
  const required=Array.from(new Set(T["run_first_compile.py"].raw.match(/__P196_[A-Z0-9_]+__/g)||[]));
  const final=B.renderOne("run_first_compile.py",T["run_first_compile.py"].raw,
    Object.fromEntries(required.map(k=>[k,slots[k]])),P.actual_full_input,H);
  files["run_first_compile.py"]={raw:final.raw,id:final.pin,origin:{template:"run_first_compile.py",source_only:true}};
  files["reference/owned_decoder/source_review.json"]={raw:decoderReview.raw,id:rpin,origin:{commit:decoderReview.commit}};
  files["reference/owned_decoder/decode_owned_original.js"]={raw:decoder.raw,id:decoder.id,
    origin:{commit:"70a6f0d9b90ba142b7f71e34ffdafa6443947ed0",decoder_evaluated:false}};
  return {files,slots,derivations:[...P.derivations,{name:"run_first_compile.py",source_template:final.source_template,
    result:final.pin,substitutions:final.substitutions}],plan,
    source_only:true,execution_authorized:false,subject_calls:0,original_calls:0,compiler_calls:0,proof_calls:0,ref_calls:0};
};
