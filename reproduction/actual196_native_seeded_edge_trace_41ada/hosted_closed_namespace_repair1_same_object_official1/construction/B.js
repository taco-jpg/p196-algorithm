function(S,D,make,H) {
  const {need,check,clone,raw,oldRaw,alias,put,json,derive}=make(S,D,H),C=S.constants;
  const pairs=[
    ["STATE = ROOT / '"+C.old_runtime+"/hosted_first_compile'","STATE = ROOT / '"+C.runtime+"/hosted_official'",1],
    [D.requirements_pin.sha256,S.restoration_pin.sha256,2],
    [D.index_pin.sha256,S.index_pin.sha256,1],
    ["CHECKOUT_INDEX_BYTES = "+D.index_pin.bytes,"CHECKOUT_INDEX_BYTES = "+S.index_pin.bytes,1],
    [D.index.git_tree,S.index.git_tree,1],
    ["'p196-native-seeded-edge-trace-checkout-payload-index-v1'","'"+S.index.schema+"'",1],
    ["'checkout_payload_index.json'","'official_checkout_payload_index.json'",1],
    ["'checkout_payloads'","'official_checkout_payloads'",2],
    ["'requirements.json'","'official_restoration_requirements.json'",2],
    ["== 90","== "+S.counts.checkout_payloads,2],
    ["== 11221145","== "+S.counts.checkout_bytes,1],
    ["int('123')","int('"+S.counts.restored_paths+"')",2],
    ["int('120')","int('"+S.counts.distinct_payloads+"')",1],
    ["destination = ROOT / '"+C.old_runtime+"/hosted_runtime'","destination = ROOT / '"+C.runtime+"/hosted_runtime'",1],
    ["requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS'","requirements['status'] == 'EXACT_ORIGINAL_COMPILED_OBJECT_AND_PRIOR_INPUTS'",1],
    ["'status': 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED',","'status': 'EXACT_ORIGINAL_COMPILED_OBJECT_AND_PRIOR_PATHS_RESTORED',\n            'original_protected_paths': 123, 'actual_compile_protected_paths': 124,\n            'compiled_target_restored_without_recompile': True,",1]
  ];
  S.restorer_pin=derive("restore_inputs.py",pairs,{tag:"restorer"});
  let workflow=oldRaw("workflow.yml.draft");
  const wp=[
    ["name: NativeSeededEdgeTrace closed namespace repair1 compile and same-object verification","name: NativeSeededEdgeTrace closed namespace repair1 same-object official verification",1],
    [D.constants.branch,C.branch,2],
    [D.constants.prefix,C.prefix,1],
    ["  first-compile:","  same-object-official:",1],
    ["Restore exact bytes, compile the new target, and verify that same object","Restore the saved object and verify it without target compilation",1],
    ['$PACKAGE/run_first_compile.py','$PACKAGE/run_first_official.py',1],
    ["Print bounded original compile and separate verification evidence","Print bounded saved compile binding and new official evidence",1],
    ["Preserve original stage, receipts, and genuine new object","Preserve the saved object and new official receipts",1],
    ["name: p196-native-seeded-edge-trace-closed-namespace-repair1-compile-","name: p196-native-seeded-edge-trace-closed-namespace-repair1-same-object-official1-",1],
    [D.constants.workflow,C.workflow,1],
    ["            /tmp/p196_native_seeded_edge_trace_closed_namespace_repair1_compile_staging\n",
     "            /tmp/p196_native_seeded_edge_trace_closed_namespace_repair1_compile_staging\n"+
     "            "+C.root+"/"+C.runtime+"/hosted_official/*.json\n"+
     "            "+C.root+"/"+C.runtime+"/hosted_official/*.log\n"+
     "            "+C.root+"/"+C.runtime+"/hosted_runtime/NATIVE_RUNTIME_READY.json\n"+
     "            "+C.root+"/"+C.runtime+"/hosted_runtime/NATIVE_RUNTIME_FAILED.json\n"+
     "            "+C.root+"/"+C.runtime+"/official_gate\n",1]
  ];
  S.workflow_pin=derive("workflow.yml.draft",wp,{tag:"workflow"});
  S.roles=[
    ["coordinator_failure","package / 'execution_evidence/failure.json'","workspace","PACKAGE+'/execution_evidence/failure.json'"],
    ["restoration_driver_log","STATE / 'restoration_driver.log'","ROOT","STATE+'/restoration_driver.log'"],
    ["restoration_failure","STATE / 'restoration_failure.json'","ROOT","STATE+'/restoration_failure.json'"],
    ["restoration_started","STATE / 'restoration_started.json'","ROOT","STATE+'/restoration_started.json'"],
    ["runtime_restoration_log","STATE / 'runtime_restoration.log'","ROOT","STATE+'/runtime_restoration.log'"],
    ["runtime_layout_receipt","STATE / 'runtime_layout_receipt.json'","ROOT","STATE+'/runtime_layout_receipt.json'"],
    ["download_receipt","STATE / 'download_receipt.json'","ROOT","STATE+'/download_receipt.json'"],
    ["restored_inputs","STATE / 'restored_inputs.json'","ROOT","STATE+'/restored_inputs.json'"],
    ["native_runtime_failed","OD / 'hosted_runtime/NATIVE_RUNTIME_FAILED.json'","ROOT","OD+'/hosted_runtime/NATIVE_RUNTIME_FAILED.json'"],
    ["native_runtime_ready","OD / 'hosted_runtime/NATIVE_RUNTIME_READY.json'","ROOT","OD+'/hosted_runtime/NATIVE_RUNTIME_READY.json'"],
    ["original_compile_receipt","STAGING / 'receipt.json'","STAGING","STAGING+'/receipt.json'"],
    ["original_compiled_report","OLDSTATE / 'compiled_only_report.json'","ROOT","OLDSTATE+'/compiled_only_report.json'"],
    ["original_compile_invocation","OLDSTATE / 'compile_invocation.json'","ROOT","OLDSTATE+'/compile_invocation.json'"],
    ["original_source_snapshot","STAGING / 'source.lean.snapshot'","STAGING","STAGING+'/source.lean.snapshot'"],
    ["original_compiled_object","STAGING / 'module.olean'","STAGING","STAGING+'/module.olean'"],
    ["original_compile_binding","package / 'actual_compile_binding.json'","workspace","PACKAGE+'/actual_compile_binding.json'"],
    ["provider_context","package / 'execution_evidence/context.json'","workspace","PACKAGE+'/execution_evidence/context.json'"],
    ["compile_acceptance_readback","package / 'execution_evidence/actual_compile_acceptance.json'","workspace","PACKAGE+'/execution_evidence/actual_compile_acceptance.json'"],
    ["official_wrapper_log","STATE / 'official_wrapper.log'","ROOT","STATE+'/official_wrapper.log'"],
    ["actual_object_binding","GATE / 'actual_object_binding.json'","ROOT","GATE+'/actual_object_binding.json'"],
    ["official_invocation","GATE / 'invocation.json'","ROOT","GATE+'/invocation.json'"],
    ["official_helper_receipt","OFFICIAL / 'receipt.json'","ROOT","OFFICIAL+'/receipt.json'"],
    ["official_kernel_log","OFFICIAL / 'official_kernel_replay.log'","ROOT","OFFICIAL+'/official_kernel_replay.log'"],
    ["imported_axiom_log","OFFICIAL / 'imported_axiom_audit.log'","ROOT","OFFICIAL+'/imported_axiom_audit.log'"],
    ["imported_axiom_source","OFFICIAL / 'AxiomAudit.lean'","ROOT","OFFICIAL+'/AxiomAudit.lean'"],
    ["separate_kernel_receipt","GATE / 'official_kernel_replay_receipt.json'","ROOT","GATE+'/official_kernel_replay_receipt.json'"],
    ["separate_axiom_receipt","GATE / 'imported_axiom_audit_receipt.json'","ROOT","GATE+'/imported_axiom_audit_receipt.json'"],
    ["official_report","STATE / 'official_report.json'","ROOT","STATE+'/official_report.json'"],
    ["completion","package / 'execution_evidence/completion.json'","workspace","PACKAGE+'/execution_evidence/completion.json'"]
  ];
  const producer=oldRaw("print_retained_diagnostics.py");
  const constantOld=producer.slice(producer.indexOf("PACKAGE ="),producer.indexOf("MAX_FILE_BYTES ="));
  const constantNew="PACKAGE = '"+C.prefix+"'\nROOT = Path('"+C.root+"')\nD = ROOT / '"+C.old_runtime+"'\n"+
    "OLDSTATE = D / 'hosted_first_compile'\nOD = ROOT / '"+C.runtime+"'\nSTATE = OD / 'hosted_official'\n"+
    "STAGING = Path('"+C.old_stage+"')\nGATE = OD / 'official_gate'\n"+
    "OFFICIAL = GATE / 'transport_kernel_verification/NativeSeededEdgeTrace/attempt_0001'\n";
  const selectionsOld=producer.slice(producer.indexOf("    selections = ["),producer.indexOf("    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN'"));
  const selectionsNew="    selections = [\n"+S.roles.map(x=>"        ('"+x[0]+"', "+x[1]+", "+x[2]+"),").join("\n")+"\n    ]\n";
  S.producer_pin=derive("print_retained_diagnostics.py",[
    [constantOld,constantNew,1],[selectionsOld,selectionsNew,1],
    [D.decoder_contract.protocol,C.protocol,1]
  ],{tag:"bounded_producer"});
  const decoder=oldRaw("owned_decoder/decode_owned_original.js");
  const dOld=decoder.slice(decoder.indexOf("  const ROOT="),decoder.indexOf("  const absentStatuses="));
  const dNew="  const ROOT='"+C.root+"';\n  const D=ROOT+'/"+C.old_runtime+"';\n"+
    "  const OLDSTATE=D+'/hosted_first_compile';\n  const OD=ROOT+'/"+C.runtime+"';\n"+
    "  const STATE=OD+'/hosted_official';\n  const STAGING='"+C.old_stage+"';\n"+
    "  const PACKAGE='/home/runner/work/p196-algorithm/p196-algorithm/"+C.prefix+"';\n"+
    "  const GATE=OD+'/official_gate';\n  const OFFICIAL=GATE+'/transport_kernel_verification/NativeSeededEdgeTrace/attempt_0001';\n"+
    "  const selections=[\"+\"\"";
  const decoderConstants=dNew.slice(0,-3);
  const actualDecoderNew="  const ROOT='"+C.root+"';\n  const D=ROOT+'/"+C.old_runtime+"';\n"+
    "  const OLDSTATE=D+'/hosted_first_compile';\n  const OD=ROOT+'/"+C.runtime+"';\n"+
    "  const STATE=OD+'/hosted_official';\n  const STAGING='"+C.old_stage+"';\n"+
    "  const PACKAGE='/home/runner/work/p196-algorithm/p196-algorithm/"+C.prefix+"';\n"+
    "  const GATE=OD+'/official_gate';\n  const OFFICIAL=GATE+'/transport_kernel_verification/NativeSeededEdgeTrace/attempt_0001';\n"+
    "  const selections=[\n"+S.roles.map(x=>"    ['"+x[0]+"',"+x[3]+"]").join(",\n")+"\n  ];\n";
  S.decoder_pin=derive("owned_decoder/decode_owned_original.js",[
    [D.decoder_function,C.decoder_function,1],[dOld,actualDecoderNew,1],
    [D.decoder_contract.protocol,C.protocol,1],
    ["p196-native-seeded-edge-trace-owned-original-compile-official-stdout-decoding-v1",
     "p196-native-seeded-edge-trace-closed-namespace-repair1-same-object-official-only-stdout-decoding-v1",1],
    ["===37","==="+S.roles.length,3],["<37","<"+S.roles.length,2],
    ["All37 fixed diagnostic records completed","All"+S.roles.length+" fixed diagnostic records completed",1]
  ],{tag:"bounded_decoder"});
  S.decoder_function=C.decoder_function;
  check("new_official_transport_count_and_path_agreement",
    S.roles.length===29&&new Set(S.roles.map(x=>x[0])).size===29&&
    raw("print_retained_diagnostics.py").includes(C.prefix)&&raw("owned_decoder/decode_owned_original.js").includes(C.prefix)&&
    !raw("workflow.yml.draft").includes('$PACKAGE/run_first_compile.py'),
    {role_count:29,protocol:C.protocol,compiler_dispatches:0,producer_evaluated:false,decoder_evaluated:false});
  S.completed_stages.push("B_restorer_workflow_and_bounded_official_transport");
  return S;
}