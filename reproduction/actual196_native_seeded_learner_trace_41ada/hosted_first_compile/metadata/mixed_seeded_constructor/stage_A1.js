function(S,F,H,make) {
 const {need,check,json,derive}=make(S,F,H),C=S.constants;
 need(S.completed_stages.at(-1)==="A_CURRENT_MIXED_SOURCE_API_LAYOUT_AND_ONE_PENDING_DIRECT_FULL","Current mixed source layout required");
 need(S.pending_full!==null&&S.preparation_complete===false,"Missing Seeded FULL must remain pending");
 S.constructor_data_invocations++;
 const workflowPairs=[
  ["reproduction/actual196_native_seeded_edge_trace_41ada/source_closed_namespace_repair_0001",C.source_prefix],
  ["NativeSeededEdgeTrace closed namespace repair1 compile and same-object verification","NativeSeededLearnerTrace first compile and same-object verification"],
  ["research-41ada-native-seeded-edge-trace-closed-namespace-repair1-compile","research-41ada-native-seeded-learner-trace-first-compile"],
  ["p196-native-seeded-edge-trace-closed-namespace-repair1-compile","p196-native-seeded-learner-trace-first-compile"],
  ...S.naming_pairs];
 S.workflow_pin=derive("workflow.yml.draft",workflowPairs,{tag:"workflow"});
 S.producer_pin=derive("print_retained_diagnostics.py",S.naming_pairs,{tag:"diagnostic_producer"});
 S.decoder_pin=derive("owned_decoder/decode_owned_original.js",S.naming_pairs,{tag:"owned_decoder"});
 S.decoder_function="decodeNativeSeededLearnerTraceOwnedCompileAndOfficialDiagnostics";
 S.protocol="p196-native-seeded-learner-trace-owned-original-compile-official-stdout-v1";
 const workflow=S.bodies[S.workflow_pin.git_blob],producer=S.bodies[S.producer_pin.git_blob],decoder=S.bodies[S.decoder_pin.git_blob];
 check("new_mixed_count_independent_protocol_paths_are_current",
  workflow.includes(C.prefix)&&workflow.includes(C.source_prefix)&&workflow.includes(C.branch)&&
  !workflow.includes("source_closed_namespace_repair_0001")&&!workflow.includes("closed-namespace-repair1")&&
  producer.includes(S.protocol)&&decoder.includes(S.protocol)&&decoder.includes("function "+S.decoder_function+"(")&&
  !decoder.includes("ClosedNamespaceRepair1")&&decoder.includes(C.runtime)&&producer.includes(C.runtime),
  {workflow:S.workflow_pin,producer:S.producer_pin,decoder:S.decoder_pin,protocol:S.protocol,Seeded_FULL:null,program_invocations:0});
 S.inert_protocol_pin=json("metadata/mixed_seeded_count_independent_protocol_preparation.json",{
  schema:"p196-mixed-seeded-inert-protocol-source-preparation-v1",status:"PROGRAM_SOURCE_DERIVED_FINAL_OPERATIONS_BINDING_PENDING_SEEDED_FULL",
  workflow:S.workflow_pin,producer:S.producer_pin,decoder:S.decoder_pin,decoder_function:S.decoder_function,protocol:S.protocol,
  role_count:37,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_log_utf8_bytes:67108864,
  future_endpoint_count:3,prospective_imports:42,prospective_closure:43,current_genuine_FULL_imports:41,pending_FULL_imports:1,
  required_future_bindings:["Genuine current Seeded source/object FULL","Final requirements and checkout totals","Current operations plan and source manifest","Independent operations and decoder source review","Root activation and actual original tuple"],
  final_dispatch:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_original:null,
  producer_invocations:0,decoder_invocations:0,fixture_invocations:0,source_only:true,execution_authorized:false});
 S.completed_stages.push("A1_MIXED_COUNT_INDEPENDENT_SOURCE_DERIVATIVES_PENDING_SEEDED_FULL");return S;
}