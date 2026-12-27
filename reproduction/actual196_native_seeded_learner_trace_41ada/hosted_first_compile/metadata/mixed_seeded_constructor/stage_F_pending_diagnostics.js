function constructMixedInertDiagnosticStage(S,F,H,helpersSource) {
  const U=eval("("+helpersSource+")")(S,F,H);
  U.need(!S.completed_stages.includes("F_INERT_DIAGNOSTIC_SOURCE_AND_BINDINGS_PENDING_GENUINE_FULL"),"Stage F must be new");
  U.need(S.preparation_complete===false&&S.pending_full.actual_FULL===null,"Genuine Seeded FULL remains pending");
  const old=p=>F.bodies[F.mapping[p].git_blob];
  const paths=["owned_decoder/decode_owned_original.js","owned_decoder/binding_contract.json","print_retained_diagnostics.py","stdout_export_contract.json","original_intake_contract.json","activation_dispatch_contract.json","stdout_budget.json","compile_source/first_compile_contract.json"];
  for(const p of paths){
    U.need(typeof old(p)==="string","Exact frozen donor raw required: "+p);
    U.alias("history/frozen_seeded_repair1_operations/"+p,F.mapping[p]);
  }
  const decoder=U.derive("templates/owned_decoder/decode_owned_original.js",S.naming_pairs,{
    baseRaw:old("owned_decoder/decode_owned_original.js"),basePin:F.mapping["owned_decoder/decode_owned_original.js"],tag:"pending_owned_decoder_source"});
  const producer=U.derive("templates/print_retained_diagnostics.py",S.naming_pairs,{
    baseRaw:old("print_retained_diagnostics.py"),basePin:F.mapping["print_retained_diagnostics.py"],tag:"pending_diagnostic_producer"});
  const currentPin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  const protocol="p196-native-seeded-learner-trace-owned-original-compile-official-stdout-v1";
  const contract=JSON.parse(U.rename(old("owned_decoder/binding_contract.json")));
  contract.status="INERT_SOURCE_TEMPLATE_GENUINE_SEEDED_FULL_AND_CURRENT_PACKET_PENDING";
  contract.decoder=decoder;contract.producer=producer;contract.protocol=protocol;
  contract.scope={module:S.constants.module,source:currentPin(S.source_pin),endpoint_count:S.endpoints.length,endpoints:U.clone(S.endpoints),
    accepted_dependencies:null,prospective_dependencies:42,prospective_target_closure:43,current_genuine_FULL_dependencies:41,pending_FULL_dependencies:1};
  contract.parent_decoder={commit:F.commit,source:F.mapping["owned_decoder/decode_owned_original.js"],contract:F.mapping["owned_decoder/binding_contract.json"],
    source_retained_without_evaluation:true,accepted_donor_source_history_retained:true};
  contract.current_source_repair="MIXED_THREE_CLOSED_BINDERS_SOURCE_API_ACCEPTED_FIRST_COMPILE_PENDING";
  contract.current_source_API={commit:S.constants.source_API_commit,...currentPin(S.api_pin)};
  contract.current_Root_source_API={commit:S.constants.Root_API_commit,...currentPin(S.Root_API_pin)};
  contract.branch=S.constants.branch;contract.workflow_path=S.constants.workflow;contract.package=S.constants.prefix;
  contract.runtime=S.constants.root+"/"+S.constants.runtime;contract.staging=S.constants.staging;
  contract.preparation_complete=false;contract.execution_authorized=false;contract.current_genuine_Seeded_FULL=null;
  contract.current_plan=null;contract.current_source_manifest=null;contract.current_operations_commit=null;
  const contractPin=U.json("templates/owned_decoder/binding_contract.json",contract);
  const stdout=JSON.parse(U.rename(old("stdout_export_contract.json")));
  stdout.status="INERT_SOURCE_TEMPLATE_GENUINE_SEEDED_FULL_AND_CURRENT_PACKET_PENDING";
  stdout.protocol=protocol;stdout.producer=producer;stdout.source=currentPin(S.source_pin);
  stdout.source_stages.endpoint_count=S.endpoints.length;
  stdout.current_source_repair=contract.current_source_repair;stdout.preparation_complete=false;stdout.execution_authorized=false;
  const stdoutPin=U.json("templates/stdout_export_contract.json",stdout);
  const budget=JSON.parse(old("stdout_budget.json"));
  budget.schema="p196-native-seeded-learner-trace-original-stdout-budget-v1";
  budget.preparation_complete=false;budget.execution_authorized=false;
  const budgetPin=U.json("templates/stdout_budget.json",budget);
  const metadata=U.json("metadata/mixed_seeded_pending_diagnostic_binding.json",{
    schema:"p196-inert-pending-diagnostic-binding-v1",source_only:true,
    retained_donor:{commit:F.commit,producer:F.mapping["print_retained_diagnostics.py"],decoder:F.mapping["owned_decoder/decode_owned_original.js"]},
    producer,decoder,contract:contractPin,stdout_contract:stdoutPin,budget:budgetPin,
    named_function:"decodeNativeSeededLearnerTraceOwnedCompileAndOfficialDiagnostics",
    source_programs_executed:0,decoder_invocations:0,producer_invocations:0,fixtures_invoked:0,
    unchanged_role_count:37,expected_success_exports:34,
    endpoints:U.clone(S.endpoints),endpoint_count:S.endpoints.length,
    current_source:currentPin(S.source_pin),source_API:S.api_pin,Root_source_API:S.Root_API_pin,
    unchanged_original_byte_cap:67108864,unchanged_file_byte_cap:4194304,unchanged_total_byte_cap:16777216,unchanged_chunk_bytes:3072,
    current_genuine_FULL:41,pending_genuine_FULL:1,prospective_dependencies:42,prospective_closure:43,
    new_genuine_Seeded_FULL:null,current_operations_commit:null,actual_original_tuple:null,
    final_plan_and_manifest_pending:true,preparation_complete:false,execution_authorized:false,P196:"UNRESOLVED"});
  S.pending_decoder_pin=decoder;S.pending_producer_pin=producer;S.pending_decoder_contract_pin=contractPin;
  S.pending_stdout_contract_pin=stdoutPin;S.pending_stdout_budget_pin=budgetPin;S.pending_diagnostic_binding_pin=metadata;
  S.completed_stages.push("F_INERT_DIAGNOSTIC_SOURCE_AND_BINDINGS_PENDING_GENUINE_FULL");
  return S;
}