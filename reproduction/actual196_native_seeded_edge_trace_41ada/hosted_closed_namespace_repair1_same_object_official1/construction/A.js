function(D,I,make,H) {
  const C={
    root:"/workspace/scratch/41adaf5a294f",
    donor_commit:"ad9c178009c56681e859d20f72f28a5e5c5141dc",
    donor_tree:"96e571da18bf4325e8e86ccac3f1fe45cb6418e2",
    donor_owned_tree:"45c88ea19c78dc39968f2ec42d5118e49b7dbc40",
    donor_prefix:"reproduction/actual196_native_seeded_edge_trace_41ada/hosted_closed_namespace_repair1_compile",
    prefix:"reproduction/actual196_native_seeded_edge_trace_41ada/hosted_closed_namespace_repair1_same_object_official1",
    branch:"research/41ada-native-seeded-edge-trace-closed-namespace-repair1-same-object-official1",
    workflow:".github/workflows/research-41ada-native-seeded-edge-trace-closed-namespace-repair1-same-object-official1.yml",
    old_runtime:"native_seeded_edge_trace/closed_namespace_repair1_compile",
    runtime:"native_seeded_edge_trace/closed_namespace_repair1_same_object_official1",
    old_stage:"/tmp/p196_native_seeded_edge_trace_closed_namespace_repair1_compile_staging/NativeSeededEdgeTrace/attempt_0001",
    custody_commit:"984510254767c1350d7878b9277bf22eee70ede3",
    custody_tree:"72b2b4053745ce568aceef062f550e537b806868",
    custody_prefix:"reproduction/actual196_native_seeded_edge_trace_41ada/closed_namespace_repair1_original_52051090231/complete_custody",
    original_tuple:{source_commit:"f730928bbec6205e6a793250647e95a30679e5ce",
      source_tree:"80e5bc269b7d7730247cabb2ac4980fc65725543",
      operations_parent:"ad9c178009c56681e859d20f72f28a5e5c5141dc",
      run_id:52051090231,job_id:160942058639,run_attempt:1,event:"push",
      branch:"research/41ada-native-seeded-edge-trace-closed-namespace-repair1-compile",
      workflow_path:".github/workflows/research-41ada-native-seeded-edge-trace-closed-namespace-repair1-compile.yml"},
    required_review_status:"PASS_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_SAME_OBJECT_OFFICIAL_ONLY_PACKET",
    required_decoder_status:"PASS_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_SAME_OBJECT_OFFICIAL_ONLY_DECODER_SOURCE",
    dispatch_schema:"p196-native-seeded-edge-trace-closed-namespace-repair1-same-object-official-only-dispatch-v1",
    dispatch_mode:"SAME_OBJECT_OFFICIAL_ONLY",
    protocol:"p196-native-seeded-edge-trace-closed-namespace-repair1-same-object-official-only-stdout-v1",
    decoder_function:"decodeNativeSeededEdgeTraceClosedNamespaceRepair1SameObjectOfficialOnlyDiagnostics",
    original_compile_acceptance_pending:true
  };
  const S={schema:"p196-native-seeded-edge-trace-same-object-official-only-V8-construction-v1",
    constants:C,mapping:JSON.parse(JSON.stringify(D.mapping)),baseline_mapping:JSON.parse(JSON.stringify(D.mapping)),
    bodies:{...D.bodies},known_git_blobs:[...(D.known_git_blobs||[])],changes:[],derivations:[],checks:[],failures:[],
    completed_stages:[],constructor_data_invocations:0,preparation_complete:false,source_only:true,
    execution_authorized:false,compiler_calls:0,proof_calls:0,original_calls:0,decoder_invocations:0,
    old_validator_invocations:0,old_checks_replayed:0,activation_calls:0,ref_mutations:0,P196:"UNRESOLVED",
    naming_pairs:[]};
  const {clone,need,check,alias,put,json,treePin}=make(S,D,H);
  S.module=D.module;S.endpoints=clone(D.endpoints);S.source_pin=clone(D.source_pin);
  S.original_object={bytes:132912,sha256:"07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26",git_blob:"b5e739155d9f77e4d0353ac473d5f9007f773880"};
  S.original_manifest=clone(I.manifest);
  S.original_manifest_pin=alias("original_compile_evidence/complete_custody_manifest.json",I.manifest_pin);
  S.bodies[I.manifest_pin.git_blob]=I.manifest_raw;
  S.custody_aliases=[];
  for(const row of I.manifest.files) {
    const pin=alias("original_compile_evidence/"+row.path,row);
    if(I.raws[row.role]!==undefined) S.bodies[row.git_blob]=I.raws[row.role];
    S.custody_aliases.push({...row,package_path:pin.path});
  }
  for(const row of S.custody_aliases) if(!S.known_git_blobs.includes(row.git_blob))S.known_git_blobs.push(row.git_blob);
  alias("original_compile_evidence/NativeSeededEdgeTrace.lean.txt",S.source_pin);
  alias("original_compile_evidence/NativeSeededEdgeTrace.olean",S.original_object);
  alias("history/original_closed_namespace_repair1_compile/plan.json",D.plan_pin);
  alias("history/original_closed_namespace_repair1_compile/run_first_compile.py",D.coordinator_pin);
  alias("history/original_closed_namespace_repair1_compile/official/run_same_object.py",D.official_wrapper_pin);
  S.cache_reference_pin=put("reference/accepted_cache_official_only/run_first_official.py",I.cache_reference.raw);
  S.cache_reference_provenance_pin=json("reference/accepted_cache_official_only/provenance.json",{
    commit:"912f2af9e668bf5ad09cecb4588eb1bb679ebe7e",
    tree:"2a3710655e10fbc4718b882afd7be6fed6241e32",
    prefix:"reproduction/actual196_native_acceptance_cache_trace_41ada/hosted_checkout_total2_first_official",
    source:S.cache_reference_pin,role:"REFERENCE_ONLY_NOT_SEEDED_EXECUTABLE_DONOR",
    target_limits_inherited_from_Seeded:{timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144},
    reference_execution_calls:0,prior_acceptance_replayed:0});
  S.restoration=clone(D.requirements);
  S.restoration.schema="p196-native-seeded-edge-trace-same-object-official-only-restoration-v1";
  S.restoration.status="EXACT_ORIGINAL_COMPILED_OBJECT_AND_PRIOR_INPUTS";
  S.restoration.new_runtime_destination=C.root+"/"+C.runtime+"/hosted_runtime";
  S.restoration.new_target_object_in_inputs=true;
  S.restoration.source_only=true;S.restoration.execution_authorized=false;
  S.restoration.original_compile_requirement=D.requirements_pin;
  S.restoration.original_compiled_tuple=clone(C.original_tuple);
  S.restoration.original_protected_paths=123;
  S.restoration.actual_compile_protected_paths=124;
  S.restoration.original_compiler_calls=1;
  S.restoration.planned_new_target_compiles=0;
  S.restoration.actual_compiled_acceptance_pending=true;
  S.restoration_additions=[];S.stage_copies=[];
  const oldRuntime=C.root+"/"+C.old_runtime, target=C.root+"/anchored_successor_normalization/native/lean/"+S.module.replaceAll(".","/");
  function add(destination,pin,package_path,origin) {
    const existing=S.restoration.destinations.find(x=>x.path===destination);
    const row={path:destination,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256};
    need(!existing||JSON.stringify(existing)===JSON.stringify(row),"No changed original restoration destination");
    if(!existing) S.restoration.destinations.push(row);
    const prior=S.restoration.contents[pin.sha256];
    if(prior)need(prior.bytes===pin.bytes&&prior.sha256===pin.sha256,"Exact repeated restoration content");
    else S.restoration.contents[pin.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:pin.git_blob,
      sha256:pin.sha256,bytes:pin.bytes,commit:origin,package_path};
    S.restoration_additions.push({destination,row,content:S.restoration.contents[pin.sha256],package_path,
      inherited_content_locator_reused:!!prior});
    alias(package_path,pin);
  }
  add(target+".lean",S.source_pin,"original_compile_evidence/NativeSeededEdgeTrace.lean.txt",C.custody_commit);
  add(target+".olean",S.original_object,"original_compile_evidence/NativeSeededEdgeTrace.olean",C.custody_commit);
  for(const [relative,path] of [
    ["harness/compile_new_module.py","compile_source/harness/compile_new_module.py"],
    ["harness/execution_inputs.json","compile_source/harness/execution_inputs.json"],
    ["harness/import_inventory.json","compile_source/harness/import_inventory.json"],
    ["harness/endpoint_plan.json","compile_source/harness/endpoint_plan.json"],
    ["first_compile_contract.json","compile_source/first_compile_contract.json"],
    ["source_api_review.json","compile_source/independent_source_API_review.json"]]) {
    add(oldRuntime+"/"+relative,D.mapping[path],path,C.donor_commit);
  }
  const roles=["installation_receipt","compiled_only_report","compile_invocation","native_runtime_ready","compiler_workspace_receipt","compiler_workspace_log"];
  for(const role of roles) {
    const row=S.custody_aliases.find(x=>x.role===role);need(row,"Exact original role: "+role);
    add(row.original_path,row,row.package_path,C.custody_commit);
  }
  for(const role of ["compiler_stage_log","compiler_stage_started","compiler_stage_receipt","compiler_stage_mirrors","compiler_stage_object","compiler_stage_source_snapshot"]) {
    const row=S.custody_aliases.find(x=>x.role===role);need(row&&row.original_path.startsWith(C.old_stage+"/"),"Exact original stage role");
    const name=row.original_path.slice(C.old_stage.length+1),destination=oldRuntime+"/saved_compile_stage/"+name;
    add(destination,row,row.package_path,C.custody_commit);
    S.stage_copies.push({source:destination,destination:row.original_path,bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob,role});
  }
  S.restoration.destinations.sort((a,b)=>a.path.localeCompare(b.path));
  S.restoration.required_paths=S.restoration.destinations.length;
  S.restoration.distinct_payloads=Object.keys(S.restoration.contents).length;
  S.restoration.required_bytes=S.restoration.destinations.reduce((n,x)=>n+x.bytes,0);
  S.restoration.unique_bytes=Object.values(S.restoration.contents).reduce((n,x)=>n+x.bytes,0);
  S.restoration_pin=json("official_restoration_requirements.json",S.restoration);
  S.stage_copies_pin=json("original_stage_materialization.json",{
    schema:"p196-exact-original-compile-stage-byte-copy-v1",original_tuple:C.original_tuple,
    source_custody_commit:C.custody_commit,stage:C.old_stage,files:S.stage_copies,
    new_compiler_calls:0,source_reconstruction:false,original_log_access:0,
    fresh_hosted_restoration_only:true,closed_old_agent_runtime_access:false});
  S.restoration_additions_pin=json("official_restoration_additions.json",{
    original_requirements:D.requirements_pin,original_destinations:123,original_content_locators:120,
    additions:S.restoration_additions,new_required_paths:S.restoration.required_paths,
    new_distinct_payloads:S.restoration.distinct_payloads,stage_materialization:S.stage_copies_pin,
    all_original_123_destination_and_120_locator_rows_unchanged:true,new_target_compiles:0});
  const needed={};
  for(const content of Object.values(S.restoration.contents)) {
    const row=content.kind==="git_blob"?content:content.carrier;
    if(row){const entry={bytes:row.bytes,git_blob:row.blob,sha256:row.sha256};
      need(!needed[row.sha256]||JSON.stringify(needed[row.sha256])===JSON.stringify(entry),"Consistent checkout content");
      needed[row.sha256]=entry;}
  }
  S.entries=Object.values(needed).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  S.index={schema:"p196-native-seeded-edge-trace-same-object-official-only-checkout-index-v1",
    repository:"taco-jpg/p196-algorithm",relative_directory:"official_checkout_payloads",
    entry_count:S.entries.length,git_tree:treePin(S.entries),entries:S.entries,
    total_payload_bytes:S.entries.reduce((n,x)=>n+x.bytes,0),maximum_payload_bytes:Math.max(...S.entries.map(x=>x.bytes)),
    origin_requirements:S.restoration_pin,original_compile_checkout_index:D.index_pin,
    original_90_checkout_entries_preserved:true,actual_network_payload_reads:0,actual_restoration_calls:0};
  for(const row of S.entries)alias("official_checkout_payloads/"+row.sha256,row);
  S.index_pin=json("official_checkout_payload_index.json",S.index);
  S.transport_pin=json("official_checkout_transport_contract.json",{
    schema:"p196-immutable-checkout-only-restoration-transport-v1",index:S.index_pin,
    tree:S.index.git_tree,entry_count:S.index.entry_count,total_bytes:S.index.total_payload_bytes,
    maximum_payload_bytes:S.index.maximum_payload_bytes,payload_network_fallback:false,
    payload_http_requests:0,payload_http_retries:0,original_90_payloads_retained_by_immutable_alias:true});
  S.counts={imports:40,closure:41,original_protected_paths:123,original_compile_protections:124,
    restored_paths:S.restoration.required_paths,distinct_payloads:S.restoration.distinct_payloads,
    checkout_payloads:S.entries.length,checkout_bytes:S.index.total_payload_bytes,checkout_maximum:S.index.maximum_payload_bytes,
    new_target_compiles:0,same_object_kernel:1,fresh_imported_axiom_invocations:1,ordered_endpoints:2};
  S.counts_pin=json("metadata/same_object_official_only/derived_counts.json",S.counts);
  S.actual_compile_binding={
    schema:"p196-native-seeded-edge-trace-saved-compile-to-new-official-binding-v1",
    status:"EXACT_SAVED_BYTES_PENDING_CURRENT_INDEPENDENT_AND_ROOT_COMPILE_ACCEPTANCE",
    original_compile_tuple:C.original_tuple,source_preparation_commit:D.constants.source_commit,
    module:S.module,source:S.source_pin,object:S.original_object,
    custody:{commit:C.custody_commit,tree:C.custody_tree,prefix:C.custody_prefix,manifest:S.original_manifest_pin},
    compiler_receipt:S.custody_aliases.find(x=>x.role==="compiler_stage_receipt"),
    compiled_only_report:S.custody_aliases.find(x=>x.role==="compiled_only_report"),
    compile_invocation:S.custody_aliases.find(x=>x.role==="compile_invocation"),
    installation_receipt:S.custody_aliases.find(x=>x.role==="installation_receipt"),
    original_import_inventory:D.inventory_pin,original_execution_inputs:D.inputs_pin,
    original_compile_contract:D.contract_pin,original_harness:D.harness_pin,
    original_protected_paths:123,original_compile_protections:124,accepted_imports:40,target_closure:41,
    original_compiler_invocations:1,original_wrapper_invocations:1,
    original_kernel_replays:0,original_fresh_imported_axiom_audits:0,
    original_original_log_requests:1,original_decoder_invocations:1,original_archive_reads:0,
    current_compile_peer:null,current_Root_compile_acceptance:null,actual_compile_acceptance_pending:true,
    new_official_tuple:{source_commit:null,source_tree:null,run_id:null,job_id:null,run_attempt:null},
    planned_new_target_compiles:0,planned_same_object_kernel:1,planned_fresh_imported_axiom_audits:1,
    endpoints:S.endpoints,full_kernel_acceptance:false,Root_only_activation:true,P196:"UNRESOLVED"};
  S.actual_compile_binding_pin=json("actual_compile_binding.pending.json",S.actual_compile_binding);
  check("new_saved_custody_alias_coverage",S.custody_aliases.length===25&&S.custody_aliases.every(x=>S.mapping[x.package_path].git_blob===x.git_blob),
    {manifest:S.original_manifest_pin,count:25,new_original_reads:0});
  check("new_original_boundary_preserved",
    D.requirements.destinations.every(x=>S.restoration.destinations.some(y=>JSON.stringify(x)===JSON.stringify(y)))&&
    Object.entries(D.requirements.contents).every(([k,v])=>JSON.stringify(v)===JSON.stringify(S.restoration.contents[k]))&&
    D.index.entries.every(x=>S.entries.some(y=>JSON.stringify(x)===JSON.stringify(y))),
    {original_paths:123,content_locators:120,checkout_payloads:90});
  check("new_stage_restoration_has_exact_saved_sources",S.stage_copies.length===6&&S.stage_copies.every(x=>
    S.restoration.destinations.some(y=>y.path===x.source&&y.sha256===x.sha256&&y.bytes===x.bytes)),
    {stage:C.old_stage,materialization:S.stage_copies_pin,compiler_calls:0});
  check("new_original_and_future_tuple_separation",
    S.actual_compile_binding.original_compile_tuple.run_id===52051090231&&
    Object.values(S.actual_compile_binding.new_official_tuple).every(x=>x===null)&&
    S.actual_compile_binding.planned_new_target_compiles===0,
    {pending_current_compile_acceptance:true,new_official_tuple:null,actual_compile_record_revalidated:false});
  S.completed_stages.push("A_exact_original_aliases_and_official_restoration");
  return S;
}