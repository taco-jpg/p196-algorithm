function(S,R,H,make) {
 const {clone,need,check,json,derive,oldRaw,rename}=make(S,R,H),C=S.constants;
 const old=p=>JSON.parse(oldRaw(p));
 const pp=(text,items)=>items.filter(([a,b])=>a!==b&&text.includes(a)).map(([a,b])=>[a,b,text.split(a).length-1]);
 const sourceOld=old("plan.json").source_sha256;
 let path="compile_source/harness/compile_new_module.py";
 S.harness_pin=derive(path,pp(oldRaw(path),[...S.naming_pairs,
  [R.mapping["compile_source/harness/execution_inputs.json"].sha256,S.inputs_pin.sha256]]));
 const contract=old("compile_source/first_compile_contract.json");
 Object.assign(contract,{source_boundary_commit:C.source_commit,source_bytes:S.source_pin.bytes,source_sha256:S.source_pin.sha256,
  source_git_blob:S.source_pin.git_blob,source_review_sha256:S.api_pin.sha256,source_review_status:C.source_review_status,
  source_Root_API_adoption_sha256:S.Root_API_pin.sha256,endpoint_plan_sha256:S.endpoint_pin.sha256,
  execution_inputs_sha256:S.inputs_pin.sha256,harness_sha256:S.harness_pin.sha256,requirements_sha256:S.requirements_pin.sha256,
  current_source_repair:"closed_namespace_repair1",source_API_request_sha256:H.pin(R.bodies[R.mapping["compile_source/independent_source_API_review.json"].git_blob]||"").sha256});
 contract.source_API_request_sha256=S.source_API.review_request.sha256;
 S.contract=contract;S.contract_pin=json("compile_source/first_compile_contract.json",contract);
 path="install_new_source.py";
 S.installer_pin=derive(path,pp(oldRaw(path),[...S.naming_pairs,
  [R.mapping["compile_source/first_compile_contract.json"].sha256,S.contract_pin.sha256],
  [old("plan.json").compile_preparation_commit,C.source_commit],
  ["PASS_NATIVE_SEEDED_EDGE_TRACE_SOURCE_API_REVIEW",C.source_review_status],
  [sourceOld,S.source_pin.sha256]]));
 path="restore_inputs.py";
 S.restorer_pin=derive(path,pp(oldRaw(path),[...S.naming_pairs,
  [R.mapping["requirements.json"].sha256,S.requirements_pin.sha256],
  [R.mapping["checkout_payload_index.json"].sha256,S.index_pin.sha256],
  ["CHECKOUT_INDEX_BYTES = "+R.mapping["checkout_payload_index.json"].bytes,"CHECKOUT_INDEX_BYTES = "+S.index_pin.bytes],
  [old("checkout_payload_index.json").git_tree,S.index.git_tree],
  ["== "+old("checkout_payload_index.json").total_payload_bytes+" and","== "+S.index.total_payload_bytes+" and"]]));
 path="official/run_same_object.py";
 S.official_wrapper_pin=derive(path,pp(oldRaw(path),[...S.naming_pairs,[sourceOld,S.source_pin.sha256],
   ["SOURCE_BYTES = 7526","SOURCE_BYTES = "+S.source_pin.bytes]]));
 path="official/replay_owned_module.py";
 S.official_helper_pin=derive(path,pp(oldRaw(path),S.naming_pairs));
 path="workflow.yml.draft";
 S.workflow_pin=derive(path,pp(oldRaw(path),[...S.naming_pairs,
  ["name: First NativeSeededEdgeTrace compile and same-object verification","name: NativeSeededEdgeTrace closed namespace repair1 compile and same-object verification"],
  ["p196-native-seeded-edge-trace-first-compile-","p196-native-seeded-edge-trace-closed-namespace-repair1-compile-"],
  ["reproduction/actual196_native_seeded_edge_trace_41ada/source_0001",C.source_prefix],
  [C.old_runtime+"/prepared_source",C.runtime+"/prepared_source"]]));
 path="print_retained_diagnostics.py";S.producer_pin=derive(path,pp(oldRaw(path),S.naming_pairs));
 path="owned_decoder/decode_owned_original.js";
 S.decoder_function="decodeNativeSeededEdgeTraceClosedNamespaceRepair1OwnedCompileAndOfficialDiagnostics";
 S.decoder_pin=derive(path,pp(oldRaw(path),[...S.naming_pairs,
  ["decodeNativeSeededEdgeTraceOwnedCompileAndOfficialDiagnostics",S.decoder_function]]));
 const shape=old("expected_official_protection_shape.json");
 shape.original_fixed_files=clone(S.execution_inputs.protected_files);
 shape.newly_bound_paths=shape.newly_bound_paths.map(r=>({...r,path:rename(r.path)}));
 S.shape=shape;S.shape_pin=json("expected_official_protection_shape.json",shape);
 const decoder=old("owned_decoder/binding_contract.json");
 decoder.function_name=S.decoder_function;decoder.decoder=S.decoder_pin;decoder.producer=S.producer_pin;
 decoder.scope.source=clone(S.source_pin);
 decoder.parent_decoder={commit:C.donor_commit,source:R.mapping["owned_decoder/decode_owned_original.js"],
  contract:R.mapping["owned_decoder/binding_contract.json"],source_retained_without_evaluation:true,accepted_donor_source_history_retained:true};
 decoder.current_source_repair="closed_namespace_repair1";
 decoder.branch=C.branch;decoder.workflow_path=C.workflow;decoder.package=C.prefix;
 decoder.runtime=C.root+"/"+C.runtime;decoder.staging=C.staging;decoder.current_source_API={commit:C.source_api_commit,...S.api_pin};
 decoder.roles=clone(decoder.roles);
 S.decoder_contract=decoder;S.decoder_contract_pin=json("owned_decoder/binding_contract.json",decoder);
 const stdout=old("stdout_export_contract.json");
 stdout.source=S.source_pin;
 stdout.current_source_repair="closed_namespace_repair1";
 const replaceDeep=x=>Array.isArray(x)?x.map(replaceDeep):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,replaceDeep(v)])):typeof x==="string"?rename(x):x;
 const currentStdout=replaceDeep(stdout);
 if("producer" in currentStdout)currentStdout.producer=S.producer_pin;
 if("decoder" in currentStdout)currentStdout.decoder={...S.decoder_pin,function_name:S.decoder_function};
 S.stdout=currentStdout;S.stdout_pin=json("stdout_export_contract.json",currentStdout);
 const intake=old("original_intake_contract.json");
 intake.decoder={...S.decoder_pin,function:S.decoder_function};intake.producer=S.producer_pin;
 intake.current_source_repair="closed_namespace_repair1";intake.branch=C.branch;intake.workflow_path=C.workflow;
 intake.previous_original_and_decoder_permanently_closed={source_commit:S.failure_history.original_tuple.source_commit,
  run_id:S.failure_history.original_tuple.run_id,job_id:S.failure_history.original_tuple.job_id,original_requests:1,decoder_invocations:1,archive_reads:0,Root_adoption:S.failure_history.Root_adoption};
 S.intake_pin=json("original_intake_contract.json",intake);
 check("new_resources_and_protection_shape_unchanged",
  contract.protected_paths===123&&contract.prospective_compile_protection_entries===124&&
  shape.original_fixed_files.length===123&&shape.newly_bound_paths.length===23&&shape.expected_complete_count===146&&
  contract.compiler_timeout_seconds===60&&contract.address_space_limit_bytes===8589934592&&contract.lean_threads===1&&
  contract.stack_kib===262144&&contract.warning_as_error===true,
  {contract:S.contract_pin,shape:S.shape_pin,resource_limits_raised:false});
 check("new_decoder_and_producer_only_exact_path_derivatives",
  decoder.roles.length===37&&decoder.role_count===37&&decoder.maximum_original_utf8_bytes===67108864&&
  decoder.maximum_file_bytes===4194304&&decoder.maximum_total_bytes===16777216&&
  JSON.stringify(decoder.roles)===JSON.stringify(old("owned_decoder/binding_contract.json").roles),
  {decoder:S.decoder_pin,producer:S.producer_pin,roles:37,invocations:0,old_algorithm_and_caps:"RETAINED_UNEVALUATED"});
 S.completed_stages.push("C1");S.constructor_data_invocations++;return S;
}