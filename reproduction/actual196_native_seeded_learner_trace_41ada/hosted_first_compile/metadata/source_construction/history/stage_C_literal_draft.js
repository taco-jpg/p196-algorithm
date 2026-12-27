function(S,F,H,I,guardBody,U) {
  const {clone,need,check,raw,oldRaw,alias,put,json,rename,py,derive}=U,C=S.constants,N=S.counts;
  need(S.completed_stages.includes("B_GENUINE_FULL_AND_EXACT_RESTORATION"),"Genuine FULL metadata first");
  need(!S.completed_stages.includes("C_CURRENT_OPERATION_PROGRAMS"),"No constructor replay");
  const names=S.naming_pairs;
  S.harness_pin=derive("compile_source/harness/compile_new_module.py",[
    ...names,[F.accepted_pin.sha256,S.accepted_pin.sha256,1],[F.inputs_pin.sha256,S.inputs_pin.sha256,1],
    ["FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_40_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",1],
    ["!=38","!=40",3],["!=39","!=41",2],["!=76","!=80",2],["!=111","!="+N.protected_paths,2]]);
  const contract=clone(JSON.parse(oldRaw("compile_source/first_compile_contract.json")));
  contract.schema="p196-native-seeded-edge-trace-new-compile-contract-v1";
  contract.status="FROZEN_REVIEWED_SEEDED_EDGE_TRACE_SOURCE_ALL_IMPORTS_FULL";
  contract.module=C.module;contract.source_boundary_commit=C.source_commit;
  contract.source_sha256=S.source_pin.sha256;contract.source_bytes=S.source_pin.bytes;
  contract.source_review_sha256=S.api_pin.sha256;contract.source_review_status="PASS_NATIVE_SEEDED_EDGE_TRACE_SOURCE_API_REVIEW";
  contract.accepted_dependencies=contract.required_dependencies=40;contract.target_closure=41;
  contract.protected_paths=N.protected_paths;contract.prospective_compile_protection_entries=N.compile_protections;
  contract.harness_sha256=S.harness_pin.sha256;contract.execution_inputs_sha256=S.inputs_pin.sha256;
  contract.inventory_sha256=S.inventory_pin.sha256;contract.endpoint_plan_sha256=S.endpoint_pin.sha256;
  contract.accepted_import_receipt_sha256=S.accepted_pin.sha256;contract.requirements_sha256=S.requirements_pin.sha256;
  contract.endpoints=clone(C.endpoints);contract.endpoint_count=2;
  contract.historical_donor_full_fields={...contract.historical_donor_full_fields,
    native_cache_trace_full_acceptance_sha256:contract.native_cache_trace_full_acceptance_sha256,
    native_finite_label_full_acceptance_sha256:contract.native_finite_label_full_acceptance_sha256};
  delete contract.native_cache_trace_full_acceptance_sha256;delete contract.native_finite_label_full_acceptance_sha256;
  contract.constructor_full_acceptance_sha256=S.fulls[0].sha256;contract.finite_trace_full_acceptance_sha256=S.fulls[1].sha256;
  contract.source_Root_API_adoption_sha256=S.Root_API_pin.sha256;contract.dependency_union_sha256=I.dependency_union.pin.sha256;
  S.contract_pin=json("compile_source/first_compile_contract.json",contract);
  S.installer_pin=derive("install_new_source.py",[
    ...names,[F.contract_pin.sha256,S.contract_pin.sha256,1],[F.source_commit,C.source_commit,1],
    [F.source_pin.sha256,S.source_pin.sha256,1],["contract['protected_paths']==111","contract['protected_paths']=="+N.protected_paths,1]]);
  S.restorer_pin=derive("restore_inputs.py",[
    ...names,[F.req_pin.sha256,S.requirements_pin.sha256,2],[F.index_pin.sha256,S.index_pin.sha256,1],
    ["CHECKOUT_INDEX_BYTES = "+F.index_pin.bytes,"CHECKOUT_INDEX_BYTES = "+S.index_pin.bytes,1],
    [F.index.git_tree,S.index.git_tree,1],["== 79","== "+N.checkout_payloads,2],
    ["== "+F.index.total_payload_bytes,"== "+N.checkout_bytes,1],
    ["int('111')","int('"+N.protected_paths+"')",2],["int('109')","int('"+N.distinct_payloads+"')",1],
    ["'source_object_import_pairs': 38","'source_object_import_pairs': 40",1],
    ["['accepted_dependencies'] == 38","['accepted_dependencies'] == 40",1],
    ["['required_dependencies'] == 38","['required_dependencies'] == 40",1],
    ["['target_closure'] == 39","['target_closure'] == 41",1]]);
  S.official_helper_pin=clone(F.mapping["official/replay_owned_module.py"]);
  S.official_wrapper_pin=derive("official/run_same_object.py",[
    ...names,[F.source_pin.sha256,S.source_pin.sha256,1],["SOURCE_BYTES = 6464","SOURCE_BYTES = "+S.source_pin.bytes,1],
    ["== 38","== 40"],["== 39","== 41"],["== 111","== "+N.protected_paths,1],
    ["== 112","== "+N.compile_protections,1],["== 134","== "+N.official_protections,2],
    ["accepted 38 imports and additive 39-module closure","accepted 40 imports and additive 41-module closure",1],
    ["All 111 original inputs","All "+N.protected_paths+" original inputs",1],
    ["Exact 111 prior and 23 current","Exact "+N.protected_paths+" prior and 23 current",1]]);
  const guardOld=oldRaw("require_actual_dependencies.py");
  const definitions=guardOld.slice(guardOld.indexOf("def need("),guardOld.indexOf("def require_dependencies("));
  const head='#!/usr/bin/env python3\n"""Bind genuine Constructor and FiniteTrace FULL records; preserve all accepted donor inputs."""\nimport hashlib\nimport json\nfrom pathlib import Path\nimport re\nimport sys\n\nsys.dont_write_bytecode = True\n';
  const constants={
    ROOT:{python:"Path("+py(C.root)+")"},MODULE:C.module,SOURCE_PIN:S.source_pin,
    SOURCE_COMMIT:C.source_commit,SOURCE_API:{path:"compile_source/independent_source_API_review.json",...S.api_pin},
    SOURCE_API_COMMIT:C.peer_commit,SOURCE_API_GATE:I.source_API_peer.data.compile_gate,
    ROOT_API:{path:"reference/current_Root_source_API_adoption.json",...S.Root_API_pin},
    ROOT_API_COMMIT:C.Root_API_commit,UNION:{path:"reference/dependency_union.json",...I.dependency_union.pin},
    DONOR:S.donor_descriptors,DONOR_COMMIT:C.donor_commit,DIRECT:C.direct,ENDPOINTS:C.endpoints,FULLS:S.fulls,COUNTS:N};
  const declaration=Object.entries(constants).map(([key,value])=>key+" = "+(value?.python??py(value))).join("\n")+"\n\n";
  const guard=head+declaration+definitions+guardBody;
  S.guard_pin=derive("require_actual_dependencies.py",[[guardOld,guard,1]]);
  check("new_guard_retains_six_byte_identity_utilities",
    guard.slice(guard.indexOf("def need("),guard.indexOf("def require_dependencies("))===definitions,
    {retained_functions:["need","sha","relative","read","pinned","field"],new_current_binding_function:"require_dependencies",invocations:0});
  S.parent_inventory_pin=alias("history/parent_source_inventory.json",S.parent_inventory_pin);
  const shapeOld=JSON.parse(oldRaw("expected_official_protection_shape.json"));
  const newPaths=shapeOld.newly_bound_paths.map(row=>({...clone(row),path:rename(row.path)}));
  const shape={schema:"p196-native-seeded-edge-trace-expected-original-verification-protection-shape-v1",
    source_only:true,original_fixed_files:clone(S.execution_inputs.protected_files),newly_bound_paths:newPaths,
    original_fixed_count:N.protected_paths,newly_bound_count:newPaths.length,expected_complete_count:N.official_protections,
    workspace_is_symbolic_until_original_predecode_binding:true,actual_proof_calls:0};
  S.shape_pin=json("expected_official_protection_shape.json",shape);
  check("new_official_protection_union_has_exact_23_current_additions",
    newPaths.length===23&&new Set([...S.execution_inputs.protected_files.map(x=>x.path),...newPaths.map(x=>x.path)]).size===N.official_protections,
    {prior:N.protected_paths,new_current:23,complete:N.official_protections,no_overwritten_inherited_paths:true});
  const decoder=clone(F.decoder_contract);
  decoder.schema="p196-native-seeded-edge-trace-first-compile-official-decoder-binding-v1";
  decoder.function_name="decodeNativeSeededEdgeTraceOwnedCompileAndOfficialDiagnostics";
  decoder.decoder=clone(S.mapping["owned_decoder/decode_owned_original.js"]);
  decoder.producer=clone(S.mapping["print_retained_diagnostics.py"]);
  decoder.protocol=rename(decoder.protocol);
  decoder.scope={module:C.module,source:clone(S.source_pin),endpoint_count:2,endpoints:clone(C.endpoints),accepted_dependencies:40,total_closure:41};
  decoder.parent_decoder={commit:C.donor_commit,source:clone(F.mapping["owned_decoder/decode_owned_original.js"]),
    contract:clone(F.mapping["owned_decoder/binding_contract.json"]),source_retained_without_evaluation:true,
    accepted_donor_source_history_retained:true};
  S.decoder_contract=decoder;S.decoder_contract_pin=json("owned_decoder/binding_contract.json",decoder);
  const stdout=clone(JSON.parse(oldRaw("stdout_export_contract.json")));
  stdout.schema="p196-native-seeded-edge-trace-compile-official-stdout-export-contract-v1";
  stdout.protocol=decoder.protocol;stdout.producer=clone(S.mapping["print_retained_diagnostics.py"]);
  S.stdout_pin=json("stdout_export_contract.json",stdout);
  const intake=clone(JSON.parse(oldRaw("original_intake_contract.json")));
  intake.schema="p196-native-seeded-edge-trace-first-compile-official-original-intake-v1";
  intake.decoder={...clone(S.mapping["owned_decoder/decode_owned_original.js"]),function:decoder.function_name};
  intake.producer=clone(S.mapping["print_retained_diagnostics.py"]);intake.protocol=decoder.protocol;
  S.intake_pin=json("original_intake_contract.json",intake);
  S.coordinator_template_pairs=[
    ...names,["PROTECTED_COUNT = int('111')","PROTECTED_COUNT = int('"+N.protected_paths+"')",1],
    [F.api_pin.sha256,S.api_pin.sha256,1],[F.source_pin.sha256,S.source_pin.sha256,1],
    [", 6464)",", "+S.source_pin.bytes+")",2],["plan['source_bytes'] == 6464","plan['source_bytes'] == "+S.source_pin.bytes,1],
    ["BOUND_38_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_40_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",1],
    ["All seven exact Root finite-trace source and reference paths","All seven exact Root seeded-edge source and reference paths",1],
    ["Installed pairs equal all 38 actual accepted pairs","Installed pairs equal all 40 actual accepted pairs",1],
    ["== 38","== 40"],["== 39","== 41"],
    ["Actual 38-pair inventory with genuine NativeFiniteLabel and CacheTrace FULL records",
     "Actual 40-pair inventory with genuine Constructor and FiniteTrace FULL records",1],
    [JSON.stringify(F.direct).replaceAll(",",", "),JSON.stringify(C.direct).replaceAll(",",", "),1],
    ["native_finite_label_full_acceptance_sha256","constructor_full_acceptance_sha256"],
    ["native_cache_trace_full_acceptance_sha256","finite_trace_full_acceptance_sha256"],
    ["PASS_EXACT_ACCEPTED_NATIVE_LABEL_AND_CACHE_FULL_FINITE_TRACE_IMPORT_BINDING",
     "PASS_EXACT_ACCEPTED_CONSTRUCTOR_AND_FINITE_TRACE_FULL_SEEDED_EDGE_IMPORT_BINDING",1],
    ["        'restoration_additions_sha256': plan['restoration_additions_sha256'],",
     "        'restoration_additions_sha256': plan['restoration_additions_sha256'],\n"+
     "        'source_Root_API_adoption_sha256': plan['source_Root_API_adoption_sha256'],\n"+
     "        'dependency_union_sha256': plan['dependency_union_sha256'],",1]];
  S.coordinator_template_pin=derive("run_first_compile.py.template",S.coordinator_template_pairs);
  S.completed_stages.push("C_CURRENT_OPERATION_PROGRAMS");
  return {counts:N,programs:S.derivations.map(x=>({path:x.path,new:x.new})),checks:S.checks.length};
}
