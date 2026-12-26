function buildInactiveNativeNine(input) {
  const parse = key => JSON.parse(input.documents[key].text);
  const api=parse("api"), sourceRows=parse("sources").files, auditRows=parse("audits").files;
  const types=parse("types"), closure=parse("closure"), run=parse("runtimeInputs");
  const parent=JSON.parse(input.parent_manifest);
  const modules=api.modules.map(x=>x.module), endpoints=api.modules.flatMap(x=>x.endpoints);
  const short=m=>m.split(".").at(-1);
  const source_path=m=>"lean/"+m.replaceAll(".","/")+".lean";
  const product_paths=m=>[".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(s=>"lean/.lake/build/lib/lean/"+m.replaceAll(".","/")+s)
    .concat([".c",".c.hash"].map(s=>"lean/.lake/build/ir/"+m.replaceAll(".","/")+s));
  const counts=[8,0,10,10,23,9,9,9,9,24,9];
  if (modules.length!==9 || endpoints.length!==11 || JSON.stringify(endpoints.map(e=>e.explicit_argument_count))!==JSON.stringify(counts)) throw Error("scope");
  const imported=closure.source_nodes.filter(x=>!modules.includes(x.module)).map(x=>x.module);
  const plannedParent=[...Object.keys(parent.accepted_dependencies),...parent.targets.map(x=>x.module)];
  if(new Set(plannedParent).size!==63 || imported.length!==12)throw Error("conditional parent/import scope");
  const supplierModule=run.existing423.module;
  if(plannedParent.includes(supplierModule))throw Error("supplier unexpectedly in reference parent");
  const plannedRetained=[...plannedParent,supplierModule];
  const maps={
    APPLICATION_PACKET:input.packet,APPLICATION_RUNTIME:input.runtime,APPLICATION_PROJECT:input.project,
    APPLICATION_WORKFLOW:input.workflow,APPLICATION_STATUS:"INACTIVE_SOURCE_ONLY_PARENT239_UNBOUND",
    APPLICATION_MODULES:modules,
    APPLICATION_BLOBS:Object.fromEntries(api.modules.map(m=>[m.module,m.source_git_blob])),
    APPLICATION_SOURCE_INPUTS:api.modules.map(m=>({module:m.module,path:input.packet+"/sources/"+short(m.module)+".lean.txt",canonical_path:source_path(m.module),git_blob:m.source_git_blob,bytes:m.source_utf8_bytes})),
    APPLICATION_IMPORTS:Object.fromEntries(api.modules.map(m=>[m.module,m.project_imports])),
    APPLICATION_ENDPOINTS:Object.fromEntries(api.modules.map(m=>[m.module,m.endpoints.map(e=>e.name)])),
    APPLICATION_AUDITS:endpoints.map(e=>e.name),
    APPLICATION_SOURCE_AUDITS:Object.fromEntries(api.modules.map(m=>[m.module,[...sourceRows.find(x=>x.module===m.module).source.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1].startsWith("P196.")?x[1]:m.module+"."+x[1])])),
    APPLICATION_STANDARD_IMPORTS:[...new Set(api.modules.flatMap(m=>m.direct_imports.filter(dep=>!dep.startsWith("P196."))))],
    APPLICATION_SOURCE_GRAPH_STANDARD_IMPORTS:closure.standard_imports,
    APPLICATION_FRESH_DEPENDENCIES:Object.fromEntries(api.modules.map(m=>[m.module,m.project_imports.filter(x=>modules.includes(x))])),
    APPLICATION_PUBLIC_TYPES:Object.fromEntries(endpoints.map(e=>[e.name,e.full_public_type])),
    APPLICATION_RESULT_TYPES:Object.fromEntries(endpoints.map(e=>[e.name,e.result_type])),
    APPLICATION_EXPLICIT_ARGUMENT_COUNTS:Object.fromEntries(endpoints.map(e=>[e.name,e.explicit_argument_count])),
    APPLICATION_ARGUMENT_ORDER:Object.fromEntries(endpoints.map(e=>[e.name,e.argument_order])),
    APPLICATION_IMPORTED_AUDIT_INPUTS:auditRows.map(a=>({module:a.module,path:input.packet+"/imported_audits/"+short(a.module)+".lean.txt",git_blob:a.git_blob,bytes:a.utf8_bytes,endpoints:a.endpoints,explicit_arguments:a.explicit_arguments,full_example_headers:a.full_example_headers})),
    APPLICATION_IMPORTED_MODULES:imported,
    APPLICATION_SOURCE_GRAPH:closure.source_nodes.map(n=>({module:n.module,path:n.canonical_path,git_blob:n.source_git_blob,bytes:n.source_utf8_bytes,imports:n.direct_imports})),
    APPLICATION_SUPPORT_LITERALS:types.full_support_literals,
    APPLICATION_FRESH_PRODUCT_PATHS:modules.flatMap(product_paths),
    PLANNED_PARENT_MODULES_IF_ORIGINAL239_SUCCEEDS:plannedParent,
    PLANNED_RETAINED_MODULES_IF_ORIGINAL239_SUCCEEDS:plannedRetained,
    PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS:plannedRetained.flatMap(product_paths),
    PARENT239_REQUIRED_DEPENDENCY_SOURCES:run.pending_native18_parent.required_modules,
    ORIGINAL423:run.existing423,
    REQUIRED_FOUNDATION_MATCH:run.required_foundation_match,
    CANONICAL_VERIFIER:input.canonical_verifier,SOURCE_VALIDATOR:input.source_validator,
    RESOURCE_LIMITS:parent.resource_limits,
    SOURCE_ANNEX_INDEX:input.annex_index,SOURCE_ANNEX_PEER:input.annex_peer,
    UNCHANGED_HISTORICAL_REFERENCE:input.parent_reference
  };
  if (maps.APPLICATION_SOURCE_AUDITS && JSON.stringify(Object.values(maps.APPLICATION_SOURCE_AUDITS).flat())!==JSON.stringify(maps.APPLICATION_AUDITS)) throw Error("source print scope differs");
  const pyData=JSON.stringify(maps,null,2);
  if(pyData.includes("'''"))throw Error("raw Python string delimiter");
  const constants="# Inactive native9 constants. Future parent authority remains unbound.\nimport json\n\n_CONSTANTS = json.loads(r'''"+pyData+"''')\nglobals().update(_CONSTANTS)\n";
  const registry = {[input.project]:{
    id:input.project,title:"Nine-source incoming profiles, residue-compatible control and actual width/age bounds",
    scope:"Inactive source-only registry draft: nine new source modules, nine FIRST SAME-object replays, eleven full endpoint audits and120 explicit arguments. All exact canonical histories, joins, guards, correlated results and the fixed control remain unchanged. Original239 success is required before runtime. Reuse the existing accepted Agent423 seven-product set only after exact original-byte, Foundation-product, toolchain and key comparisons. No old supplier rebuild or replay, no actual occurrence claim, and no global resolution is asserted.",
    roots:modules,modules,endpoints:endpoints.map(e=>e.name),
    endpoint_modules:Object.fromEntries(api.modules.flatMap(m=>m.endpoints.map(e=>[e.name,m.module])))
  }};
  const sourceCopies=sourceRows.map(s=>({path:input.packet+"/sources/"+short(s.module)+".lean.txt",git_blob:s.git_blob,source:s.source,canonical_path:s.canonical_path}));
  const auditCopies=auditRows.map(a=>({path:input.packet+"/imported_audits/"+short(a.module)+".lean.txt",git_blob:a.git_blob,source:a.source,module:a.module}));
  const historicalRecords=["compatibility","originalVerification","originalDependencies","originalBinding","originalTrace","originalIndependentReview"].map(k=>({kind:k,path:input.packet+"/authority/"+k+".json",git_blob:input.supplier_records[k].git_blob,source:input.supplier_records[k].text}));
  const pending={
    schema:"p196-native-nine-parent239-pending-bindings-v1",
    status:"UNBOUND_NO_RUNTIME_ADMISSION",
    required_successful_parent:"original239",
    source_commit:null,base_commit:null,run_id:null,job_id:null,attempt:null,
    carrier:null,complete_member_binding:null,raw_receipts:null,raw_ledger:null,
    accepted_module_keys:null,compiled_products:null,ownership_files:null,
    current_parent_reader_path:null,current_parent_reader_git_blob:null,
    completed_parent_independent_review:null,
    current423_ledger_membership:null,current423_key_admission_policy:null,
    required_invariants:{
      parent_modules:63,parent_products:441,parent_fresh_first_replays:18,
      parent_full_endpoints:29,parent_explicit_arguments:321,
      source_rows:parent.targets.map(x=>({module:x.module,source_git_blob:x.source_git_blob})),
      effective_required_dependencies:run.pending_native18_parent.required_modules,
      reuse_existing_historical_validation:true,preserve_complete_nested_originals:true,
      receipt_cannot_authorize_restoration:true
    }
  };
  return {maps,constants,registry,pending,sourceCopies,auditCopies,historicalRecords,
    full_types_text:input.documents.types.text,full_types_git_blob:input.documents.types.git_blob,
    source_closure_text:input.documents.closure.text,source_closure_git_blob:input.documents.closure.git_blob,
    projected_counts:{condition:"ONLY_IF_ORIGINAL239_COMPLETES_AND_MATCHES_ALL_REQUIRED_BINDINGS",
      parent_modules:63,parent_products:441,existing423_modules:1,existing423_products:7,
      retained_modules:64,preserved_before_products:448,fresh_modules:9,fresh_products:63,
      final_products:511,full_endpoints:11,explicit_arguments:120,current_observed_counts:null},
    current_runtime:{base_commit:null,source_commit:null,run_id:null,job_id:null,attempt:null,carrier:null,
      receipt:null,ledger:null,keys:null,owner_count:null,ready:false},
    actions:{native:0,lean:0,python:0,controller_execution:0,provider:0,archive_acquisition:0,binary_read:0,ref:0}
  };
}
