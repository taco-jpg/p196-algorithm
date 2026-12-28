function buildPackingContracts(donor, state, templates, cfg, dep, full, sourceComponents, H) {
 if(!full.accepted||!full.contract)throw Error("Actual FULL contract required");
 const cp=x=>JSON.parse(JSON.stringify(x)),wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return {raw,pin:H.pinText(raw),data};};
 const files={...state.files,...templates},put=(p,d)=>{files[p]=wrap(d);return files[p];},desc=p=>({path:p,bytes:files[p].pin.bytes,sha256:files[p].pin.sha256});
 const publication=cp(sourceComponents.current_publication);
 const contracts={...cp(JSON.parse(donor.files["acceptance_contracts.json"].raw)),...cp(sourceComponents)};
 contracts.schema="p196-batch31-symbol-eight-parity-packing-0001-first-compile-acceptance-contracts-v1";
 contracts.source_inventory=desc("reference/accepted_source_inventory.json");
 contracts.accepted_parity={...cp(full.contract),actual_review:desc("reference/accepted_parity_FULL.json"),accepted_commit:full.commit,accepted_row:cp(state.additional_row)};
 put("acceptance_contracts.json",contracts);
 const binding=cp(JSON.parse(donor.files["dependency_binding.json"].raw));
 Object.assign(binding,{schema:"p196-batch31-symbol-eight-parity-packing-0001-first-compile-accepted-import-binding-v1",status:"BOUND_ACCEPTED_CORE_AND_PARITY_IMPORTS",
 source_commit:cfg.source_commit,module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,
 source_api_review:desc("compile_source/independent_source_API_review.json"),source_api_review_pending:false,
 accepted_dependencies:14,target_closure:15,protected_paths:state.counts.protected_paths,distinct_payloads:state.counts.distinct_payloads,
 original_source_inventory_sha256:files["reference/accepted_source_inventory.json"].pin.sha256,
 runtime_inventory_sha256:files["compile_source/harness/import_inventory.json"].pin.sha256,
 accepted_import_receipt_sha256:files["accepted_imports.json"].pin.sha256,
 source_path_aliases:[],accepted_module_pins:Object.fromEntries(state.inputs.inventory.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}])),
 Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:cfg.source_commit,
 current_publication:publication,parity_FULL_commit:full.commit,parity_FULL_review:desc("reference/accepted_parity_FULL.json"),
 additional_parity_source:dep.source,additional_parity_object:dep.object,additional_parity_custody:dep.custody,
 actual_target_object:null,source_only:true,execution_authorized:false});
 put("dependency_binding.json",binding);
 const contract=cp(JSON.parse(donor.files["compile_source/first_compile_contract.json"].raw));
 Object.assign(contract,{schema:"p196-batch31-symbol-eight-parity-packing-0001-first-compile-new-compile-contract-v1",
 status:"BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
 source_boundary_commit:cfg.source_commit,module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,
 source_review_sha256:cfg.source_API.sha256,source_review_status:cfg.source_API.status,
 harness_sha256:files["compile_source/harness/compile_new_module.py"].pin.sha256,
 execution_inputs_sha256:files["compile_source/harness/execution_inputs.json"].pin.sha256,
 inventory_sha256:files["compile_source/harness/import_inventory.json"].pin.sha256,
 endpoint_plan_sha256:files["compile_source/harness/endpoint_plan.json"].pin.sha256,
 requirements_sha256:files["requirements.json"].pin.sha256,
 accepted_import_receipt_sha256:files["accepted_imports.json"].pin.sha256,
 accepted_dependencies:14,target_closure:15,protected_paths:state.counts.protected_paths,
 prospective_compile_protection_entries:state.counts.compile_protections,prospective_official_protection_entries:state.counts.official_protections,
 endpoint_count:10,endpoints:cfg.endpoints,planned_fresh_endpoint_count:10,target_axiom_print_commands:10,
 Root_source_API_commit:cfg.source_commit,Root_source_API_review_sha256:cfg.Root_source_API.sha256,
 additional_parity_FULL:{commit:full.commit,...full.pin},actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null});
 put("compile_source/first_compile_contract.json",contract);
 const rename=s=>s.split("Batch31SymbolEightParity0001").join(cfg.name).split("batch31_symbol_eight_parity_0001").join(cfg.slug).split("batch31-symbol-eight-parity-0001").join(cfg.dash);
 const shape=JSON.parse(rename(donor.files["expected_official_protection_shape.json"].raw));
 shape.schema="p196.batch31_symbol_eight_parity_packing0001.exact_official_protection_shape.v1";
 shape.module=cfg.module;shape.original_fixed_files=cp(state.inputs.execution_inputs.protected_files);
 shape.original_fixed_paths=shape.original_fixed_files.map(r=>r.path);shape.original_fixed_count=shape.original_fixed_files.length;
 shape.newly_bound_count=shape.newly_bound_paths.length;shape.expected_complete_count=shape.original_fixed_count+shape.newly_bound_count;
 if(shape.original_fixed_count!==38||shape.newly_bound_count!==23||shape.expected_complete_count!==61)throw Error("Concrete protection union");
 put("expected_official_protection_shape.json",shape);
 const sourceAPI={path:"compile_source/independent_source_API_review.json",...files["compile_source/independent_source_API_review.json"].pin,
 schema:cfg.source_API.schema,status:cfg.source_API.status,Git_commit:cfg.source_commit,canonical_source_bundle:cfg.source_commit,
 canonical_path:cfg.source_prefix+"/"+cfg.source_API.path};
 const rootAPI={path:"reference/current_Root_source_API_review.json",...files["reference/current_Root_source_API_review.json"].pin,
 schema:cfg.Root_source_API.schema,status:cfg.Root_source_API.status,Git_commit:cfg.source_commit,canonical_source_bundle:cfg.source_commit,
 canonical_path:cfg.source_prefix+"/"+cfg.Root_source_API.path};
 const budget=cp(JSON.parse(donor.files["metadata/first_attempt_budget.json"].raw));
 Object.assign(budget,{schema:"p196.batch31_symbol_eight_parity_packing0001.first_attempt_budget.v1",source:cfg.source,source_API:sourceAPI,Root_source_API:rootAPI,
 rationale:"Use the accepted Packing8116 source/API finite limits for one new target compile and same produced object verification. The genuine Parity dependency is restored from accepted bytes; no imported theorem or finite count is reexecuted during preparation."});
 put("metadata/first_attempt_budget.json",budget);
 return {files,contracts,binding,compile_contract:contract,official_shape:shape,source_API_binding:sourceAPI,Root_source_API_binding:rootAPI};
}