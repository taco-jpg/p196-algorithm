function compareUncoveredCurrentDiscriminants(s, donorManifest) {
 const f=s.files,o=s.objects,rows=[];
 function check(name,program,span,path,field,expected){
  const observed=path==="source_manifest.json"?donorManifest[field]:o[path][field];
  rows.push({name,program,exact_source_span:span,data_path:path,field,expected,observed,pass:f[program].raw.includes(span)&&observed===expected});
 }
 check("harness.import_schema","compile_source/harness/compile_new_module.py",'data["schema"]!="p196-candidate110-seven-cell-accepted-imports-v1"',"accepted_imports.json","schema","p196-candidate110-seven-cell-accepted-imports-v1");
 check("harness.import_status","compile_source/harness/compile_new_module.py",'data["status"]!="FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS"',"accepted_imports.json","status","FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS");
 check("harness.execution_status","compile_source/harness/compile_new_module.py",'extra["status"]!="FROZEN_ACCEPTED_IMPORTS_ONLY"',"compile_source/harness/execution_inputs.json","status","FROZEN_ACCEPTED_IMPORTS_ONLY");
 const base="p196-generic-length-modulo-memory-0001-elaboration-repair1";
 check("restore.checkout_schema","restore_inputs.py","index['schema'] == '"+base+"-checkout-payload-index-v1'","checkout_payload_index.json","schema",base+"-checkout-payload-index-v1");
 check("restore.requirements_status","restore_inputs.py","requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'","requirements.json","status","BOUND_EXACT_ACCEPTED_CORE_INPUTS");
 check("dependency.binding_schema","require_actual_dependencies.py","binding['schema'] == '"+base+"-accepted-import-binding-v1'","dependency_binding.json","schema",base+"-accepted-import-binding-v1");
 check("dependency.binding_status","require_actual_dependencies.py","binding['status'] == 'BOUND_ACCEPTED_CORE_IMPORTS'","dependency_binding.json","status","BOUND_ACCEPTED_CORE_IMPORTS");
 check("dependency.contract_schema","require_actual_dependencies.py","contracts['schema'] == '"+base+"-acceptance-contracts-v1'","acceptance_contracts.json","schema",base+"-acceptance-contracts-v1");
 check("dependency.source_inventory_schema","require_actual_dependencies.py","source_inventory['schema'] == '"+base+"-import-inventory-v1'","reference/accepted_source_inventory.json","schema",base+"-import-inventory-v1");
 check("dependency.import_schema","require_actual_dependencies.py","import_receipt['schema'] == 'p196-candidate110-seven-cell-accepted-imports-v1'","accepted_imports.json","schema","p196-candidate110-seven-cell-accepted-imports-v1");
 check("dependency.import_status","require_actual_dependencies.py","import_receipt['status'] == 'FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS'","accepted_imports.json","status","FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS");
 check("dependency.execution_status","require_actual_dependencies.py","inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY'","compile_source/harness/execution_inputs.json","status","FROZEN_ACCEPTED_IMPORTS_ONLY");
 check("installer.contract_schema","install_new_source.py","contract['schema']=='"+base+"-new-compile-contract-v1'","compile_source/first_compile_contract.json","schema",base+"-new-compile-contract-v1");
 check("installer.contract_status","install_new_source.py","contract['status']=='BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION'","compile_source/first_compile_contract.json","status","BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION");
 check("installer.API_status","install_new_source.py","contract['source_review_status']=='"+s.config.source_API_status+"'","compile_source/first_compile_contract.json","source_review_status",s.config.source_API_status);
 check("coordinator.plan_status","run_first_compile.py","plan['status'] == 'BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION'","plan.json","status","BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION");
 check("coordinator.manifest_schema","run_first_compile.py","manifest['schema'] == 'p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1'","source_manifest.json","schema","p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1");
 check("coordinator.dispatch_mode","run_first_compile.py","dispatch['mode'] == 'FIRST_NEW_TARGET_COMPILE_THEN_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT'","plan.json","dispatch_mode","FIRST_NEW_TARGET_COMPILE_THEN_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT");
 return {schema:"p196.generic_length.repair1.current_consumer_discriminants.v1",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,previous_current_checks_replayed:0,source_programs_executed:0,
 previously_covered_selectors_adopted:["Current Root API typed selectors and exact schema/status","Coordinator review status bound to current plan, plus literal wrapper status","Decoder current protocol and producer source identity","Current source sizes, counts, sums, resource limits, helper aliases and parent inventory"],
 retained_accepted_future_guards:["Compiler-success and object gate","Same-object kernel and imported-axiom receipts","Restoration READY/installation statuses","Decoder per-frame statuses and no acceptance inference"],
 original_accepted_evidence_guards:"Unchanged NativeCNF report predicates and tool pins remain adopted from the exact accepted donor; no old proof validator replay.",
 manifest_schema_rule:"Preserve the exact inherited discriminator required by the coordinator; current module, source, package, pins and counts bind this repair."};
}
return compareUncoveredCurrentDiscriminants;
