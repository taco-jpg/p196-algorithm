function buildPackingInputs(donor, prepared, cfg, dep, full, H, T) {
 if(!full||full.accepted!==true||!full.pin||!full.raw||!full.commit)throw Error("Genuine separately accepted Parity FULL is required");
 if(dep.source.bytes!==4595||dep.object.bytes!==328512||dep.full_acceptance===null)throw Error("Exact source/object/FULL dependency data required");
 const cp=x=>JSON.parse(JSON.stringify(x));
 const wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return {raw,pin:H.pinText(raw),data};};
 const files={...prepared};
 const add=(p,f)=>{files[p]=f;return f;};
 const put=(p,data)=>add(p,wrap(data));
 for(const p of ["reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/current_custody_inventory.json","download_bootstrap_artifacts.py","helpers/download_bootstrap_artifacts.py","restore_runtime_portable.py","helpers/restore_runtime_portable.py"])add(p,donor.files[p]);
 add("reference/accepted_parity_FULL.json",{raw:full.raw,pin:full.pin});
 const row={direct_p196_imports:["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"],module:dep.module,
  object:"anchored_successor_normalization/native/lean/"+dep.module.split(".").join("/")+".olean",
  object_bytes:dep.object.bytes,object_sha256:dep.object.sha256,object_git_blob:dep.object.git_blob,
  source:"anchored_successor_normalization/native/lean/"+dep.module.split(".").join("/")+".lean",
  source_bytes:dep.source.bytes,source_sha256:dep.source.sha256,source_git_blob:dep.source.git_blob};
 const modules=[...cp(donor.inputs.source_inventory.modules),row];
 const sourceInventory={
  schema:"p196-batch31-symbol-eight-parity-packing-0001-first-compile-import-inventory-v1",
  status:"FROZEN_14_ACCEPTED_SOURCE_OBJECT_PAIRS",
  module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,
  direct_p196_imports:cfg.direct_imports,accepted_import_module_count:14,pending_import_module_count:0,target_closure_module_count:15,modules,
  origin:{inherited_core13:{operations_commit:cfg.donor.commit,source_inventory:donor.files["reference/accepted_source_inventory.json"].pin,rows:13,old_proof_replays:0},
   additional_parity:{module:dep.module,source:dep.source,object:dep.object,custody:dep.custody,Root_FULL:{commit:full.commit,...full.pin}}},
  source_recompiles:0,old_import_replays:0,source_review_commit:cfg.source_commit,Root_source_API_commit:cfg.source_commit
 };
 const srcInv=put("reference/accepted_source_inventory.json",sourceInventory);
 const inventory={schema:"p196-batch31-symbol-eight-parity-packing-0001-first-compile-runtime-import-inventory-v1",
  status:"FROZEN_ACCEPTED_IMPORTS_ONLY",module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,
  accepted_dependency_modules:14,prospective_total_module_closure:15,direct_p196_imports:cfg.direct_imports,
  source_inventory_sha256:srcInv.pin.sha256,modules:cp(modules),source_path_aliases:[],old_import_compiles:0,old_import_replays:0,required_dependency_modules:14,pending_full_dependency_modules:0};
 const inv=put("compile_source/harness/import_inventory.json",inventory);
 const protectedImports=modules.flatMap(row=>["source","object"].map(k=>({path:"/workspace/scratch/41adaf5a294f/"+row[k],sha256:row[k+"_sha256"],bytes:row[k+"_bytes"]})));
 const accepted={schema:"p196-candidate110-seven-cell-accepted-imports-v1",status:"FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS",accepted_dependency_modules:14,target_closure_modules:15,source_inventory_sha256:srcInv.pin.sha256,protected_files:protectedImports,compiler_calls:0,old_proof_replays:0};
 const receipt=put("accepted_imports.json",accepted);
 const oldRoot=donor.plan.package,oldD="/workspace/scratch/41adaf5a294f/batch31_symbol_eight_parity_0001/first_compile";
 const requirements=cp(donor.inputs.requirements);
 requirements.schema="p196-batch31-symbol-eight-parity-packing-0001-first-compile-restoration-requirements-v1";
 requirements.status="BOUND_EXACT_ACCEPTED_CORE_AND_PARITY_FULL_INPUTS";
 requirements.compile_preparation_commit=cfg.source_commit;requirements.accepted_dependencies=14;requirements.target_closure=15;
 requirements.new_runtime_destination=cfg.slug+"/first_compile/hosted_runtime";
 requirements.destinations=requirements.destinations.filter(x=>!x.path.startsWith(oldD+"/"));
 requirements.contents=Object.fromEntries(Object.entries(requirements.contents).filter(([sha])=>requirements.destinations.some(x=>x.content_key===sha)));
 const addContent=(path,pin,packagePath,origin)=>{
  requirements.destinations.push({path,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256});
  requirements.contents[pin.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,origin,package_path:packagePath};
 };
 add("reference/accepted_parity_source.lean",{raw:donor.files["compile_source/Batch31SymbolEightParity0001.lean.txt"].raw,pin:dep.source});
 add("reference/accepted_parity_object.olean",{raw:null,pin:dep.object,existing_git_blob:true,binary:true,custody:dep.custody});
 addContent("/workspace/scratch/41adaf5a294f/"+row.source,dep.source,"reference/accepted_parity_source.lean","GENUINE_PARITY_FULL_IMPORT_SOURCE");
 addContent("/workspace/scratch/41adaf5a294f/"+row.object,dep.object,"reference/accepted_parity_object.olean","GENUINE_PARITY_FULL_IMPORT_OBJECT");
 const evidence=[
  ["accepted_imports.json","accepted_imports.json"],
  ["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],
  ["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],
  ["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],
  ["source_api_review.json","compile_source/independent_source_API_review.json"],
  ["source_Root_API_review.json","reference/current_Root_source_API_review.json"],
  ["reviewed_input/Batch31SymbolEightParityPacking0001.lean.txt","compile_source/Batch31SymbolEightParityPacking0001.lean.txt"],
  ["accepted_dependencies/parity_FULL_acceptance.json","reference/accepted_parity_FULL.json"]
 ];
 for(const [dest,p]of evidence)addContent(cfg.runtime_root+"/"+dest,files[p].pin,p,"EXACT_CURRENT_SOURCE_OR_ACCEPTANCE_EVIDENCE");
 requirements.required_paths=requirements.destinations.length;requirements.distinct_payloads=Object.keys(requirements.contents).length;
 requirements.required_bytes=requirements.destinations.reduce((a,x)=>a+x.bytes,0);requirements.unique_bytes=Object.values(requirements.contents).reduce((a,x)=>a+x.bytes,0);
 delete requirements.exact_13_accepted_import_pairs;requirements.exact_14_accepted_import_pairs=true;
 requirements.additional_parity_FULL_bound=true;requirements.additional_parity_FULL_sha256=full.pin.sha256;
 requirements.inherited_import_pairs_and_tools_unchanged=true;requirements.source_API_roles_alias_one_exact_Root_record=false;
 requirements.source_api_review_pending=false;
 const req=put("requirements.json",requirements);
 const execution={schema:"p196-batch31-symbol-eight-parity-packing-0001-first-compile-execution-inputs-v1",status:"FROZEN_ACCEPTED_IMPORTS_ONLY",
  module:cfg.module,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,
  dependency_count:14,complete_closure_count:15,import_inventory_sha256:inv.pin.sha256,requirements_sha256:req.pin.sha256,
  protected_files:requirements.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})),old_import_compiles:0,old_import_replays:0,new_target_compile_executed:false,source_api_review_pending:false};
 put("compile_source/harness/execution_inputs.json",execution);
 const gitRows=Object.values(requirements.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 const bySha=new Map([...Object.values(donor.files),...Object.values(files)].map(f=>[f.pin.sha256,f]));
 for(const row of gitRows){
  const f=bySha.get(row.sha256);if(!f||f.pin.git_blob!==row.git_blob||f.pin.bytes!==row.bytes)throw Error("Unmaterialized exact Git payload "+row.sha256);
  add("checkout_payloads/"+row.sha256,f);
 }
 const checkoutTree=T(gitRows.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree;
 const index=cp(donor.inputs.checkout_index);
 index.schema="p196-batch31-symbol-eight-parity-packing-0001-first-compile-checkout-payload-index-v1";
 index.git_tree=checkoutTree;index.entries=gitRows;index.entry_count=gitRows.length;
 index.total_payload_bytes=gitRows.reduce((a,x)=>a+x.bytes,0);index.maximum_payload_bytes=Math.max(...gitRows.map(x=>x.bytes));
 index.direct_content_rows=gitRows.length;index.nested_carrier_rows=0;index.additional_distinct_nested_carriers=0;index.direct_content_bytes=index.total_payload_bytes;
 index.origin_requirements=req.pin;index.requirements_sha256=req.pin.sha256;
 const idx=put("checkout_payload_index.json",index);
 const transport=cp(JSON.parse(donor.files["checkout_transport_contract.json"].raw));
 transport.schema="p196-batch31-symbol-eight-parity-packing-0001-first-compile-checkout-transport-contract-v1";
 transport.scope="Batch31SymbolEightParityPacking0001 first strict compile, same-object kernel and fresh ten-endpoint audit";
 transport.accepted_dependency_modules=14;transport.complete_target_closure=15;transport.endpoint_count=10;transport.source_bytes=cfg.source.bytes;transport.source_sha256=cfg.source.sha256;transport.original_reviewed_source_commit=cfg.source_commit;
 transport.checkout={relative_directory:"checkout_payloads",git_tree:checkoutTree,unique_payloads:gitRows.length,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:{path:"checkout_payload_index.json",bytes:idx.pin.bytes,sha256:idx.pin.sha256}};
 transport.donor={commit:cfg.donor.commit,requirements:donor.files["requirements.json"].pin,accepted_pair_paths_unchanged:26,new_genuine_pair_paths:2,tool_paths_unchanged:2,additional_FULL:full.pin};
 transport.current_records={paths:requirements.required_paths,payloads:requirements.distinct_payloads,payloads_definition:"Distinct SHA256 content bodies; counts are derived from the current destination/content maps.",prospective_compile_protection_entries:requirements.required_paths+1,prospective_official_protection_entries:requirements.required_paths+23};
 transport.requirements={path:"requirements.json",bytes:req.pin.bytes,sha256:req.pin.sha256};
 put("checkout_transport_contract.json",transport);
 return {files,inputs:{source_inventory:sourceInventory,inventory,accepted_imports:accepted,requirements,execution_inputs:execution,checkout_index:index},counts:{accepted_dependencies:14,target_closure:15,physical_import_paths:protectedImports.length,protected_paths:requirements.required_paths,distinct_payloads:requirements.distinct_payloads,compile_protections:requirements.required_paths+1,official_protections:requirements.required_paths+23,checkout_payload_count:gitRows.length,checkout_payload_bytes:index.total_payload_bytes,checkout_maximum_payload_bytes:index.maximum_payload_bytes,checkout_payload_tree:checkoutTree},additional_row:row};
}