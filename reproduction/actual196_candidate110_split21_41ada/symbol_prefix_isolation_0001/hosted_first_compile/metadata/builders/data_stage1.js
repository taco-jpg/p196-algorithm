function buildDataStage1(input,h,treeFromRows) {
 const {cfg,donor,dc,mappings,source,peer,root,donorRows,canonicalRows,canonicalPins}=input;
 const H=new Function(input.helperRaw+";return {baseRenameText,baseRenameValue};")();
 const rename=raw=>H.baseRenameText(raw,mappings), V=v=>H.baseRenameValue(v,mappings);
 const F={}; const get=p=>JSON.parse(dc[p].raw);
 function raw(path,text,origin){F[path]={raw:text,pin:h.pinText(text),origin};try{F[path].value=JSON.parse(text)}catch(_){}return F[path];}
 function json(path,value){return raw(path,JSON.stringify(value,null,2)+"\n","NEW_CURRENT_METADATA");}
 function alias(path,pin,origin){F[path]={pin:{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob},origin};return F[path];}
 function desc(path){return {path,bytes:F[path].pin.bytes,sha256:F[path].pin.sha256};}
 const sourcePath="compile_source/"+cfg.name+".lean.txt";
 raw(sourcePath,source.raw,"EXACT_ACCEPTED_TARGET_SOURCE");
 raw("compile_source/independent_source_API_review.json",peer.raw,"EXACT_ACCEPTED_SOURCE_API_PEER");
 raw("reference/current_Root_source_API_review.json",root.raw,"EXACT_ACCEPTED_ROOT_SOURCE_API");
 for(const path of ["accepted_imports.json","reference/current_custody_inventory.json"]){raw(path,dc[path].raw,"UNCHANGED_ACCEPTED_DONOR_INPUT");}
 for(const path of ["reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","download_bootstrap_artifacts.py","restore_runtime_portable.py"]){
  const r=donorRows.find(r=>r.path===path);if(!r)throw Error("Missing donor alias "+path);alias(path,r,"EXACT_ACCEPTED_DONOR_ALIAS");
 }
 let v=V(get("reference/accepted_source_inventory.json"));
 Object.assign(v,{source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,source_review_commit:cfg.peer.commit,Root_source_API_commit:cfg.Root_API.commit,
 donor_source_inventory:{commit:donor.commit,...dc["reference/accepted_source_inventory.json"].pin}});
 json("reference/accepted_source_inventory.json",v);
 const req=V(get("requirements.json"));req.compile_preparation_commit=cfg.source_commit;
 const evidence=[
 ["accepted_imports.json","accepted_imports.json"],
 ["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],
 ["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],
 ["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],
 ["source_api_review.json","compile_source/independent_source_API_review.json"],
 ["source_Root_API_review.json","reference/current_Root_source_API_review.json"],
 ["reviewed_input/"+cfg.name+".lean.txt",sourcePath]
 ];
 const D="/workspace/scratch/41adaf5a294f/"+cfg.runtime_relative;
 req.destinations=req.destinations.slice(0,28);
 req.contents=Object.fromEntries(req.destinations.map(r=>[r.content_key,get("requirements.json").contents[r.content_key]]));
 for(const [to,path] of evidence) {
  const p=F[path].pin;req.destinations.push({path:D+"/"+to,sha256:p.sha256,bytes:p.bytes,content_key:p.sha256});
  req.contents[p.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:p.git_blob,bytes:p.bytes,sha256:p.sha256,origin:"EXACT_CURRENT_REVIEWED_FRESH_SYMBOL_PREFIX_ISOLATION_0001_METADATA",package_path:path};
 }
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((s,r)=>s+r.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((s,r)=>s+r.bytes,0);
 json("requirements.json",req);
 let inv=V(get("compile_source/harness/import_inventory.json"));
 Object.assign(inv,{source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,source_inventory_sha256:F["reference/accepted_source_inventory.json"].pin.sha256});
 json("compile_source/harness/import_inventory.json",inv);
 let exe=V(get("compile_source/harness/execution_inputs.json"));
 Object.assign(exe,{source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,import_inventory_sha256:F["compile_source/harness/import_inventory.json"].pin.sha256,requirements_sha256:F["requirements.json"].pin.sha256,
 protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
 json("compile_source/harness/execution_inputs.json",exe);
 let ep=V(get("compile_source/harness/endpoint_plan.json"));
 Object.assign(ep,{source:cfg.source,endpoint_count:cfg.endpoints.length,endpoints:cfg.endpoints.map(qualified_name=>({name:qualified_name.split(".").pop(),qualified_name,compiled:false,official_audited:false}))});
 json("compile_source/harness/endpoint_plan.json",ep);
 const entries=Object.entries(req.contents).filter(([key,r])=>r.kind==="git_blob").map(([sha256,r])=>({sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 const tree=treeFromRows(entries.map(r=>({path:r.sha256,mode:"100644",git_blob:r.git_blob})),h);
 let index=V(get("checkout_payload_index.json"));Object.assign(index,{git_tree:tree,origin_requirements:desc("requirements.json"),entries,
 entry_count:entries.length,total_payload_bytes:entries.reduce((s,r)=>s+r.bytes,0),maximum_payload_bytes:Math.max(...entries.map(r=>r.bytes)),
 direct_content_rows:entries.length,direct_content_bytes:entries.reduce((s,r)=>s+r.bytes,0),requirements_sha256:F["requirements.json"].pin.sha256});
 json("checkout_payload_index.json",index);
 for(const r of entries)alias("checkout_payloads/"+r.sha256,r,"EXACT_CURRENT_CHECKOUT_PAYLOAD");
 let transport=V(get("checkout_transport_contract.json"));Object.assign(transport,{scope:"FreshSymbolPrefixIsolation0001 first strict compile and same-object kernel/fresh-four-endpoint verification using only the exact accepted Core closure",
 endpoint_count:4,source_bytes:cfg.source.bytes,source_sha256:cfg.source.sha256,original_reviewed_source_commit:cfg.source_commit,
 checkout:{relative_directory:"checkout_payloads",git_tree:tree,unique_payloads:entries.length,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:desc("checkout_payload_index.json")},
 donor:{commit:donor.commit,requirements:dc["requirements.json"].pin,checkout:dc["checkout_payload_index.json"].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2},
 requirements:{path:"requirements.json",...F["requirements.json"].pin}});
 json("checkout_transport_contract.json",transport);
 const peerKeys=["status","reviewed_commit","module","namespace","source","source_bytes","source_sha256","source_git_blob","ordered_endpoints","endpoint_count","accepted_dependencies","target_closure","arbitrary_N_preserved","arbitrary_symbol_Nat","full_word_language_equivalence","original_all_width_Closed_preserved","original_all_width_Safe_preserved","original_seed_preserved","both_composed_prefix_run_classes_singleton","source_unchanged","source_API_reviewed","Lean_status","target_compiled","target_object","full_kernel_acceptance","execution_authorized"];
 const rootKeys=["schema","status","module","source","source_commit","ordered_endpoints","independent_review_commit","independent_review_record","accepted_dependencies","total_closure","arbitrary_symbol_Nat","full_word_language_equivalence","original_all_width_Closed_preserved","original_all_width_Safe_preserved","original_seed_preserved","both_composed_prefix_run_classes_singleton","monitor_existence_claimed","actual_compile","actual_object","full_kernel_acceptance","P196"];
 let contracts=V(get("acceptance_contracts.json"));contracts.source_api={required_status:cfg.required_source_API_status,required_subject_commit:cfg.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:Object.fromEntries(peerKeys.map(key=>{if(!(key in peer.value))throw Error("Missing peer key "+key);return[key,peer.value[key]];}))};
 contracts.source_inventory=desc("reference/accepted_source_inventory.json");
 contracts.Root_source_api={accepted_commit:cfg.Root_API.commit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:Object.fromEntries(rootKeys.map(key=>{if(!(key in root.value))throw Error("Missing Root key "+key);return[key,root.value[key]];}))};
 json("acceptance_contracts.json",contracts);
 let binding=V(get("dependency_binding.json"));
 Object.assign(binding,{source_commit:cfg.source_commit,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,source_api_review:desc("compile_source/independent_source_API_review.json"),
 original_source_inventory_sha256:F["reference/accepted_source_inventory.json"].pin.sha256,runtime_inventory_sha256:F["compile_source/harness/import_inventory.json"].pin.sha256,
 Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:cfg.Root_API.commit});
 json("dependency_binding.json",binding);
 const canon=canonicalRows.map(row=>{const pin=canonicalPins[row.git_blob];if(!pin||pin.bytes!==row.bytes)throw Error("Missing canonical pin "+row.path);return {path:row.path,bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob};});
 json("history/parent_source_inventory.json",{schema:"p196-exact-current-source-preparation-inventory-v1",commit:cfg.source_commit,prefix:cfg.source_prefix,files:canon});
 let shape=V(get("expected_official_protection_shape.json"));shape.original_fixed_files=exe.protected_files;
 json("expected_official_protection_shape.json",shape);
 json("metadata/first_attempt_budget.json",{schema:"p196.fresh_symbol_prefix_isolation_0001.first_attempt_budget.v1",status:"SOURCE_INSPECTION_ONLY_NO_MEASUREMENT",source:cfg.source,source_size_bytes:cfg.source.bytes,
 source_scope:"Four symbolic arbitrary-symbol/full-language API endpoints; target source and existing four axiom-print commands are unchanged.",
 first_compile_timeout_seconds:60,same_object_kernel_timeout_seconds:60,fresh_four_endpoint_audit_timeout_seconds:60,scheduled_proof_stage_budget_seconds:180,
 compile_child_outer_timeout_seconds:120,official_child_outer_timeout_seconds:180,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 rationale:"Each of the three future proof stages has a fixed 60-second bound. The operations do not estimate runtime or establish success. Runtime restoration remains a separate bounded non-proof stage.",
 profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null});
 return {files:F,canonical:canon,checkout_tree:tree,evidence,counts:{requirements:req.required_paths,payloads:req.distinct_payloads,checkout_count:entries.length,checkout_bytes:index.total_payload_bytes,checkout_max:index.maximum_payload_bytes}};
}