function prepareCurrent398Inputs(donor, donorRows, cfg, sourceInput, rootAPI, fullInputs, parentInventory, H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),J=p=>JSON.parse(donor[p].raw), c=clone(cfg), root="/workspace/scratch/41adaf5a294f", files={},objects={};
 function raw(p,v){files[p]={raw:v,pin:H.pinText(v)};return files[p].pin;}
 function json(p,v){objects[p]=v;return raw(p,JSON.stringify(v,null,2)+"\n");}
 function alias(p,pin,v){files[p]={pin:clone(pin),raw:v??null,existing_blob:true};}
 function rowPin(p){const r=donorRows.find(x=>x.path===p);if(!r)throw Error("Missing donor descriptor "+p);return{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};}
 const desc=p=>({path:p,bytes:files[p].pin.bytes,sha256:files[p].pin.sha256});
 const native=J("reference/accepted_source_inventory.json"), oldReq=J("requirements.json");
 const extraFull=fullInputs.length_five, F=JSON.parse(extraFull.raw), Fpin=H.pinText(extraFull.raw);
 if(JSON.stringify(Fpin)!==JSON.stringify(c.length_five_FULL.record)||F.schema!==c.length_five_FULL.schema||F.full_kernel_acceptance!==true||F.module!==c.direct_import)throw Error("Genuine LengthFive FULL required");
 if(native.modules.length!==14||F.accepted_imports!==14||F.total_closure!==15)throw Error("Additional dependency closure cardinality");
 const extra={module:c.direct_import,direct_p196_imports:clone(c.length_five_FULL.direct_imports),
 source:"anchored_successor_normalization/native/lean/"+c.direct_import.replaceAll(".","/")+".lean",source_bytes:F.source_bytes,source_sha256:F.source_sha256,source_git_blob:F.source_git_blob,
 object:"anchored_successor_normalization/native/lean/"+c.direct_import.replaceAll(".","/")+".olean",object_bytes:F.object_bytes,object_sha256:F.object_sha256,object_git_blob:F.object_git_blob,accepted_FULL_commit:c.length_five_FULL.commit};
 const modules=[...clone(native.modules),extra];
 if(new Set(modules.map(x=>x.module)).size!==15)throw Error("Duplicate import");
 for(const row of modules){const expected=F.complete_closure[row.module];if(!expected||expected.source!==row.source_sha256||expected.object!==row.object_sha256)throw Error("Current FULL closure binding "+row.module);}
 if(Object.keys(F.complete_closure).length!==15)throw Error("Complete current FULL closure");
 alias("compile_source/"+c.name+".lean.txt",c.source,sourceInput.raw);
 alias("compile_source/independent_source_API_review.json",rootAPI.pin,rootAPI.raw);
 alias("reference/current_Root_source_API_review.json",rootAPI.pin,rootAPI.raw);
 for(const dep of[c.generic_length_FULL,c.length_five_FULL]){
  const rec=fullInputs[dep.alias],d=JSON.parse(rec.raw);
  if(!["bytes","sha256","git_blob"].every(k=>H.pinText(rec.raw)[k]===dep.record[k]))throw Error("Exact FULL body "+dep.alias);
  if(d.schema!==dep.schema||d.status!==dep.status||d.full_kernel_acceptance!==true||d.module!==dep.module)throw Error("Genuine FULL "+dep.alias);
  alias("reference/"+dep.alias+"_Root_FULL.json",dep.record,rec.raw);
  alias("reference/"+dep.alias+"_source.lean",dep.source,rec.source_raw);
  alias("reference/"+dep.alias+"_object.olean",dep.object,null);
 }
 for(const p of["reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/current_custody_inventory.json","download_bootstrap_artifacts.py","restore_runtime_portable.py","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"]){
  const rawPath=p.startsWith("helpers/")?p.slice(8):p;alias(p,rowPin(p),donor[p]?.raw??donor[rawPath]?.raw);
 }
 const sourceInventory={schema:c.base_schema+"-import-inventory-v1",status:"ACCEPTED_DEPENDENCIES_SOURCE_ONLY_TARGET",module:c.module,source_sha256:c.source.sha256,source_bytes:c.source.bytes,direct_p196_imports:[c.direct_import],accepted_import_module_count:15,pending_import_module_count:0,target_closure_module_count:16,modules,
 origin:{inherited_fourteen_inventory:{commit:c.donor.commit,...rowPin("reference/accepted_source_inventory.json")},generic_length_FULL:{commit:c.generic_length_FULL.commit,...c.generic_length_FULL.record},length_five_FULL:{commit:c.length_five_FULL.commit,...c.length_five_FULL.record},selection:"Fourteen exact accepted donor import pairs plus the genuine accepted LengthFive source/object pair."},
 source_recompiles:0,old_import_replays:0,source_review_commit:c.source_API_commit,Root_source_API_commit:c.Root_source_API_commit,historical_source_API_pending_import_count:2,current_operations_pending_FULL_imports:0};
 json("reference/accepted_source_inventory.json",sourceInventory);
 const pairFiles=modules.flatMap(row=>["source","object"].map(role=>({path:root+"/"+row[role],sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]})));
 const accepted=clone(J("accepted_imports.json"));Object.assign(accepted,{accepted_dependency_modules:15,target_closure_modules:16,source_inventory_sha256:files["reference/accepted_source_inventory.json"].pin.sha256,protected_files:pairFiles});json("accepted_imports.json",accepted);
 const inventory=clone(J("compile_source/harness/import_inventory.json"));Object.assign(inventory,{schema:c.base_schema+"-import-inventory-v1",module:c.module,source_sha256:c.source.sha256,source_bytes:c.source.bytes,accepted_dependency_modules:15,required_dependency_modules:15,pending_full_dependency_modules:0,prospective_total_module_closure:16,direct_p196_imports:[c.direct_import],source_inventory_sha256:files["reference/accepted_source_inventory.json"].pin.sha256,modules,source_path_aliases:[]});json("compile_source/harness/import_inventory.json",inventory);
 const ep={schema:c.base_schema+"-endpoint-plan-v1",status:"UNCOMPILED_SOURCE_ONLY",module:c.module,namespace:c.namespace,endpoint_count:3,endpoints:c.short_endpoints.map((name,i)=>({name,qualified_name:c.endpoints[i],compiled:false,official_audited:false})),expected_axioms_policy:["propext","Classical.choice","Quot.sound"],actual_axioms:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null,source:c.source,execution_authorized:false};
 json("compile_source/harness/endpoint_plan.json",ep);
 json("history/parent_source_inventory.json",parentInventory);
 const req=clone(oldReq),destinations=clone(oldReq.destinations.filter(row=>!row.path.startsWith(root+"/"+c.donor.runtime+"/"))),contents={};
 for(const row of destinations)contents[row.content_key]=clone(oldReq.contents[row.content_key]);
 function addDestination(path,packagePath){const v=files[packagePath].pin;destinations.push({path,sha256:v.sha256,bytes:v.bytes,content_key:v.sha256});const entry={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:v.git_blob,bytes:v.bytes,sha256:v.sha256,origin:"EXACT_CURRENT_SOURCE_OBJECT_OR_ACCEPTANCE_EVIDENCE",package_path:packagePath};if(contents[v.sha256]&&(contents[v.sha256].blob!==entry.blob||contents[v.sha256].bytes!==entry.bytes))throw Error("Inconsistent content");contents[v.sha256]=entry;}
 addDestination(root+"/"+extra.source,"reference/length_five_source.lean");addDestination(root+"/"+extra.object,"reference/length_five_object.olean");
 const evidence=[["accepted_imports.json","accepted_imports.json"],["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],["source_api_review.json","compile_source/independent_source_API_review.json"],["source_Root_API_review.json","reference/current_Root_source_API_review.json"],["accepted_dependencies/generic_length_Root_FULL.json","reference/generic_length_Root_FULL.json"],["accepted_dependencies/length_five_Root_FULL.json","reference/length_five_Root_FULL.json"],["reviewed_input/"+c.name+".lean.txt","compile_source/"+c.name+".lean.txt"]];
 for(const[dst,src]of evidence)addDestination(root+"/"+c.runtime+"/"+dst,src);
 if(new Set(destinations.map(x=>x.path)).size!==destinations.length)throw Error("Destination collision");
 Object.assign(req,{schema:c.base_schema+"-restoration-requirements-v1",status:c.requirements_status,source_api_review_pending:false,direct_full_acceptance_pending:false,compile_preparation_commit:c.source_commit,accepted_dependencies:15,target_closure:16,
 required_paths:destinations.length,distinct_payloads:Object.keys(contents).length,required_bytes:destinations.reduce((n,x)=>n+x.bytes,0),unique_bytes:Object.values(contents).reduce((n,x)=>n+x.bytes,0),destinations,contents,new_runtime_destination:root+"/"+c.runtime+"/hosted_runtime",
 exact_15_accepted_import_pairs:true,current_generic_length_FULL_protected:true,current_length_five_FULL_protected:true,generic_length_Root_FULL_sha256:c.generic_length_FULL.record.sha256,length_five_Root_FULL_sha256:c.length_five_FULL.record.sha256,old_target_specific_evidence_replaced_by_current_exact_evidence:true,replaced_target_specific_evidence_count:8,added_FULL_evidence_files:2,source_API_roles_alias_one_exact_Root_record:true});
 delete req.exact_14_accepted_import_pairs;delete req.exact_13_accepted_import_pairs;json("requirements.json",req);
 const inputs=clone(J("compile_source/harness/execution_inputs.json"));Object.assign(inputs,{schema:c.base_schema+"-execution-inputs-v1",module:c.module,source_sha256:c.source.sha256,source_bytes:c.source.bytes,dependency_count:15,complete_closure_count:16,import_inventory_sha256:files["compile_source/harness/import_inventory.json"].pin.sha256,requirements_sha256:files["requirements.json"].pin.sha256,protected_files:destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});json("compile_source/harness/execution_inputs.json",inputs);
 const contracts=clone(J("acceptance_contracts.json"));contracts.schema=c.base_schema+"-acceptance-contracts-v1";
 contracts.source_api={required_status:c.source_API_status,required_subject_commit:c.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:clone(c.source_API_required_fields)};
 contracts.Root_source_api={accepted_commit:c.Root_source_API_commit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:clone(c.source_API_required_fields)};
 contracts.source_inventory=desc("reference/accepted_source_inventory.json");contracts.source_API_roles_alias_one_exact_Root_record=true;contracts.source_API_alias_interpretation="Two consumed roles alias one genuine Root independent source/API record; no second reviewer is invented.";
 contracts.additional_FULL_dependencies=[c.generic_length_FULL,c.length_five_FULL].map(dep=>{const raw=JSON.parse(fullInputs[dep.alias].raw),row=modules.find(x=>x.module===dep.module);return{module:dep.module,accepted_commit:dep.commit,actual_review:desc("reference/"+dep.alias+"_Root_FULL.json"),required_fields:raw,source:dep.source,object:dep.object,actual_tuple:dep.actual,endpoints:raw.endpoints,ordered_axioms:raw.ordered_axioms,accepted_module_row:row};});json("acceptance_contracts.json",contracts);
 const binding=clone(J("dependency_binding.json"));Object.assign(binding,{schema:c.base_schema+"-accepted-import-binding-v1",status:c.dependency_binding_status,source_commit:c.source_commit,module:c.module,source_sha256:c.source.sha256,source_bytes:c.source.bytes,source_api_review:desc("compile_source/independent_source_API_review.json"),Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:c.Root_source_API_commit,accepted_dependencies:15,target_closure:16,protected_paths:destinations.length,distinct_payloads:Object.keys(contents).length,
 original_source_inventory_sha256:files["reference/accepted_source_inventory.json"].pin.sha256,runtime_inventory_sha256:files["compile_source/harness/import_inventory.json"].pin.sha256,accepted_import_receipt_sha256:files["accepted_imports.json"].pin.sha256,
 accepted_module_pins:Object.fromEntries(modules.map(row=>[row.module,{source:row.source_sha256,object:row.object_sha256}])),
 additional_FULL_dependencies:[c.generic_length_FULL,c.length_five_FULL].map(dep=>({module:dep.module,commit:dep.commit,record:dep.record,source:dep.source,object:dep.object,actual:dep.actual})),
 historical_source_API_pending_import_count:2,current_operations_pending_FULL_imports:0,source_API_roles_alias_one_exact_Root_record:true});json("dependency_binding.json",binding);
 const checkout=Object.values(contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256)),treeBytes=[];
 for(const row of checkout){treeBytes.push(...H.utf8Bytes("100644 "+row.sha256+"\0"));for(let i=0;i<40;i+=2)treeBytes.push(parseInt(row.git_blob.slice(i,i+2),16));const entry=files[contents[row.sha256].package_path];alias("checkout_payloads/"+row.sha256,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},entry?.raw);}
 const tree=H.sha1Bytes([...H.utf8Bytes("tree "+treeBytes.length+"\0"),...treeBytes]),stats={count:checkout.length,bytes:checkout.reduce((n,x)=>n+x.bytes,0),maximum:Math.max(...checkout.map(x=>x.bytes)),tree};
 const index=clone(J("checkout_payload_index.json"));Object.assign(index,{schema:c.base_schema+"-checkout-payload-index-v1",git_tree:tree,origin_requirements:desc("requirements.json"),entries:checkout,entry_count:stats.count,total_payload_bytes:stats.bytes,maximum_payload_bytes:stats.maximum,direct_content_rows:stats.count,direct_content_bytes:stats.bytes,requirements_sha256:files["requirements.json"].pin.sha256});json("checkout_payload_index.json",index);
 const transport=clone(J("checkout_transport_contract.json"));Object.assign(transport,{schema:c.base_schema+"-checkout-transport-contract-v1",scope:c.name+" first strict compile, same-object kernel and fresh three-endpoint audit",accepted_dependency_modules:15,complete_target_closure:16,endpoint_count:3,source_bytes:c.source.bytes,source_sha256:c.source.sha256,original_reviewed_source_commit:c.source_commit,
 checkout:{relative_directory:"checkout_payloads",git_tree:tree,unique_payloads:stats.count,total_payload_bytes:stats.bytes,maximum_payload_bytes:stats.maximum,index:desc("checkout_payload_index.json")},
 donor:{commit:c.donor.commit,requirements:rowPin("requirements.json"),accepted_pair_paths_unchanged:28,tool_paths_unchanged:2},
 current_records:{paths:destinations.length,payloads:Object.keys(contents).length,payloads_definition:"Distinct content bodies keyed by SHA256; two source/API destination paths alias one exact Root record.",prospective_compile_protection_entries:destinations.length+1,prospective_official_protection_entries:destinations.length+23},
 requirements:{path:"requirements.json",...files["requirements.json"].pin}});json("checkout_transport_contract.json",transport);
 const shape=clone(J("expected_official_protection_shape.json"));
 const replace=s=>s.replaceAll(c.donor.runtime,c.runtime).replaceAll(c.donor.prefix,c.package).replaceAll(c.donor.staging,c.staging).replaceAll(c.donor.name,c.name);
 Object.assign(shape,{schema:c.base_schema+"-expected-official-protection-shape-v1",module:c.module,original_fixed_files:inputs.protected_files,original_fixed_paths:inputs.protected_files.map(x=>x.path),original_fixed_count:destinations.length,newly_bound_paths:shape.newly_bound_paths.map(x=>({...x,path:replace(x.path)})),newly_bound_count:23,expected_complete_count:destinations.length+23});json("expected_official_protection_shape.json",shape);
 return{files,objects,config:{...c,restoration_paths:destinations.length,distinct_payloads:Object.keys(contents).length,compile_protections:destinations.length+1,official_protections:destinations.length+23,checkout:stats},extra,checkout,evidence,source_program_evaluations:0};
}
return prepareCurrent398Inputs;
