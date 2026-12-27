function constructSevenCellRepair1Data(input,H,T){
 const cfg=input.config,parent=input.parent,clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";
 const out={},pins={},checks=[];
 const put=(path,value)=>{const raw=typeof value==="string"?value:j(value);out[path]=raw;pins[path]=H.pinText(raw);return pins[path];};
 const eq=(name,actual,expected)=>checks.push({name,passed:JSON.stringify(actual)===JSON.stringify(expected),actual,expected});
 const desc=path=>({path,bytes:pins[path].bytes,sha256:pins[path].sha256});
 const source=H.pinText(input.source),peer=JSON.parse(input.peer),root=JSON.parse(input.root),failure=JSON.parse(input.failure);
 if(!cfg.Root_API_commit||root.status!=="ACCEPTED_SOURCE_API_UNCOMPILED")throw Error("Actual Root source/API adoption required");
 eq("current_source_exact",source,{bytes:4184,sha256:"db462d5fa87aa9e46b2c65247596379ba3432a0a0abef95ceb1841708639b455",git_blob:"c77c0fef23358f6de2da52652c42a6b2d054756b"});
 eq("genuine_root_subject",root.source_commit,cfg.source_commit);
 eq("genuine_peer_subject",peer.reviewed_commit,cfg.source_commit);
 eq("Root_source_pin",[root.source.bytes,root.source.sha256,root.source.git_blob],[source.bytes,source.sha256,source.git_blob]);
 eq("Root_peer_binding",[root.independent_review.commit,root.independent_review.record.sha256],[cfg.peer_API_commit,H.pinText(input.peer).sha256]);
 eq("failure_is_compiler_error",failure.status,"VERIFIED_COMPILER_ERROR_UNAVAILABLE_BY_CONTRA_TACTIC");
 eq("failure_closed",failure.original_and_decoder_scopes_permanently_closed,true);
 eq("failure_counters",[failure.original_requests,failure.decoder_invocations,failure.archive_requests],[1,1,0]);
 put("compile_source/Candidate110SevenCellObstruction.lean.txt",input.source);
 put("compile_source/independent_source_API_review.json",input.peer);
 put("reference/current_Root_source_API_review.json",input.root);
 put("reference/current_source_API_request.json",input.request);
 put("reference/current_material_derivation.json",input.material_derivation);
 put("reference/prior_failure_verification.json",input.failure);
 put("reference/prior_failed_compiler_receipt.json",input.failed_receipt);
 put("reference/prior_failed_compiler.log",input.failed_log);
 put("reference/accepted_donor_operations_review.json",input.parent_operations_review);
 put("reference/accepted_donor_decoder_review.json",input.parent_decoder_review);
 put("history/prior_requirements.json",parent["requirements.json"]);
 const originalInventory=JSON.parse(parent["reference/accepted_source_inventory.json"]);
 const inventory=clone(originalInventory);
 inventory.source_sha256=source.sha256;inventory.source_bytes=source.bytes;
 inventory.source_review_commit=cfg.peer_API_commit;inventory.Root_source_API_commit=cfg.Root_API_commit;
 inventory.source_only_repair={source_commit:cfg.source_commit,prior_source_inventory:H.pinText(parent["reference/accepted_source_inventory.json"]),accepted_modules_unchanged:true,actual_object:null};
 put("reference/accepted_source_inventory.json",inventory);
 const runtimeInventory=JSON.parse(parent["compile_source/harness/import_inventory.json"]);
 runtimeInventory.source_sha256=source.sha256;runtimeInventory.source_bytes=source.bytes;
 runtimeInventory.source_inventory_sha256=pins["reference/accepted_source_inventory.json"].sha256;
 put("compile_source/harness/import_inventory.json",runtimeInventory);
 put("accepted_imports.json",parent["accepted_imports.json"]);
 const endpoint=JSON.parse(parent["compile_source/harness/endpoint_plan.json"]);
 endpoint.source_sha256=source.sha256;endpoint.source_bytes=source.bytes;endpoint.source_api_review_sha256=pins["compile_source/independent_source_API_review.json"].sha256;
 put("compile_source/harness/endpoint_plan.json",endpoint);
 const parentInventory={schema:"p196-candidate110-seven-cell-source-parent-inventory-v1",commit:cfg.source_commit,prefix:cfg.source_prefix,files:input.source_preparation_files,source_only:true};
 put("history/parent_source_inventory.json",parentInventory);
 const evidence=[
 ["accepted_imports.json","accepted_imports.json"],
 ["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],
 ["source_api_review.json","compile_source/independent_source_API_review.json"],
 ["source_Root_API_review.json","reference/current_Root_source_API_review.json"],
 ["reviewed_input/Candidate110SevenCellObstruction.lean.txt","compile_source/Candidate110SevenCellObstruction.lean.txt"],
 ["prior_failed_compile/verification.json","reference/prior_failure_verification.json"],
 ["prior_failed_compile/receipt.json","reference/prior_failed_compiler_receipt.json"],
 ["prior_failed_compile/compiler.log","reference/prior_failed_compiler.log"],
 ["reviewed_input/material_derivation.json","reference/current_material_derivation.json"]
 ];
 const priorRequirements=JSON.parse(parent["requirements.json"]),requirements=clone(priorRequirements);
 requirements.schema="p196-candidate110-seven-cell-term-split-repair1-requirements-v1";
 requirements.compile_preparation_commit=cfg.source_commit;
 requirements.new_runtime_destination=cfg.runtime+"/hosted_runtime";
 requirements.prior_requirements={commit:cfg.donor_commit,...H.pinText(parent["requirements.json"])};
 requirements.prior_required_paths=priorRequirements.required_paths;
 requirements.prior_distinct_payloads=priorRequirements.distinct_payloads;
 requirements.added_current_evidence_paths=evidence.length;
 requirements.current_target_source_and_Root_API_protected=true;
 requirements.old_target_specific_evidence_replaced_by_current_exact_evidence=false;
 requirements.old_target_specific_evidence_preserved_additively=true;
 for(const [destination,path] of evidence){
  const p=pins[path],absolute="/workspace/scratch/41adaf5a294f/"+cfg.runtime+"/"+destination;
  if(requirements.destinations.some(x=>x.path===absolute))throw Error("new current destination must be fresh");
  requirements.destinations.push({path:absolute,sha256:p.sha256,bytes:p.bytes,content_key:p.sha256});
  if(!requirements.contents[p.sha256])requirements.contents[p.sha256]={kind:"git_blob",repository:cfg.repository,blob:p.git_blob,bytes:p.bytes,sha256:p.sha256,origin:"EXACT_CURRENT_TERM_SPLIT_REPAIR1_METADATA",package_path:path};
  else eq("existing_payload_reused:"+path,[requirements.contents[p.sha256].bytes,requirements.contents[p.sha256].blob],[p.bytes,p.git_blob]);
 }
 requirements.required_paths=requirements.destinations.length;requirements.distinct_payloads=Object.keys(requirements.contents).length;
 requirements.required_bytes=requirements.destinations.reduce((sum,x)=>sum+x.bytes,0);
 requirements.unique_bytes=Object.values(requirements.contents).reduce((sum,x)=>sum+x.bytes,0);
 put("requirements.json",requirements);
 const inputs=JSON.parse(parent["compile_source/harness/execution_inputs.json"]);
 inputs.source_sha256=source.sha256;inputs.import_inventory_sha256=pins["compile_source/harness/import_inventory.json"].sha256;
 inputs.requirements_sha256=pins["requirements.json"].sha256;
 inputs.protected_files=requirements.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 inputs.prior_protected_paths_preserved=priorRequirements.required_paths;
 inputs.added_current_evidence_paths=evidence.length;
 put("compile_source/harness/execution_inputs.json",inputs);
 const index=JSON.parse(parent["checkout_payload_index.json"]);
 index.entries=Object.values(requirements.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 index.git_tree=T(index.entries.map(x=>({path:x.sha256,git_blob:x.git_blob})),H).tree;
 index.origin_requirements=desc("requirements.json");
 index.entry_count=index.entries.length;index.direct_content_rows=index.entries.length;
 index.total_payload_bytes=index.entries.reduce((sum,x)=>sum+x.bytes,0);
 index.direct_content_bytes=index.total_payload_bytes;
 index.maximum_payload_bytes=Math.max(...index.entries.map(x=>x.bytes));
 put("checkout_payload_index.json",index);
 const transport=JSON.parse(parent["checkout_transport_contract.json"]);
 Object.assign(transport,{scope:"Material term-split repair1 first strict compile; all prior inputs and failed source preserved",source_bytes:source.bytes,source_sha256:source.sha256,original_reviewed_source_commit:cfg.source_commit});
 transport.checkout={relative_directory:"checkout_payloads",git_tree:index.git_tree,unique_payloads:index.entry_count,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:desc("checkout_payload_index.json")};
 transport.donor={commit:cfg.donor_commit,requirements:H.pinText(parent["requirements.json"]),checkout:H.pinText(parent["checkout_payload_index.json"]),accepted_pair_paths_unchanged:26,tool_paths_unchanged:2,all_prior_paths_unchanged:35,all_prior_locators_unchanged:35};
 transport.current_records={paths:requirements.required_paths,payloads:requirements.distinct_payloads,prospective_compile_protection_entries:requirements.required_paths+1};
 put("checkout_transport_contract.json",transport);
 const binding=JSON.parse(parent["dependency_binding.json"]);
 Object.assign(binding,{source_commit:cfg.source_commit,source_sha256:source.sha256,source_bytes:source.bytes,source_api_review:desc("compile_source/independent_source_API_review.json"),protected_paths:requirements.required_paths,distinct_payloads:requirements.distinct_payloads,original_source_inventory_sha256:pins["reference/accepted_source_inventory.json"].sha256,runtime_inventory_sha256:pins["compile_source/harness/import_inventory.json"].sha256,Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:cfg.Root_API_commit,prior_failed_verification:desc("reference/prior_failure_verification.json"),prior_requirements:desc("history/prior_requirements.json"),new_current_evidence_paths:evidence.length,prior_protected_paths_unchanged:35,prior_intake_permanently_closed:true});
 put("dependency_binding.json",binding);
 const contracts=JSON.parse(parent["acceptance_contracts.json"]);
 contracts.source_api={required_status:cfg.current_source_API_status,required_subject_commit:cfg.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:{}};
 const peerKeys=["status","reviewed_commit","reviewed_tree","source","prior_failed_source","module","namespace","ordered_endpoints","endpoint_count","accepted_dependencies","target_closure","source_status","actual_object","actual_compile_result","full_kernel_acceptance","failure_verification_commit",...Object.keys(JSON.parse(input.request).required_fields)];
 for(const key of peerKeys){if(!(key in peer))throw Error("Missing exact current peer field "+key);contracts.source_api.required_fields[key]=peer[key];}
 contracts.source_inventory=desc("reference/accepted_source_inventory.json");
 const rootKeys=["schema","status","source_commit","source_tree","source","module","endpoints","independent_review","canonical_imports","target_closure","failure_verification","material_derivation_commit","exactly_one_final_proof_body_replacement","public_statements_unchanged","other_proof_bodies_unchanged","imports_unchanged","new_axioms","source_compiler_calls","prior_failed_source_compiles","old_original_and_decoder_closed","actual_object","full_kernel_acceptance","execution_authorized_to_agents","activation_owner","P196"];
 contracts.Root_source_api={actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:{},accepted_commit:cfg.Root_API_commit};
 for(const key of rootKeys){if(!(key in root))throw Error("Missing actual Root API selector "+key);contracts.Root_source_api.required_fields[key]=root[key];}
 contracts.prior_failed_compile={verification_commit:cfg.failure_verification_commit,verification:desc("reference/prior_failure_verification.json"),receipt:desc("reference/prior_failed_compiler_receipt.json"),log:desc("reference/prior_failed_compiler.log"),prior_requirements:desc("history/prior_requirements.json"),failed_source:peer.prior_failed_source,failed_actual_source_commit:cfg.prior_actual_source,run_id:cfg.prior_run_id,job_id:cfg.prior_job_id,original_requests:1,decoder_invocations:1,archive_requests:0,scopes_permanently_closed:true,material_derivation:desc("reference/current_material_derivation.json")};
 put("acceptance_contracts.json",contracts);
 const counts={prior_paths:35,prior_locators:35,new_evidence_paths:evidence.length,protected_paths:requirements.required_paths,locators:requirements.distinct_payloads,compile_protections:requirements.required_paths+1,checkout_payloads:index.entry_count,checkout_total_bytes:index.total_payload_bytes,checkout_maximum_bytes:index.maximum_payload_bytes,checkout_tree:index.git_tree,source_files:input.source_preparation_files.length};
 eq("current_exact_counts",[counts.protected_paths,counts.locators,counts.compile_protections,counts.checkout_payloads],[44,43,45,28]);
 eq("current_source_preparation_count",counts.source_files,5);
 for(let i=0;i<priorRequirements.destinations.length;i++)eq("prior_path_preserved:"+i,requirements.destinations[i],priorRequirements.destinations[i]);
 for(const [key,value] of Object.entries(priorRequirements.contents))eq("prior_locator_preserved:"+key,requirements.contents[key],value);
 eq("source_import_rows_preserved",inventory.modules,originalInventory.modules);
 eq("runtime_import_rows_preserved",runtimeInventory.modules,JSON.parse(parent["compile_source/harness/import_inventory.json"]).modules);
 eq("accepted_pair_receipt_unchanged",out["accepted_imports.json"],parent["accepted_imports.json"]);
 eq("unique_destination_count",new Set(requirements.destinations.map(x=>x.path)).size,requirements.required_paths);
 for(const row of requirements.destinations)eq("destination_content:"+row.path,[requirements.contents[row.content_key].bytes,requirements.contents[row.content_key].sha256],[row.bytes,row.sha256]);
 eq("no_target_object_input",requirements.destinations.some(x=>x.path.endsWith("/Candidate110SevenCellObstruction.olean")),false);
 for(const row of index.entries)eq("checkout_content:"+row.sha256,[requirements.contents[row.sha256].blob,requirements.contents[row.sha256].bytes],[row.git_blob,row.bytes]);
 return {out,pins,checks,counts,evidence,requirements,inputs,index,transport,binding,contracts,inventory:runtimeInventory,source_inventory:inventory,parent_inventory:parentInventory,endpoint_plan:endpoint,source_pin:source};
}
return constructSevenCellRepair1Data;