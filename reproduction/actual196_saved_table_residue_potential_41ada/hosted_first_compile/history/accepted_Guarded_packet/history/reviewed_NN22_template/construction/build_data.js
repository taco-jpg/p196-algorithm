return function buildNewNegativeData(input,H,T) {
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const c=input.config,old=input.sevenRaw,files={},raw={};
 const pin=H.pinText;
 const set=(path,text)=>{raw[path]=text;files[path]={path,mode:"100644",...pin(text)};return files[path];};
 const descriptor=path=>({path,bytes:files[path].bytes,sha256:files[path].sha256});
 const sevenFiles=input.sevenFiles;
 const addAlias=(path,f)=>{files[path]={path,mode:"100644",bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob};};
 for(const f of sevenFiles)addAlias("history/accepted_SevenCell_packet/"+f.path,f);
 for(const f of input.c21Files)addAlias("history/accepted_Concrete21_packet/"+f.path,f);
 const module=c.target.module,ns=c.target.namespace,short=c.target.short_name,D="/workspace/scratch/41adaf5a294f/"+c.runtime_relative;
 set("compile_source/"+short+".lean.txt",input.source);
 set("compile_source/independent_source_API_review.json",input.peer);
 set("reference/current_Root_source_API_review.json",input.root);
 set("reference/source_API_dependency_inventory.json",input.sourceInventory);
 set("reference/accepted_SevenCell_operations_peer.json",input.sevenPeer);
 set("reference/accepted_SevenCell_decoder_peer.json",input.sevenDecoderPeer);
 set("reference/accepted_Concrete21_operations_peer.json",input.c21Peer);
 set("reference/accepted_Concrete21_decoder_peer.json",input.c21DecoderPeer);
 set("reference/accepted_Concrete21_Root_adoption.json",input.c21Root);
 for(const path of ["accepted_imports.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/current_custody_inventory.json","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"]){
  const f=sevenFiles.find(x=>x.path===path);if(!f)throw new Error("missing alias "+path);addAlias(path,f);if(old[path])raw[path]=old[path];
 }
 const sourceInv=JSON.parse(old["reference/accepted_source_inventory.json"]);
 Object.assign(sourceInv,{schema:"p196-candidate110-new-negative22-import-inventory-v1",module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_review_commit:c.independent_source_API.commit,Root_source_API_commit:c.current_Root_source_API.commit});
 sourceInv.donor_source_inventory={commit:c.donor.commit,...pin(old["reference/accepted_source_inventory.json"])};
 set("reference/accepted_source_inventory.json",J(sourceInv));
 const inv=JSON.parse(old["compile_source/harness/import_inventory.json"]);
 Object.assign(inv,{schema:"p196-candidate110-new-negative22-first-compile-import-inventory-v1",module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_inventory_sha256:files["reference/accepted_source_inventory.json"].sha256,required_dependency_modules:13,pending_full_dependency_modules:0});
 set("compile_source/harness/import_inventory.json",J(inv));
 const endpoint={schema:"p196-candidate110-new-negative22-endpoint-plan-v1",status:"UNCOMPILED_SOURCE_ONLY",module,namespace:ns,endpoint_count:3,endpoints:c.target.endpoints.map(qualified_name=>({name:qualified_name.slice(ns.length+1),qualified_name,compiled:false,official_audited:false})),expected_axioms_policy:["propext","Classical.choice","Quot.sound"],actual_axioms:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null,source:c.target.source,execution_authorized:false};
 set("compile_source/harness/endpoint_plan.json",J(endpoint));
 const oldReq=JSON.parse(old["requirements.json"]),req=clone(oldReq);
 req.schema="p196-candidate110-new-negative22-restoration-requirements-v1";
 req.compile_preparation_commit=c.target.source_commit;
 req.new_runtime_destination="/workspace/scratch/41adaf5a294f/"+c.runtime_relative+"/hosted_runtime";
 req.destinations=clone(oldReq.destinations.slice(0,28));
 req.contents={};
 for(const row of req.destinations)req.contents[row.content_key]=clone(oldReq.contents[row.content_key]);
 const evidence=[
 ["accepted_imports.json","accepted_imports.json"],
 ["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],
 ["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],
 ["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],
 ["source_api_review.json","compile_source/independent_source_API_review.json"],
 ["source_Root_API_review.json","reference/current_Root_source_API_review.json"],
 ["reviewed_input/"+short+".lean.txt","compile_source/"+short+".lean.txt"]
 ];
 for(const[relative,path]of evidence){
  const f=files[path];req.destinations.push({path:D+"/"+relative,sha256:f.sha256,bytes:f.bytes,content_key:f.sha256});
  req.contents[f.sha256]={kind:"git_blob",repository:c.repository,blob:f.git_blob,bytes:f.bytes,sha256:f.sha256,origin:"EXACT_CURRENT_REVIEWED_NEW_NEGATIVE22_METADATA",package_path:path};
 }
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((a,r)=>a+r.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((a,r)=>a+r.bytes,0);
 req.exact_13_accepted_import_pairs=true;req.current_target_source_and_Root_API_protected=true;
 req.old_target_specific_evidence_replaced_by_current_exact_evidence=true;req.replaced_target_specific_evidence_count=7;
 set("requirements.json",J(req));
 const fixture=JSON.parse(old["compile_source/harness/execution_inputs.json"]);
 Object.assign(fixture,{schema:"p196-candidate110-new-negative22-execution-inputs-v1",module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,import_inventory_sha256:files["compile_source/harness/import_inventory.json"].sha256,requirements_sha256:files["requirements.json"].sha256,protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
 set("compile_source/harness/execution_inputs.json",J(fixture));
 const index=JSON.parse(old["checkout_payload_index.json"]);
 index.schema="p196-candidate110-new-negative22-checkout-payload-index-v1";
 index.entries=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 index.entry_count=index.entries.length;index.total_payload_bytes=index.entries.reduce((a,r)=>a+r.bytes,0);index.maximum_payload_bytes=Math.max(...index.entries.map(x=>x.bytes));
 index.git_tree=T(index.entries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree;
 index.requirements_sha256=files["requirements.json"].sha256;
 if(index.origin)index.origin={...index.origin,requirements_sha256:files["requirements.json"].sha256,requirements_bytes:files["requirements.json"].bytes,requirements_git_blob:files["requirements.json"].git_blob};
 set("checkout_payload_index.json",J(index));
 for(const row of index.entries)addAlias("checkout_payloads/"+row.sha256,row);
 const transport=JSON.parse(old["checkout_transport_contract.json"]);
 transport.schema="p196-candidate110-new-negative22-checkout-transport-contract-v1";
 transport.checkout={...transport.checkout,git_tree:index.git_tree,unique_payloads:index.entry_count,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:descriptor("checkout_payload_index.json")};
 transport.requirements={path:"requirements.json",...pin(raw["requirements.json"])};
 set("checkout_transport_contract.json",J(transport));
 const peer=JSON.parse(input.peer),root=JSON.parse(input.root);
 const contracts=JSON.parse(old["acceptance_contracts.json"]);
 contracts.schema="p196-candidate110-new-negative22-acceptance-contracts-v1";
 const peerKeys=["status","reviewed_commit","module","namespace","source","source_bytes","source_sha256","source_git_blob","ordered_audit_endpoints","endpoint_count","accepted_dependencies","complete_target_closure","two_identifier_replacements_exact","forward_inverse_exact","public_statements_unchanged","imports_unchanged","physical_data_and_checks_unchanged","other_proof_bytes_unchanged","no_new_premises_or_axioms","same_M_Closed_and_Safe_preserved","source_status","compiled","actual_object","full_kernel_acceptance","execution_authorized"];
 contracts.source_api={required_status:peer.status,required_subject_commit:c.target.source_commit,actual_review:descriptor("compile_source/independent_source_API_review.json"),required_fields:Object.fromEntries(peerKeys.map(k=>[k,peer[k]]))};
 const rootKeys=["schema","status","module","namespace","source_commit","source_tree","source","endpoints","direct_imports","accepted_dependencies","complete_target_closure","independent","compiled","actual_object","full_kernel_acceptance","physical_evaluations","compiler_calls","P196"];
 contracts.Root_source_api={accepted_commit:c.current_Root_source_API.commit,actual_review:descriptor("reference/current_Root_source_API_review.json"),required_fields:Object.fromEntries(rootKeys.map(k=>[k,root[k]]))};
 contracts.source_inventory=descriptor("reference/accepted_source_inventory.json");
 set("acceptance_contracts.json",J(contracts));
 const binding=JSON.parse(old["dependency_binding.json"]);
 Object.assign(binding,{schema:"p196-candidate110-new-negative22-accepted-import-binding-v1",source_commit:c.target.source_commit,module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_api_review:descriptor("compile_source/independent_source_API_review.json"),protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,original_source_inventory_sha256:files["reference/accepted_source_inventory.json"].sha256,runtime_inventory_sha256:files["compile_source/harness/import_inventory.json"].sha256,Root_source_api_review:descriptor("reference/current_Root_source_API_review.json"),Root_source_API_commit:c.current_Root_source_API.commit});
 set("dependency_binding.json",J(binding));
 const sourceRows=[
 ["Candidate110NewNegativeConstraints.lean",pin(input.source)],
 ["review_request.json",pin(input.request)],
 ["exact_repair.json",pin(input.delta)],
 ["known_compile_risk.json",pin(input.risk)],
 ["reference/source_before.lean",pin(input.sourceBefore)]
 ].map(([path,f])=>({path,...f}));
 const parentInventory={schema:"p196-exact-current-source-preparation-inventory-v1",commit:c.target.source_commit,prefix:c.target.source_prefix,files:sourceRows};
 set("history/parent_source_inventory.json",J(parentInventory));
 const budget={schema:"p196.new_negative22.first_attempt_budget.v1",status:"SOURCE_INSPECTION_ONLY_NO_MEASUREMENT",source:c.target.source,source_size_bytes:124099,retained_workload:{distinct_physical_edges:601,negative_chain_edge_occurrences:146,bounded_prefixes:8,bounded_prefix_step_limit:64,decision_tactic_sites_textually_observed:171},first_compile_timeout_seconds:600,same_object_kernel_timeout_seconds:180,fresh_three_endpoint_audit_timeout_seconds:180,scheduled_proof_stage_budget_seconds:960,compile_child_outer_timeout_seconds:660,official_child_outer_timeout_seconds:420,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,rationale:"The source is materially larger than the small donor, with one shared601-edge kernel decision and eight saved64-step prefixes plus membership projections. No runtime estimate is available. A bounded ten-minute first compile avoids assuming the old60-second allowance is sufficient; each subsequent same-object stage is bounded to three minutes. Scheduled proof budgets remain under20minutes. These bounds are not predictions of success.",profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null};
 set("metadata/first_attempt_budget.json",J(budget));
 set("metadata/current_configuration.json",J(c));
 set("history/input_checkpoint_readback.json",J(input.checkpointReadback));
 set("history/source_inventory_selector_assumption.json",J(input.assumptions));
 const counts={accepted_dependencies:13,target_closure:14,protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,compile_protections:req.required_paths+1,official_protections:req.required_paths+23,checkout_count:index.entry_count,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes,checkout_tree:index.git_tree};
 return {raw,files,counts,requirements:req,fixture,index,transport,source_inventory:sourceInv,inventory:inv,endpoint,contracts,binding,parent_inventory:parentInventory,evidence,budget,program_derivations:[]};
}
