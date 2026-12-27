function(S,F,H,make,I) {
 const {clone,need,check,json,alias,treePin}=make(S,F,H),C=S.constants,clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]);
 need(S.completed_stages.at(-1)==="A1_COUNT_INDEPENDENT_SOURCE_DERIVATIVES_PENDING_DIRECT_FULL","Pending source layout must be retained");
 need(I.SampleUnit_FULL&&typeof I.SampleUnit_FULL.raw==="string"&&I.SampleUnit_FULL.commit&&I.SampleUnit_observed_object,"A real immutable Root FULL and observed object are required");
 S.constructor_data_invocations++;
 const fullInput=I.SampleUnit_FULL,full=JSON.parse(fullInput.raw),fullPin=H.pin(fullInput.raw),pending=S.pending_module,observed=I.SampleUnit_observed_object;
 need(fullPin.git_blob===fullInput.pin.git_blob&&fullPin.sha256===fullInput.pin.sha256&&fullPin.bytes===fullInput.pin.bytes,"Exact Root FULL raw identity");
 check("new_genuine_SampleUnit_FULL_source_object_and_closure_bound",
  full.full_kernel_acceptance===true&&full.root_full_acceptance===true&&full.module===pending.module&&full.status==="FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_THREE_ENDPOINT_AXIOMS"&&
  full.source_sha256===pending.source.sha256&&full.source.git_blob===pending.source.git_blob&&full.source_bytes===pending.source.bytes&&
  full.object_sha256===observed.sha256&&full.object.git_blob===observed.git_blob&&full.object_bytes===observed.bytes&&
  full.accepted_dependencies===38&&full.required_dependencies===38&&full.complete_target_closure===39&&full.endpoint_count===3,
  {Root_FULL_commit:fullInput.commit,Root_FULL:fullPin,observed_object:clean(observed),old_actual_acceptance_checks_replayed:0});
 S.bodies[fullPin.git_blob]=fullInput.raw;S.known_git_blobs.push(fullPin.git_blob,observed.git_blob);
 const fullAlias=alias("reference/native_sample_unit_full_acceptance.json",fullPin);
 const sourceAlias=alias("reference/imports/NativeSampleUnitContinuation.lean",pending.source);
 const objectAlias=alias("reference/imports/NativeSampleUnitContinuation.olean",observed);
 const module={module:pending.module,direct_p196_imports:clone(pending.direct_p196_imports),
  source:"anchored_successor_normalization/native/lean/"+pending.module.replaceAll(".","/")+".lean",
  object:"anchored_successor_normalization/native/lean/"+pending.module.replaceAll(".","/")+".olean",
  source_bytes:pending.source.bytes,source_sha256:pending.source.sha256,source_git_blob:pending.source.git_blob,
  object_bytes:observed.bytes,object_sha256:observed.sha256,object_git_blob:observed.git_blob,
  full_acceptance_commit:fullInput.commit,full_kernel_acceptance:true};
 S.modules=clone(S.inherited_modules).concat([module]).sort((a,b)=>a.module<b.module?-1:a.module>b.module?1:0);
 const inventory=old("compile_source/harness/import_inventory.json");
 Object.assign(inventory,{schema:"p196-native-sample-facts-certificate-import-inventory-v1",status:"ALL_39_IMPORTED_SOURCE_OBJECT_PAIRS_ACTUALLY_FULL_ACCEPTED",
  module:C.module,direct_p196_imports:clone(S.direct),direct_standard_imports:[],accepted_dependency_modules:39,required_dependency_modules:39,
  pending_full_dependency_modules:0,prospective_total_module_closure:40,modules:clone(S.modules),
  historical_donor_inheritance:clone(inventory.inheritance),
  inheritance:{donor_commit:F.commit,inventory:clean(F.mapping["compile_source/harness/import_inventory.json"]),
   all_38_inherited_rows_unchanged:true,added_actual_FULL:fullInput.commit,added_module:module.module},
  source_only:true,target_compiled:false,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_imported_axiom_receipt:null,execution_authorized:false,full_kernel_acceptance:false});
 S.inventory_pin=json("compile_source/harness/import_inventory.json",inventory);
 const descriptor={path:fullAlias.path,module:module.module,commit:fullInput.commit,...fullPin,genuine_full:true,plan_sha_field:"native_sample_unit_full_acceptance_sha256",
  module_identity:{source_sha256:module.source_sha256,source_bytes:module.source_bytes,source_git_blob:module.source_git_blob,
   object_sha256:module.object_sha256,object_bytes:module.object_bytes,object_git_blob:module.object_git_blob},
  direct_p196_imports:clone(module.direct_p196_imports),required_fields:Object.entries(full).map(([key,value])=>({field:[key],value:clone(value)})),
  actual_full_receipt_preserved_exactly:true,current_new_target_limits_remain:{timeout_per_stage:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true}};
 S.fulls=[descriptor];S.full_descriptor_pin=json("metadata/sample_facts_constructor/SampleUnit_FULL_descriptor.json",descriptor);
 const accepted=old("accepted_imports.json");
 Object.assign(accepted,{schema:"p196-native-sample-facts-certificate-accepted-imports-v1",status:"FROZEN_39_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",
  accepted_dependency_modules:39,required_dependency_modules:39,pending_full_dependency_modules:0,target_closure_modules:40,
  protected_files:S.modules.flatMap(row=>["source","object"].map(kind=>({path:C.root+"/"+row[kind],sha256:row[kind+"_sha256"],bytes:row[kind+"_bytes"]}))).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),
  direct_full_acceptances:[{module:descriptor.module,commit:descriptor.commit,path:descriptor.path,...fullPin}]});
 S.accepted=accepted;S.accepted_pin=json("accepted_imports.json",accepted);
 const req=old("requirements.json"),oldReq=clone(req),D=C.root+"/"+C.runtime;
 const specs=[
  [C.root+"/"+module.source,sourceAlias,pending.source_commit,"exact newly accepted SampleUnit source at its canonical import path"],
  [C.root+"/"+module.object,objectAlias,fullInput.commit,"exact original SampleUnit object at its canonical import path"],
  [D+"/accepted_dependencies/NativeSampleUnit_FULL.json",fullAlias,fullInput.commit,"genuine independent-and-Root FULL acceptance record"],
  [S.snapshot_destination,S.source_pin,C.source_commit,"reviewed immutable current source snapshot"],
  [D+"/source_api_review.json",S.api_pin,C.source_API_commit,"single independent Root source/API review"],
  [D+"/accepted_dependencies/Root_source_API_review.json",S.Root_API_pin,C.Root_API_commit,"second custody alias of the same single Root review"],
  [D+"/accepted_dependencies/import_inventory.json",S.inventory_pin,null,"current 39 accepted import pairs"],
  [D+"/accepted_dependencies/endpoint_plan.json",S.endpoint_pin,null,"frozen exact two-endpoint plan"],
  [D+"/accepted_imports.json",S.accepted_pin,null,"current accepted import protection receipt"]
 ];
 const additions=[];
 for(const[destination,pin,commit,purpose]of specs){
  need(!req.destinations.some(x=>x.path===destination),"New physical destination only");
  let content=req.contents[pin.sha256];
  if(content){
   need(content.kind==="git_blob"&&content.repository===C.repository&&content.blob===pin.git_blob&&content.bytes===pin.bytes&&content.sha256===pin.sha256,"Exact immutable payload reuse");
  }else{
   content={kind:"git_blob",repository:C.repository,blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,current_packet_path:pin.path};
   if(commit!==null)content.upstream_evidence_commit=commit;
   else content.publication_identity_kind=S.known_git_blobs.includes(pin.git_blob)?"EXISTING_IMMUTABLE_GIT_BLOB":"COMPUTED_GIT_BLOB_REQUIRES_EXACT_PUBLICATION_BEFORE_ACTIVATION";
   req.contents[pin.sha256]=content;
  }
  const row={path:destination,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256};
  req.destinations.push(row);additions.push({destination,purpose,row:clone(row),content:clone(content),identity:clean(pin),existing_payload_reused:Object.hasOwn(oldReq.contents,pin.sha256)});
 }
 req.destinations.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 req.contents=Object.fromEntries(Object.entries(req.contents).sort(([a],[b])=>a<b?-1:a>b?1:0));
 Object.assign(req,{schema:"p196-native-sample-facts-certificate-restoration-requirements-v1",compile_preparation_commit:C.source_commit,
  new_runtime_destination:D+"/hosted_runtime",accepted_dependencies:39,required_dependencies:39,pending_full_dependencies:0,target_closure:40,
  source_api_review_pending:false,direct_full_acceptance_pending:false,required_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,
  required_bytes:req.destinations.reduce((n,p)=>n+p.bytes,0),unique_bytes:Object.values(req.contents).reduce((n,p)=>n+p.bytes,0),
  inherited_sample_unit_requirements:{commit:F.commit,...clean(F.mapping["requirements.json"])},
  all_original_117_destinations_and_115_payload_locators_unchanged:true,
  inherited_locator_scope:"Every inherited locator and its current_packet_path retain the exact accepted SampleUnit donor context. Replaced current same-named files are preserved under history/accepted_sample_unit_operations/.",
  original_accepted_source_object_pairs_unchanged:true});
 S.requirements=req;S.requirements_pin=json("requirements.json",req);
 S.additions={schema:"p196-native-sample-facts-exact-additive-restoration-v1",inherited:{commit:F.commit,requirements:F.mapping["requirements.json"],paths:117,distinct_payloads:115,checkout_payloads:85},
  additions,total_paths:req.required_paths,total_payloads:req.distinct_payloads,all_original_rows_and_locators_preserved:true,
  accepted_module_added:module.module,source_API_review_count:1};
 S.additions_pin=json("restoration_additions.json",S.additions);
 const needed=new Map();
 for(const content of Object.values(req.contents)){
  const candidate=content.kind==="git_blob"?content:content.carrier;if(!candidate)continue;
  need(candidate.kind==="git_blob"&&candidate.repository===C.repository,"Exact existing repository checkout transport");
  const row={bytes:candidate.bytes,git_blob:candidate.blob,sha256:candidate.sha256};
  need(!needed.has(row.sha256)||JSON.stringify(needed.get(row.sha256))===JSON.stringify(row),"Exact shared payload alias");
  needed.set(row.sha256,row);
 }
 const entries=[...needed.values()].sort((a,b)=>a.sha256<b.sha256?-1:a.sha256>b.sha256?1:0),index=old("checkout_payload_index.json");
 const historicalIndexCounts={inherited_checkout_entries:index.inherited_checkout_entries,original_79_entries_unchanged:index.original_79_entries_unchanged,historical_donor_counts:index.historical_donor_counts};
 Object.assign(index,{schema:"p196-native-sample-facts-certificate-checkout-payload-index-v1",entries,entry_count:entries.length,git_tree:treePin(entries),
  total_payload_bytes:entries.reduce((n,p)=>n+p.bytes,0),maximum_payload_bytes:Math.max(...entries.map(p=>p.bytes)),
  origin_requirements:clean(S.requirements_pin),historical_donor_counts:historicalIndexCounts,inherited_checkout_entries:85,original_85_entries_unchanged:true});
 delete index.original_79_entries_unchanged;
 S.entries=entries;S.index=index;S.index_pin=json("checkout_payload_index.json",index);
 for(const row of entries)alias("checkout_payloads/"+row.sha256,row);
 S.counts={imports:39,closure:40,protected_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,new_destinations:additions.length,
  checkout_payloads:entries.length,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes,
  compile_protections:req.destinations.length+1,official_protections:req.destinations.length+23};
 const transport=old("checkout_transport_contract.json");
 Object.assign(transport,{schema:"p196-native-sample-facts-immutable-checkout-transport-contract-v1",requirements_sha256:S.requirements_pin.sha256,
  index_sha256:S.index_pin.sha256,index_bytes:S.index_pin.bytes,git_tree:index.git_tree,payload_count:entries.length,
  total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,inherited_paths:117,inherited_locators:115,inherited_checkout_records:85});
 S.transport_pin=json("checkout_transport_contract.json",transport);
 const input=old("compile_source/harness/execution_inputs.json");
 Object.assign(input,{schema:"p196-native-sample-facts-certificate-execution-inputs-v1",module:C.module,source_sha256:S.source_pin.sha256,
  source_bytes:S.source_pin.bytes,dependency_count:39,complete_closure_count:40,inherited_protected_path_count:117,inherited_requirements_sha256:F.mapping["requirements.json"].sha256});
 input.protected_files=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));S.execution_inputs=input;S.inputs_pin=json("compile_source/harness/execution_inputs.json",input);
 check("new_additions_preserve_117_destinations_and_115_locators",oldReq.destinations.every(x=>JSON.stringify(req.destinations.find(p=>p.path===x.path))===JSON.stringify(x))&&Object.entries(oldReq.contents).every(([key,value])=>JSON.stringify(req.contents[key])===JSON.stringify(value)),{old_paths:117,old_locators:115,current:S.counts});
 check("new_checkout_preserves_exact_85_prior_payloads",old("checkout_payload_index.json").entries.every(x=>JSON.stringify(needed.get(x.sha256))===JSON.stringify(x)),{old:85,current:entries.length,bytes:index.total_payload_bytes,computed_tree:index.git_tree});
 check("new_import_pair_protection_complete_for_39",S.modules.length===39&&S.modules.every(row=>["source","object"].every(kind=>{const p=req.destinations.find(x=>x.path===C.root+"/"+row[kind]);return p&&p.bytes===row[kind+"_bytes"]&&p.sha256===row[kind+"_sha256"];})),{accepted_modules:39,protected_import_paths:78});
 check("new_protected_snapshot_and_49_file_copy_disjoint",S.snapshot_destination!==D+"/prepared_source/NativeSampleFactsCertificate.lean.txt"&&!req.destinations.some(x=>x.path===D+"/prepared_source/NativeSampleFactsCertificate.lean.txt"),{protected_snapshot:S.snapshot_destination,parent_copy:D+"/prepared_source/NativeSampleFactsCertificate.lean.txt"});
 S.historical_pending_full=S.pending_full;S.pending_full=null;
 S.completed_stages.push("B_GENUINE_SAMPLE_UNIT_FULL_AND_ADDITIVE_RESTORATION");return S;
}