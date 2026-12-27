function(S,F,H,make) {
 const {clone,need,check,json,alias,treePin}=make(S,F,H),C=S.constants,old=p=>JSON.parse(F.bodies[F.mapping[p].git_blob]);
 need(S.completed_stages.at(-1)==="A_EXACT_SOURCE_API_AND_PARENT_BINDINGS","Stage B input");S.constructor_data_invocations++;
 const req=old("requirements.json"),oldReq=clone(req),D=C.root+"/"+C.runtime;
 const specifications=[
 [S.snapshot_destination,S.source_pin,C.source_commit,"reviewed immutable current source snapshot"],
 [D+"/source_api_review.json",S.api_pin,C.source_API_commit,"accepted source/API peer"],
 [D+"/accepted_dependencies/Root_source_API_adoption.json",S.Root_API_pin,C.Root_API_commit,"Root source/API adoption"],
 [D+"/accepted_dependencies/import_inventory.json",S.inventory_pin,C.source_commit,"exact current 38-import inventory"],
 [D+"/accepted_dependencies/endpoint_plan.json",S.endpoint_pin,null,"new frozen three-endpoint plan"],
 [D+"/accepted_imports.json",S.accepted_pin,null,"new frozen current accepted-import receipt"]];
 const additions=[];
 for(const[destination,pin,commit,purpose]of specifications){
  need(!req.destinations.some(x=>x.path===destination),"Fresh exact destination");
  const content={kind:"git_blob",repository:C.repository,blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256};
  if(commit!==null){content.commit=commit;content.path=pin.path;}else{content.current_packet_path=pin.path;content.publication_identity_kind="COMPUTED_GIT_BLOB_REQUIRES_EXACT_PUBLICATION_BEFORE_ACTIVATION";}
  const row={path:destination,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256};
  need(!req.contents[pin.sha256]||JSON.stringify(req.contents[pin.sha256])===JSON.stringify(content),"No conflicting content locator");
  req.contents[pin.sha256]=content;req.destinations.push(row);additions.push({destination,purpose,row:clone(row),content:clone(content),identity:{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}});
 }
 req.destinations.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 req.contents=Object.fromEntries(Object.entries(req.contents).sort(([a],[b])=>a<b?-1:a>b?1:0));
 req.schema="p196-native-sample-unit-continuation-restoration-requirements-v1";req.compile_preparation_commit=C.source_commit;req.new_runtime_destination=D+"/hosted_runtime";
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;req.required_bytes=req.destinations.reduce((n,p)=>n+p.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((n,p)=>n+p.bytes,0);
 req.inherited_finite_trace_requirements={commit:C.donor_commit,...F.mapping["requirements.json"]};req.all_original_111_destinations_and_109_payload_locators_unchanged=true;
 S.requirements=req;S.requirements_pin=json("requirements.json",req);
 S.additions={schema:"p196-native-sample-unit-exact-additive-restoration-v1",inherited:{commit:C.donor_commit,requirements:F.mapping["requirements.json"],paths:111,distinct_payloads:109,checkout_payloads:79},additions,total_paths:req.required_paths,total_payloads:req.distinct_payloads,all_original_rows_and_locators_preserved:true};
 S.additions_pin=json("restoration_additions.json",S.additions);
 const needed=new Map();
 for(const content of Object.values(req.contents)){const p=content.kind==="git_blob"?content:content.carrier;if(!p)continue;need(p.kind==="git_blob"&&p.repository===C.repository,"Existing exact repository checkout locator");const e={bytes:p.bytes,git_blob:p.blob,sha256:p.sha256};need(!needed.has(p.sha256)||JSON.stringify(needed.get(p.sha256))===JSON.stringify(e),"Consistent checkout aliases");needed.set(p.sha256,e);}
 const entries=[...needed.values()].sort((a,b)=>a.sha256<b.sha256?-1:a.sha256>b.sha256?1:0),index=old("checkout_payload_index.json");
 Object.assign(index,{schema:"p196-native-sample-unit-continuation-checkout-payload-index-v1",entries,entry_count:entries.length,git_tree:treePin(entries),total_payload_bytes:entries.reduce((n,p)=>n+p.bytes,0),maximum_payload_bytes:Math.max(...entries.map(p=>p.bytes)),origin_requirements:{bytes:S.requirements_pin.bytes,sha256:S.requirements_pin.sha256,git_blob:S.requirements_pin.git_blob},historical_donor_counts:{inherited_checkout_entries:index.inherited_checkout_entries,original_63_entries_unchanged:index.original_63_entries_unchanged},inherited_checkout_entries:79,original_79_entries_unchanged:true});
 delete index.original_63_entries_unchanged;S.entries=entries;S.index=index;S.index_pin=json("checkout_payload_index.json",index);for(const p of entries)alias("checkout_payloads/"+p.sha256,p);
 S.counts={imports:S.modules.length,closure:S.modules.length+1,protected_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,new_destinations:additions.length,checkout_payloads:entries.length,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes,compile_protections:req.destinations.length+1,official_protections:req.destinations.length+23};
 const transport=old("checkout_transport_contract.json");Object.assign(transport,{schema:"p196-native-sample-unit-immutable-checkout-transport-contract-v1",requirements_sha256:S.requirements_pin.sha256,index_sha256:S.index_pin.sha256,index_bytes:S.index_pin.bytes,git_tree:index.git_tree,payload_count:entries.length,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,inherited_paths:111,inherited_locators:109,inherited_checkout_records:79});S.transport_pin=json("checkout_transport_contract.json",transport);
 const input=old("compile_source/harness/execution_inputs.json");Object.assign(input,{schema:"p196-native-sample-unit-continuation-execution-inputs-v1",module:C.module,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,dependency_count:38,complete_closure_count:39,inherited_protected_path_count:111,inherited_requirements_sha256:F.mapping["requirements.json"].sha256});
 input.protected_files=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));S.execution_inputs=input;S.inputs_pin=json("compile_source/harness/execution_inputs.json",input);
 check("new_additive_restoration_preserves_111_and_109",oldReq.destinations.every(x=>JSON.stringify(req.destinations.find(p=>p.path===x.path))===JSON.stringify(x))&&Object.entries(oldReq.contents).every(([key,value])=>JSON.stringify(req.contents[key])===JSON.stringify(value)),{old_paths:111,old_locators:109,current:S.counts});
 check("new_checkout_preserves_all_79",old("checkout_payload_index.json").entries.every(x=>JSON.stringify(needed.get(x.sha256))===JSON.stringify(x)),{old:79,current:entries.length,bytes:index.total_payload_bytes,git_tree:index.git_tree});
 check("new_parent_copy_and_source_snapshot_disjoint",S.snapshot_destination!==D+"/prepared_source/NativeSampleUnitContinuation.lean.txt"&&!req.destinations.some(x=>x.path===D+"/prepared_source/NativeSampleUnitContinuation.lean.txt"),{protected_snapshot:S.snapshot_destination,parent_copy:D+"/prepared_source/NativeSampleUnitContinuation.lean.txt",exclusive_copy_semantics_unchanged:true});
 check("new_import_pair_protection_complete",S.modules.every(row=>["source","object"].every(kind=>{const p=req.destinations.find(x=>x.path===C.root+"/"+row[kind]);return p&&p.bytes===row[kind+"_bytes"]&&p.sha256===row[kind+"_sha256"];})),{accepted_modules:38,protected_import_paths:76});
 S.completed_stages.push("B_ADDITIVE_RESTORATION_AND_CHECKOUT_COUNTS");return S;
}