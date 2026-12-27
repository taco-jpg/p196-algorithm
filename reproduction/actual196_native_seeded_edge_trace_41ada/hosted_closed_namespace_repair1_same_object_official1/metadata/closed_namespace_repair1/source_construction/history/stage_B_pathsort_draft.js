function(S,R,H,make) {
 const {clone,need,check,alias,json,oldRaw,rename,treePin}=make(S,R,H),C=S.constants;
 const old=p=>JSON.parse(oldRaw(p)),oldReq=old("requirements.json"),req=clone(oldReq),oldAdds=old("restoration_additions.json");
 const replacements={
  "compile_source/NativeSeededEdgeTrace.lean.txt":{pin:S.source_pin,upstream_evidence_commit:C.source_commit},
  "compile_source/independent_source_API_review.json":{pin:S.api_pin,upstream_evidence_commit:C.source_api_commit},
  "reference/current_Root_source_API_adoption.json":{pin:S.Root_API_pin,upstream_evidence_commit:C.Root_api_commit},
  "compile_source/harness/endpoint_plan.json":{pin:S.endpoint_pin}
 };
 const additions=oldAdds.additions.map(original=>{
  const e=clone(original),changed=replacements[e.package_path];
  e.destination=rename(e.destination);
  if(original.package_path==="compile_source/NativeSeededEdgeTrace.lean.txt")e.destination=S.snapshot_destination;
  e.row.path=e.destination;
  if(changed){
   const p=changed.pin;e.row={path:e.destination,sha256:p.sha256,bytes:p.bytes,content_key:p.sha256};
   e.content={kind:"git_blob",repository:C.repository,blob:p.git_blob,sha256:p.sha256,bytes:p.bytes,
     origin:"EXACT_CURRENT_SOURCE_OR_ADOPTED_METADATA",current_packet_path:e.package_path};
   if(changed.upstream_evidence_commit)e.content.upstream_evidence_commit=changed.upstream_evidence_commit;
   e.inherited_content_locator_reused=false;
  }
  return e;
 });
 const oldNewPaths=new Set(oldAdds.additions.map(e=>e.destination)),inherited=oldReq.destinations.filter(r=>!oldNewPaths.has(r.path));
 need(inherited.length===111&&additions.length===12,"Retained 111-path inheritance and 12 current additions");
 req.destinations=inherited.concat(additions.map(e=>e.row)).sort((a,b)=>a.path.localeCompare(b.path));
 for(const e of additions)req.contents[e.row.content_key]=clone(e.content);
 const used=new Set(req.destinations.map(r=>r.content_key));
 const retiredContents={};for(const k of Object.keys(req.contents))if(!used.has(k)){retiredContents[k]=req.contents[k];delete req.contents[k];}
 Object.assign(req,{compile_preparation_commit:C.source_commit,new_runtime_destination:C.root+"/"+C.runtime+"/hosted_runtime",
   required_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,
   required_bytes:req.destinations.reduce((n,x)=>n+x.bytes,0),unique_bytes:Object.values(req.contents).reduce((n,x)=>n+x.bytes,0)});
 req.current_source_repair={name:"closed_namespace_repair1",donor_operations:C.donor_commit,source:S.source_pin,
   eight_seeded_runtime_destinations_retargeted:true,four_imported_physical_destinations_unchanged:true,
   all_original_111_destinations_and_109_payload_locators_unchanged:true};
 S.requirements=req;S.requirements_pin=json("requirements.json",req);
 S.additions=clone(oldAdds);Object.assign(S.additions,{additions,new_required_paths:req.required_paths,
   new_distinct_payloads:req.distinct_payloads,current_source_repair:"closed_namespace_repair1",
   previous_seeded_operations:C.donor_commit,previous_requirements:R.mapping["requirements.json"]});
 S.additions_pin=json("restoration_additions.json",S.additions);
 const needed=new Map();
 for(const content of Object.values(req.contents)){
  const p=content.kind==="git_blob"?content:content.carrier;if(!p)continue;
  need(p.kind==="git_blob"&&p.repository===C.repository,"Exact retained checkout locator");
  const row={bytes:p.bytes,git_blob:p.blob,sha256:p.sha256};
  need(!needed.has(row.sha256)||JSON.stringify(needed.get(row.sha256))===JSON.stringify(row),"Consistent checkout alias");
  needed.set(row.sha256,row);
 }
 const entries=[...needed.values()].sort((a,b)=>a.sha256.localeCompare(b.sha256)),index=old("checkout_payload_index.json");
 Object.assign(index,{entries,entry_count:entries.length,git_tree:treePin(entries),
   total_payload_bytes:entries.reduce((n,p)=>n+p.bytes,0),maximum_payload_bytes:Math.max(...entries.map(p=>p.bytes)),
   origin_requirements:{commit:null,path:"requirements.json",bytes:S.requirements_pin.bytes,
     sha256:S.requirements_pin.sha256,git_blob:S.requirements_pin.git_blob},
   current_repair:"closed_namespace_repair1",previous_index:R.mapping["checkout_payload_index.json"]});
 const retiredPaths=[];
 for(const [path,pin] of Object.entries(S.mapping)){
  if(path.startsWith("checkout_payloads/")&&!needed.has(path.slice("checkout_payloads/".length))){
   const history="history/accepted_seeded_operations_00a14b75/"+path;
   alias(history,pin);delete S.mapping[path];
   S.changes.push({path,before:pin,after:null,reason:"Retired current payload preserved as exact history alias",history_path:history});
   retiredPaths.push({path,pin,history_path:history});
  }
 }
 for(const p of entries)alias("checkout_payloads/"+p.sha256,p);
 S.entries=entries;S.index=index;S.index_pin=json("checkout_payload_index.json",index);
 S.counts={imports:40,closure:41,protected_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,
  new_destinations:additions.length,compile_protections:req.destinations.length+1,official_protections:req.destinations.length+23,
  checkout_payloads:entries.length,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes};
 const transport=old("checkout_transport_contract.json");
 Object.assign(transport,{requirements_sha256:S.requirements_pin.sha256,index_sha256:S.index_pin.sha256,
  index_bytes:S.index_pin.bytes,git_tree:index.git_tree,payload_count:entries.length,
  total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes});
 S.transport_pin=json("checkout_transport_contract.json",transport);
 const inputs=old("compile_source/harness/execution_inputs.json");
 Object.assign(inputs,{source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,
   protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
 S.execution_inputs=inputs;S.inputs_pin=json("compile_source/harness/execution_inputs.json",inputs);
 const changedRuntime=additions.filter((e,i)=>e.destination!==oldAdds.additions[i].destination);
 check("repair_restoration_count_and_new_destinations_fixed",
  S.counts.protected_paths===123&&S.counts.compile_protections===124&&S.counts.official_protections===146&&
  S.counts.distinct_payloads===120&&changedRuntime.length===8&&entries.length===90,
  {counts:S.counts,retargeted_runtime_paths:changedRuntime.map(x=>x.destination),inherited_old_checks_replayed:0});
 check("only_four_payload_identities_replaced",
  Object.keys(retiredContents).length===4&&retiredPaths.length===4&&
  Object.keys(replacements).every(p=>additions.some(e=>e.package_path===p&&e.row.sha256===replacements[p].pin.sha256)),
  {replacements:Object.fromEntries(Object.entries(replacements).map(([p,x])=>[p,x.pin])),retired_current_paths:retiredPaths});
 check("all_inherited_destinations_and_import_pairs_untouched_by_delta",
  inherited.every(r=>JSON.stringify(req.destinations.find(x=>x.path===r.path))===JSON.stringify(r))&&
  additions.filter(e=>!e.destination.includes("/"+C.runtime+"/")).every(e=>JSON.stringify(e)===JSON.stringify(oldAdds.additions.find(x=>x.destination===e.destination)))&&
  S.mapping["accepted_imports.json"].git_blob===R.mapping["accepted_imports.json"].git_blob&&
  S.mapping["compile_source/harness/import_inventory.json"].git_blob===R.mapping["compile_source/harness/import_inventory.json"].git_blob,
  {inherited_rows:111,physical_added_import_paths:4,accepted_pairs:40,inventory:S.inventory_pin,accepted:S.accepted_pin,semantic_checks_replayed:0});
 check("current_checkout_directory_exact_and_snapshot_collision_absent",
  Object.keys(S.mapping).filter(p=>p.startsWith("checkout_payloads/")).length===entries.length&&
  !req.destinations.some(x=>x.path===C.root+"/"+C.runtime+"/prepared_source/NativeSeededEdgeTrace.lean.txt"),
  {checkout_tree:index.git_tree,checkout_payloads:entries.length,total_bytes:index.total_payload_bytes,
   protected_snapshot:S.snapshot_destination,current_parent_copy:C.root+"/"+C.runtime+"/prepared_source/NativeSeededEdgeTrace.lean.txt"});
 S.retired_current_payloads=retiredPaths;
 json("metadata/closed_namespace_repair1/restoration_delta.json",{
  schema:"p196-seeded-closed-namespace-repair1-exact-restoration-delta-v1",donor:R.mapping["requirements.json"],
  current:S.requirements_pin,old_additions:R.mapping["restoration_additions.json"],current_additions:S.additions_pin,
  retargeted_runtime_paths:changedRuntime.map(x=>x.destination),replaced_payloads:Object.keys(replacements),
  retired_current_payloads:retiredPaths,counts:S.counts,all_prior_raw_bodies_preserved:true,subject_execution:0});
 S.completed_stages.push("B");S.constructor_data_invocations++;return S;
}