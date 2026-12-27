function checkCurrentStructural32(arg){
 const s=arg.state,H=arg.identity,o=s.objects,f=s.files,c=s.config,old=arg.oldProjection;
 const root="/workspace/scratch/41adaf5a294f",runtime=root+"/"+c.runtime,plan=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"];
 const rows=[],canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 function ck(id,a,e){const r={id:arg.phase+"/"+id,status:canonical(a)===canonical(e)?"PASS":"FAIL",actual:a,expected:e};rows.push(r);if(arg.onRecord)arg.onRecord(r);if(r.status!=="PASS")throw Error(r.id);}
 const has=(path,text,id)=>ck(id||path+"/"+text,f[path].raw.includes(text),true),keyed=(a,key)=>Object.fromEntries(a.map(x=>[x[key],x])),pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 try {
 
 const index=o["checkout_payload_index.json"],transport=o["checkout_transport_contract.json"],gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes}));
 ck("exact23checkout",keyed(index.entries,"sha256"),keyed(gitRows,"sha256"));
 ck("index_shape",[index.repository,index.relative_directory,index.entry_count,index.total_payload_bytes,index.maximum_payload_bytes],["taco-jpg/p196-algorithm","checkout_payloads",23,1602137,800836]);
 ck("sum",gitRows.reduce((n,r)=>n+r.bytes,0),1602137);ck("maximum",Math.max(...gitRows.map(x=>x.bytes)),800836);
 ck("index_origin",index.origin_requirements,{path:"requirements.json",bytes:f["requirements.json"].pin.bytes,sha256:f["requirements.json"].pin.sha256});
 ck("tree_binding",[index.git_tree,transport.checkout.git_tree,plan.checkout_payload_tree],["be06275d87a0c1a991dcf54050e8a6733c4ce7a2","be06275d87a0c1a991dcf54050e8a6733c4ce7a2","be06275d87a0c1a991dcf54050e8a6733c4ce7a2"]);
 for(const row of index.entries)ck("checkout_alias/"+row.sha256,f["checkout_payloads/"+row.sha256].pin,pin3(row));
 ck("transport_index",transport.checkout.index,{path:"checkout_payload_index.json",bytes:f["checkout_payload_index.json"].pin.bytes,sha256:f["checkout_payload_index.json"].pin.sha256});
 ck("transport_counts",[transport.current_records.paths,transport.current_records.payloads,transport.current_records.prospective_compile_protection_entries,transport.current_records.prospective_official_protection_entries],[38,38,39,61]);
 const shape=o["expected_official_protection_shape.json"],fixed=keyed(shape.original_fixed_files,"path"),ip=keyed(inputs.protected_files,"path");
 ck("fixed_shape",fixed,ip);ck("shape_counts",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[38,23,61]);
 ck("unique_new_bound",new Set(shape.newly_bound_paths.map(x=>x.path)).size,23);ck("no_fixed_bound_overlap",shape.newly_bound_paths.filter(x=>fixed[x.path]).length,0);
 ck("new_target_compile_map_count",inputs.protected_files.length+1,39);ck("future_binding_nulls",shape.newly_bound_paths.every(x=>x.sha256===null&&x.bytes===null),true);
 ck("complete_official_paths",new Set([...Object.keys(fixed),...shape.newly_bound_paths.map(x=>x.path)]).size,61);
 ck("fixed_path_list",shape.original_fixed_paths,Object.keys(fixed));
 return {phase:arg.phase,status:"PASS",checks:rows,subject_calls:0,old_successful_checks_replayed:0};
 } catch(e) {return {phase:arg.phase,status:"FAILED_CURRENT_METADATA_OBLIGATION",error:String(e),checks:rows,subject_calls:0,old_successful_checks_replayed:0};}
}