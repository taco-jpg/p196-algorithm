function buildResidueDataA(D,C,Root,Static,API,SourceManifest,H){
 const data={},raws={},pins={};
 const json=x=>JSON.stringify(x,null,2)+'\n';
 const put=(path,x)=>{data[path]=x;raws[path]=json(x);pins[path]=H.pinText(raws[path]);return pins[path];};
 const renameText=s=>[[C.donor.prefix,C.package],['GuardedHornSeparation0001',C.name],['guarded_horn_separation_0001',C.slug],['guarded-horn-separation-0001',C.kebab],['GUARDED_HORN_SEPARATION_0001',C.upper],['p196.guarded_horn.','p196.saved_table_residue_potential.']].reduce((x,[a,b])=>x.split(a).join(b),s);
 const clone=p=>JSON.parse(renameText(D[p].raw));
 const desc=(path,pin)=>({path,bytes:pin.bytes,sha256:pin.sha256});
 const full=C.endpoints.map(x=>C.namespace+'.'+x),rootDir='/workspace/scratch/41adaf5a294f/'+C.slug+'/first_compile';
 const sourceInventory=clone('reference/accepted_source_inventory.json');
 Object.assign(sourceInventory,{module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_review_commit:C.source_commit,Root_source_API_commit:Root.commit,source_API_evidence_commit:C.source_commit,origin:'Exact accepted thirteen-module Core closure reused unchanged for SavedTableResiduePotential0001',donor_source_inventory:{commit:C.donor.commit,...D['reference/accepted_source_inventory.json'].pin}});
 put('reference/accepted_source_inventory.json',sourceInventory);
 const inventory=clone('compile_source/harness/import_inventory.json');
 Object.assign(inventory,{module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_inventory_sha256:pins['reference/accepted_source_inventory.json'].sha256});
 put('compile_source/harness/import_inventory.json',inventory);
 const endpoint=clone('compile_source/harness/endpoint_plan.json');
 Object.assign(endpoint,{module:C.module,namespace:C.namespace,endpoint_count:3,endpoints:C.endpoints.map(name=>({name,qualified_name:C.namespace+'.'+name,compiled:false,official_audited:false})),source:C.source});
 put('compile_source/harness/endpoint_plan.json',endpoint);
 const req=clone('requirements.json'),oldReq=JSON.parse(D['requirements.json'].raw);
 req.destinations=oldReq.destinations.slice(0,28).map(x=>({...x}));
 req.contents=Object.fromEntries(req.destinations.map(x=>[x.content_key,oldReq.contents[x.content_key]]));
 const oldMeta=new Map(oldReq.destinations.slice(28).map(row=>[row.path.split('/first_compile/')[1],oldReq.contents[row.content_key]]));
 const evidence=[
 ['accepted_imports.json','accepted_imports.json',D['accepted_imports.json'].pin],
 ['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json',pins['reference/accepted_source_inventory.json']],
 ['accepted_dependencies/native_cnf_verification.json','reference/native_cnf_verification.json',{bytes:800836,sha256:'aad841492d05af6cf808da083747b47817dc320197325bb3b17a531d620a3e11',git_blob:'db6eae0d7fc7df03b256a9ad262725240d89c7b3'}],
 ['accepted_dependencies/native_cnf_canonical_summary.json','reference/native_cnf_canonical_summary.json',{bytes:1114,sha256:'3c6bcd2445f741d5343a3c517aac7101d6068e6300122c8b047e684665101835',git_blob:'76363e1c33664773277a53919d759507491fec6a'}],
 ['source_api_review.json','compile_source/independent_source_API_review.json',Static.pin],
 ['source_api_evidence.json','compile_source/independent_Lean_API_evidence.json',API.pin],
 ['source_Root_API_review.json','reference/current_Root_source_API_review.json',Root.pin],
 ['reviewed_input/'+C.name+'.lean.txt','compile_source/'+C.name+'.lean.txt',C.source]];
 for(const [destination,package_path,p]of evidence){
  req.destinations.push({path:rootDir+'/'+destination,sha256:p.sha256,bytes:p.bytes,content_key:p.sha256});
  req.contents[p.sha256]={kind:'git_blob',repository:C.repository,blob:p.git_blob,bytes:p.bytes,sha256:p.sha256,origin:'EXACT_CURRENT_RESIDUE_SOURCE_OR_ACCEPTANCE_EVIDENCE',package_path};
 }
 Object.assign(req,{compile_preparation_commit:C.source_commit,required_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,required_bytes:req.destinations.reduce((n,x)=>n+x.bytes,0),unique_bytes:Object.values(req.contents).reduce((n,x)=>n+x.bytes,0),new_runtime_destination:rootDir+'/hosted_runtime',source_api_review_pending:false,old_target_specific_evidence_replaced_by_current_exact_evidence:true,replaced_target_specific_evidence_count:4,new_independent_API_evidence_paths:1});
 put('requirements.json',req);
 const exec=clone('compile_source/harness/execution_inputs.json');
 Object.assign(exec,{module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,import_inventory_sha256:pins['compile_source/harness/import_inventory.json'].sha256,requirements_sha256:pins['requirements.json'].sha256,protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
 put('compile_source/harness/execution_inputs.json',exec);
 const shape=clone('expected_official_protection_shape.json');
 Object.assign(shape,{module:C.module,original_fixed_files:exec.protected_files,original_fixed_paths:exec.protected_files,original_fixed_count:req.destinations.length,newly_bound_count:shape.newly_bound_paths.length,expected_complete_count:req.destinations.length+shape.newly_bound_paths.length});
 put('expected_official_protection_shape.json',shape);
 const gitRows=Object.values(req.contents).filter(x=>x.kind==='git_blob').map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256<b.sha256?-1:1);
 const body=[];for(const row of gitRows){body.push(...H.utf8Bytes('100644 '+row.sha256+'\0'));for(let i=0;i<40;i+=2)body.push(parseInt(row.git_blob.slice(i,i+2),16));}
 const checkoutTree=H.sha1Bytes([...H.utf8Bytes('tree '+body.length+'\0'),...body]);
 const index=clone('checkout_payload_index.json');
 Object.assign(index,{git_tree:checkoutTree,origin_requirements:desc('requirements.json',pins['requirements.json']),entries:gitRows,entry_count:gitRows.length,total_payload_bytes:gitRows.reduce((n,x)=>n+x.bytes,0),maximum_payload_bytes:Math.max(...gitRows.map(x=>x.bytes)),direct_content_rows:gitRows.length,direct_content_bytes:gitRows.reduce((n,x)=>n+x.bytes,0),requirements_sha256:pins['requirements.json'].sha256});
 put('checkout_payload_index.json',index);
 const transport=clone('checkout_transport_contract.json');
 Object.assign(transport,{scope:'SavedTableResiduePotential0001 first strict compile, same-object kernel check and fresh ordered three-endpoint import audit on the accepted thirteen-module Core closure',module_count:1,endpoint_count:3,source_bytes:C.source.bytes,source_sha256:C.source.sha256,original_reviewed_source_commit:C.source_commit,checkout:{relative_directory:'checkout_payloads',git_tree:checkoutTree,unique_payloads:gitRows.length,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:desc('checkout_payload_index.json',pins['checkout_payload_index.json'])},donor:{commit:C.donor.commit,requirements:D['requirements.json'].pin,checkout:D['checkout_payload_index.json'].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2},current_records:{paths:req.required_paths,payloads:req.distinct_payloads,prospective_compile_protection_entries:req.required_paths+1,prospective_official_protection_entries:shape.expected_complete_count},requirements:{path:'requirements.json',...pins['requirements.json']}});
 put('checkout_transport_contract.json',transport);
 const parentRows=SourceManifest.value.files.filter(x=>x.path.startsWith('residue/')).map(x=>({path:x.path.slice(8),bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));
 put('history/parent_source_inventory.json',{schema:'p196-residue-exact-parent-source-inventory-v1',commit:C.source_commit,prefix:C.source_prefix,files:parentRows,source_only:true,source_execution_calls:0,old_checks_replayed:0});
 return {data,raws,pins,evidence,checkoutTree,counts:{restoration:req.required_paths,payloads:req.distinct_payloads,compile:req.required_paths+1,official:shape.expected_complete_count,checkout:index.entry_count,checkout_bytes:index.total_payload_bytes,checkout_max:index.maximum_payload_bytes,parent_source_files:parentRows.length},fullEndpoints:full};
}
