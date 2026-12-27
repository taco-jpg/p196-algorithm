function buildFocused385Data(d,dm,I,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+'\n',files={};
 const C=clone(I.config),old=JSON.parse(d['metadata/current_construction_config.json'].raw),op=JSON.parse(d['plan.json'].raw),full=JSON.parse(I.Prefix_FULL.raw),api=JSON.parse(I.Root_API.raw);
 C.status='BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION';
 C.accepted_dependencies=14;C.target_closure=15;C.pending_dependencies=0;
 C.peer_commit=C.Root_commit;C.peer=clone(C.Root);C.peer_readback=null;
 C.Prefix_dependency.Root_FULL={commit:I.Prefix_FULL.commit,tree:I.Prefix_FULL.tree,prefix:I.Prefix_FULL.prefix,record:I.Prefix_FULL.pin};
 C.actual=clone(C.current_target_actual);C.source_status='UNCOMPILED';
 const replacementPairs=[
  [old.package,C.package],[old.source_prefix,C.source_prefix],[old.workflow_path,C.workflow_path],[old.branch,C.branch],
  [old.runtime,C.runtime],[old.staging,C.staging],[old.protocol,C.protocol],[old.decoder_function,C.decoder_function],
  [old.operations_status,C.operations_status],[old.compile_status,C.compile_status],[old.decoder_status,C.decoder_status],
  [old.source_commit,C.source_commit],[old.source.sha256,C.source.sha256],[old.source.git_blob,C.source.git_blob],
  [old.peer_commit,C.Root_commit],[old.peer.sha256,C.Root.sha256],[old.peer.git_blob,C.Root.git_blob],
  [old.Root_commit,C.Root_commit],[old.Root.sha256,C.Root.sha256],[old.Root.git_blob,C.Root.git_blob],
  [old.source_API_status,C.source_API_status],[old.Root_API_status,C.Root_API_status],
  ['PERSISTENT_PREFIX_REGISTER_0001_ELABORATION_REPAIR1','ADAPTIVE_THIRD_PREFIX_REGISTER_0001_REPAIR1'],
  ['PersistentPrefixRegister0001',C.name],['persistent-prefix-register-0001','adaptive-third-prefix-register-0001'],
  ['persistent_prefix_register_0001','adaptive_third_prefix_register_0001'],['memory_run_view','next_projection']
 ].filter(([a,b])=>a!==b);
 function mapString(s){for(const[a,b]of replacementPairs)s=s.split(a).join(b);return s;}
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
 function add(p,raw){files[p]={raw,pin:H.pinText(raw),existing:false};return files[p].pin;}
 function json(p,x){return add(p,J(x));}
 function alias(p,r){files[p]={pin:clone(r.pin),existing:true};if(typeof r.raw==='string')files[p].raw=r.raw;}
 function desc(p){const x=files[p].pin;return{path:p,bytes:x.bytes,sha256:x.sha256};}
 function donorAlias(p){if(d[p])alias(p,d[p]);else{const r=dm.files.find(r=>r.path===p);if(!r)throw Error('Missing donor descriptor '+p);alias(p,{pin:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}});}}
 if(full.status!=='FULL'||full.full_kernel_acceptance!==true||full.module!==C.Prefix_dependency.module||full.source.sha256!==C.Prefix_dependency.source.sha256||full.object.sha256!==C.Prefix_dependency.observed_object.sha256)throw Error('Genuine Prefix FULL required');
 for(const k of ['compile','same_object_kernel','fresh_imported_axiom_audit'])if(full[k].returncode!==0)throw Error('Prefix phase '+k);
 if(full.accepted_dependencies!==13||full.total_closure!==14||full.fresh_imported_axiom_audit.endpoint_count!==5)throw Error('Prefix FULL closure/endpoints');
 for(const row of dm.files)alias('history/accepted_Prefix_repair1_operations/'+row.path,{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}});
 for(const p of ['source_manifest.json','review_request.json','owned_decoder/review_request.json'])alias('history/accepted_Prefix_repair1_operations/'+p,d[p]);
 for(const[p,r]of Object.entries(d))alias('donor_inputs/'+p,r);
 for(const[p,r]of Object.entries(I.checkpoint_aliases))alias('history/preparation_checkpoint_0001/'+p,r);
 for(const p of ['reference/current_custody_inventory.json','reference/native_cnf_verification.json','reference/native_cnf_canonical_summary.json','download_bootstrap_artifacts.py','restore_runtime_portable.py','helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py'])donorAlias(p);
 alias('compile_source/'+C.name+'.lean.txt',I.source);
 alias('compile_source/independent_source_API_review.json',I.Root_API);
 alias('reference/current_Root_source_API_review.json',I.Root_API);
 alias('reference/PersistentPrefix_FULL_acceptance.json',I.Prefix_FULL);
 alias('reference/PersistentPrefix_source.lean',I.Prefix_source);
 alias('reference/PersistentPrefix_object.olean',{pin:full.object});
 alias('reference/donor_operations_review.json',I.donor_ops_review);
 alias('reference/donor_decoder_review.json',I.donor_decoder_review);
 for(const row of I.parent.files){const r=I.parent_raws[row.path];alias('prepared_source/'+row.path,r||{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}});}
 json('history/parent_source_inventory.json',I.parent);
 const base=JSON.parse(d['reference/accepted_source_inventory.json'].raw);
 const prefixRow={module:full.module,direct_p196_imports:['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],
 source:'anchored_successor_normalization/native/lean/'+full.module.replaceAll('.','/')+'.lean',
 object:'anchored_successor_normalization/native/lean/'+full.module.replaceAll('.','/')+'.olean',
 source_bytes:full.source.bytes,source_sha256:full.source.sha256,source_git_blob:full.source.git_blob,
 object_bytes:full.object.bytes,object_sha256:full.object.sha256,object_git_blob:full.object.git_blob};
 const modules=[...clone(base.modules),prefixRow];
 const si={schema:'p196-adaptive-third-prefix-register-0001-import-inventory-v1',status:'ACCEPTED_DEPENDENCIES_SOURCE_ONLY_TARGET',
 module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,direct_p196_imports:[full.module],
 accepted_import_module_count:14,pending_import_module_count:0,target_closure_module_count:15,modules,
 origin:'Thirteen unchanged accepted donor rows plus genuine Root FULL PersistentPrefix7545 source/object.',
 source_recompiles:0,old_import_replays:0,donor_source_inventory:d['reference/accepted_source_inventory.json'].pin,
 source_review_commit:C.Root_commit,Root_source_API_commit:C.Root_commit,target_source_commit:C.source_commit,
 material_source_edits:2,actual_declaration_count:24,all_24_declaration_headers_unchanged:true,
 single_source_API_authority:true,Prefix_FULL_acceptance:{commit:I.Prefix_FULL.commit,record:I.Prefix_FULL.pin},
 scope:'The target remains uncompiled. Prefix FULL resolves the historical pending dependency without changing the accepted source/API record.'};
 json('reference/accepted_source_inventory.json',si);
 const inv=rename(JSON.parse(d['compile_source/harness/import_inventory.json'].raw));
 Object.assign(inv,{source_bytes:C.source.bytes,accepted_dependency_modules:14,prospective_total_module_closure:15,direct_p196_imports:[full.module],source_inventory_sha256:files['reference/accepted_source_inventory.json'].pin.sha256,modules,required_dependency_modules:14,pending_full_dependency_modules:0,source_path_aliases:[]});
 json('compile_source/harness/import_inventory.json',inv);
 const pairFiles=modules.flatMap(r=>['source','object'].map(k=>({path:'/workspace/scratch/41adaf5a294f/'+r[k],sha256:r[k+'_sha256'],bytes:r[k+'_bytes']})));
 const ai=clone(JSON.parse(d['accepted_imports.json'].raw));
 Object.assign(ai,{schema:'p196-adaptive-third-prefix-register-0001-accepted-imports-v1',accepted_dependency_modules:14,target_closure_modules:15,source_inventory_sha256:files['reference/accepted_source_inventory.json'].pin.sha256,protected_files:pairFiles});
 json('accepted_imports.json',ai);
 const ep=rename(JSON.parse(d['compile_source/harness/endpoint_plan.json'].raw));ep.source=C.source;json('compile_source/harness/endpoint_plan.json',ep);
 const oldReq=JSON.parse(d['requirements.json'].raw),req=rename(oldReq);
 const evidence=[
 ['accepted_imports.json','accepted_imports.json'],
 ['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json'],
 ['accepted_dependencies/native_cnf_verification.json','reference/native_cnf_verification.json'],
 ['accepted_dependencies/native_cnf_canonical_summary.json','reference/native_cnf_canonical_summary.json'],
 ['source_api_review.json','compile_source/independent_source_API_review.json'],
 ['source_Root_API_review.json','reference/current_Root_source_API_review.json'],
 ['reviewed_input/'+C.name+'.lean.txt','compile_source/'+C.name+'.lean.txt'],
 ['accepted_dependencies/PersistentPrefix_FULL_acceptance.json','reference/PersistentPrefix_FULL_acceptance.json']];
 const emap=Object.fromEntries(evidence.map(([r,p])=>['/workspace/scratch/41adaf5a294f/'+C.runtime+'/'+r,p]));
 const prefixPair=pairFiles.slice(-2);
 req.destinations=req.destinations.map(row=>{const p=emap[row.path];return p?{...row,sha256:files[p].pin.sha256,bytes:files[p].pin.bytes,content_key:files[p].pin.sha256}:row;});
 for(const row of prefixPair)req.destinations.push({...row,content_key:row.sha256});
 const lastPath='/workspace/scratch/41adaf5a294f/'+C.runtime+'/accepted_dependencies/PersistentPrefix_FULL_acceptance.json';
 req.destinations.push({path:lastPath,sha256:I.Prefix_FULL.pin.sha256,bytes:I.Prefix_FULL.pin.bytes,content_key:I.Prefix_FULL.pin.sha256});
 const contents={};
 for(const row of req.destinations){
  const p=emap[row.path];
  if(p){const pin=files[p].pin;contents[pin.sha256]={kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,origin:'EXACT_CURRENT_SOURCE_API_OR_ACCEPTED_DEPENDENCY_EVIDENCE',package_path:p};}
  else if(prefixPair.some(r=>r.path===row.path)){const pin=row.path.endsWith('.olean')?full.object:full.source;contents[pin.sha256]={kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,origin:'GENUINE_ROOT_FULL_PERSISTENT_PREFIX_REPAIR1',package_path:row.path.endsWith('.olean')?'reference/PersistentPrefix_object.olean':'reference/PersistentPrefix_source.lean'};}
  else{if(!oldReq.contents[row.content_key])throw Error('Lost immutable donor locator '+row.path);contents[row.content_key]=clone(oldReq.contents[row.content_key]);}
 }
 Object.assign(req,{contents,accepted_dependencies:14,target_closure:15,required_paths:req.destinations.length,distinct_payloads:Object.keys(contents).length,
 required_bytes:req.destinations.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(contents).reduce((n,r)=>n+r.bytes,0)});
 json('requirements.json',req);
 const ex=rename(JSON.parse(d['compile_source/harness/execution_inputs.json'].raw));
 Object.assign(ex,{source_bytes:C.source.bytes,dependency_count:14,complete_closure_count:15,import_inventory_sha256:files['compile_source/harness/import_inventory.json'].pin.sha256,requirements_sha256:files['requirements.json'].pin.sha256,protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
 json('compile_source/harness/execution_inputs.json',ex);
 const entries=Object.values(contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256)),tb=[];
 for(const r of entries){tb.push(...H.utf8Bytes('100644 '+r.sha256+'\0'),...r.git_blob.match(/../g).map(v=>parseInt(v,16)));const found=Object.values(files).find(f=>f.pin.git_blob===r.git_blob);alias('checkout_payloads/'+r.sha256,found||{pin:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}});}
 const checkoutTree=H.sha1Bytes([...H.utf8Bytes('tree '+tb.length+'\0'),...tb]),ix=rename(JSON.parse(d['checkout_payload_index.json'].raw));
 Object.assign(ix,{git_tree:checkoutTree,origin_requirements:desc('requirements.json'),entries,entry_count:entries.length,total_payload_bytes:entries.reduce((n,r)=>n+r.bytes,0),maximum_payload_bytes:Math.max(...entries.map(r=>r.bytes)),direct_content_rows:entries.length,requirements_sha256:files['requirements.json'].pin.sha256});ix.direct_content_bytes=ix.total_payload_bytes;
 json('checkout_payload_index.json',ix);
 const tr=rename(JSON.parse(d['checkout_transport_contract.json'].raw));
 Object.assign(tr,{scope:'One first compile of the exact current focused385 source; one same-object kernel replay; one fresh five-endpoint audit.',source_bytes:C.source.bytes,checkout:{relative_directory:'checkout_payloads',git_tree:checkoutTree,unique_payloads:entries.length,total_payload_bytes:ix.total_payload_bytes,maximum_payload_bytes:ix.maximum_payload_bytes,index:desc('checkout_payload_index.json')},donor:{commit:C.donor_commit,requirements:d['requirements.json'].pin,checkout:d['checkout_payload_index.json'].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2,additional_FULL_pair_paths:2},requirements:{path:'requirements.json',...files['requirements.json'].pin}});
 json('checkout_transport_contract.json',tr);
 const sh=rename(JSON.parse(d['expected_official_protection_shape.json'].raw));Object.assign(sh,{original_fixed_files:ex.protected_files,original_fixed_paths:ex.protected_files.map(r=>r.path),original_fixed_count:ex.protected_files.length,newly_bound_count:sh.newly_bound_paths.length,expected_complete_count:ex.protected_files.length+sh.newly_bound_paths.length});json('expected_official_protection_shape.json',sh);
 const co=rename(JSON.parse(d['acceptance_contracts.json'].raw));
 co.source_api={required_status:C.source_API_status,required_subject_commit:C.source_commit,target_selector:'$',actual_review:desc('compile_source/independent_source_API_review.json'),required_fields:api};
 co.Root_source_api={accepted_commit:C.Root_commit,actual_review:desc('reference/current_Root_source_API_review.json'),required_fields:api};
 co.source_inventory=desc('reference/accepted_source_inventory.json');
 co.single_source_API_authority={authority_count:1,aliases_one_exact_record:true,second_reviewer_claimed:false};
 co.Prefix_FULL={accepted_commit:I.Prefix_FULL.commit,actual_review:desc('reference/PersistentPrefix_FULL_acceptance.json'),required_fields:full,accepted_row:prefixRow,source:full.source,object:full.object};
 json('acceptance_contracts.json',co);
 const dep=rename(JSON.parse(d['dependency_binding.json'].raw));
 Object.assign(dep,{source_bytes:C.source.bytes,source_api_review:desc('compile_source/independent_source_API_review.json'),Root_source_api_review:desc('reference/current_Root_source_API_review.json'),source_api_target_selector:'$',accepted_dependencies:14,target_closure:15,protected_paths:req.destinations.length,distinct_payloads:Object.keys(contents).length,original_source_inventory_sha256:files['reference/accepted_source_inventory.json'].pin.sha256,runtime_inventory_sha256:files['compile_source/harness/import_inventory.json'].pin.sha256,accepted_import_receipt_sha256:files['accepted_imports.json'].pin.sha256,accepted_module_pins:Object.fromEntries(modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}])),source_API_authority_count:1,source_API_roles_alias:true,Prefix_FULL_review:desc('reference/PersistentPrefix_FULL_acceptance.json'),Prefix_FULL_commit:I.Prefix_FULL.commit});
 json('dependency_binding.json',dep);
 json('inputs/first_compile_prerequisites.json',{schema:'p196.focused385.repair1.first_compile_prerequisites.v1',source_commit:C.source_commit,source:C.source,source_API_commit:C.Root_commit,unique_source_API_authorities:1,accepted_dependencies:14,target_closure:15,Prefix_FULL:{commit:I.Prefix_FULL.commit,record:I.Prefix_FULL.pin,source:full.source,object:full.object},pending_dependencies:0,accepted_source_inventory:desc('reference/accepted_source_inventory.json'),actual:C.actual,source_status:'UNCOMPILED',source_only:true,old_checks_replayed:0});
 C.checkout={count:entries.length,bytes:ix.total_payload_bytes,maximum:ix.maximum_payload_bytes,tree:checkoutTree};C.parent_source_files=I.parent.files.length;C.restoration_paths=req.destinations.length;C.distinct_payloads=Object.keys(contents).length;C.compile_protections=req.destinations.length+1;C.official_protections=sh.expected_complete_count;
 json('metadata/recovery_incident.json',I.recovery_incident);
 return{files,config:C,old_config:old,replacements:replacementPairs,derivations:{},source_evidence:evidence,prefix_row:prefixRow};
}
