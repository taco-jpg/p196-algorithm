function buildPersistentPrefixRepair1Data(d,c,H) {
 const J=v=>JSON.stringify(v,null,2)+'\n',clone=v=>JSON.parse(JSON.stringify(v)),files={};
 const cfg=JSON.parse(c['task_input_reference.json'].raw),oldPlan=JSON.parse(d['plan.json'].raw);
 const C={...cfg,name:'PersistentPrefixRegister0001',runtime:cfg.runtime_relative,workflow_path:cfg.workflow,
  peer_commit:cfg.independent_API_commit,peer_readback:cfg.independent_API_readback,
  Root_commit:cfg.Root_API_commit,peer:cfg.independent_API_record,Root:cfg.Root_API_record,
  source_tree:JSON.parse(c['reference/Root_source_API_review.json'].raw).source_tree,
  endpoints:cfg.endpoints.map(x=>x.split('.').pop()),qualified_endpoints:cfg.endpoints,
  donor_package:cfg.donor_package,donor_Root_adoption:cfg.donor_Root_operations,
  operations_status:'PASS_PERSISTENT_PREFIX_REGISTER_0001_ELABORATION_REPAIR1_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET',
  compile_status:'PASS_PERSISTENT_PREFIX_REGISTER_0001_ELABORATION_REPAIR1_FIRST_COMPILE_SOURCE',
  decoder_status:'PASS_PERSISTENT_PREFIX_REGISTER_0001_ELABORATION_REPAIR1_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE',
  decoder_function:'decodePersistentPrefixRegister0001ElaborationRepair1OwnedCompileAndOfficialDiagnostics',
  protocol:'p196-persistent-prefix-register-0001-elaboration-repair1-owned-original-compile-official-stdout-v1',
  source_API_status:'PASS_PERSISTENT_PREFIX_REGISTER_TWO_SITE_REPAIR1_SOURCE_API',
  Root_API_status:'PASS_PERSISTENT_PREFIX_REGISTER_TWO_SITE_REPAIR1_SOURCE_API'};
 const replacements=[
  [oldPlan.package,C.package],[oldPlan.parent_source_prefix,C.source_prefix],
  [oldPlan.workflow_path,C.workflow_path],[oldPlan.branch,C.branch],
  ['research-41ada-persistent-prefix-register-0001-first-compile','research-41ada-persistent-prefix-register-0001-elaboration-repair1-compile'],
  ['name: p196-persistent-prefix-register-0001-first-compile-','name: p196-persistent-prefix-register-0001-elaboration-repair1-compile-'],
  ['persistent_prefix_register_0001/first_compile',C.runtime],
  ['/tmp/p196_persistent_prefix_register_0001_first_compile_staging',C.staging],
  [oldPlan.stdout_diagnostic.schema,C.protocol],
  [oldPlan.owned_stdout_decoder.function_name,C.decoder_function],
  [oldPlan.required_review_status,C.operations_status],[oldPlan.required_compile_status,C.compile_status],[oldPlan.required_decoder_status,C.decoder_status],
  [oldPlan.compile_preparation_commit,C.source_commit],
  [oldPlan.source_sha256,C.source.sha256],[oldPlan.source_git_blob,C.source.git_blob],
  [oldPlan.source_api_review_commit,C.peer_commit],
  [oldPlan.source_api_review_sha256,C.peer.sha256],
  [d['compile_source/independent_source_API_review.json'].pin.git_blob,C.peer.git_blob],
  [oldPlan.Root_source_API_commit,C.Root_commit],
  [oldPlan.source_Root_API_adoption_sha256,C.Root.sha256],
  [d['reference/current_Root_source_API_review.json'].pin.git_blob,C.Root.git_blob],
  ['PASS_ADAPTIVE_THIRD_PREFIX_REGISTER_SOURCE_API',C.source_API_status],
  ['PASS_PERSISTENT_PREFIX_REGISTER_SOURCE_API',C.Root_API_status]
 ];
 const mapString=x=>replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
 function add(path,raw,existing=false){files[path]={raw,pin:H.pinText(raw),existing};return files[path].pin;}
 function json(path,v){return add(path,J(v));}
 function alias(path,r){files[path]={raw:r.raw,pin:clone(r.pin),existing:true};return files[path].pin;}
 function desc(path){return{path,bytes:files[path].pin.bytes,sha256:files[path].pin.sha256};}
 const dm=JSON.parse(d['source_manifest.json'].raw);
 for(const row of dm.files)files['history/accepted_original_Prefix_operations/'+row.path]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};
 for(const path of ['source_manifest.json','review_request.json','owned_decoder/review_request.json'])alias('history/accepted_original_Prefix_operations/'+path,d[path]);
 for(const [path,r]of Object.entries(d))alias('donor_inputs/'+path,r);
 for(const [path,r]of Object.entries(c))alias('history/preparation_checkpoint/'+path,r);
 for(const path of ['reference/current_custody_inventory.json','reference/native_cnf_verification.json','reference/native_cnf_canonical_summary.json','accepted_imports.json'])alias(path,d[path]);
 alias('compile_source/'+C.name+'.lean.txt',c['source_inputs/'+C.name+'.lean']);
 alias('compile_source/independent_source_API_review.json',c['reference/independent_source_API_review.json']);
 alias('reference/current_Root_source_API_review.json',c['reference/Root_source_API_review.json']);
 alias('reference/accepted_source_inventory.json',c['prepared_data/reference/accepted_source_inventory.json']);
 alias('reference/closed_original_failure.json',c['source_inputs/inputs/failure_verification.json']);
 alias('inputs/canonical_parent_source_directory.json',c['source_directory_metadata.json']);
 const canonical=JSON.parse(c['source_directory_metadata.json'].raw);
 for(const row of canonical.files)alias('prepared_source/'+row.path,c['source_inputs/'+row.path]);
 const parentFiles=canonical.files.map(row=>({path:row.path,mode:'100644',type:'blob',bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob})).sort((a,b)=>a.path.localeCompare(b.path));
 json('history/parent_source_inventory.json',{schema:'p196-current-source-custody-inventory-v1',commit:C.source_commit,tree:C.source_tree,prefix:C.source_prefix,files:parentFiles,file_count:parentFiles.length,source_only:true,compiler_calls:0,old_source_API_checks_replayed:0});
 const inv=rename(JSON.parse(d['compile_source/harness/import_inventory.json'].raw));
 inv.source_bytes=C.source.bytes;inv.source_inventory_sha256=files['reference/accepted_source_inventory.json'].pin.sha256;
 json('compile_source/harness/import_inventory.json',inv);
 const ep=rename(JSON.parse(d['compile_source/harness/endpoint_plan.json'].raw));ep.source=C.source;
 json('compile_source/harness/endpoint_plan.json',ep);
 const req=rename(JSON.parse(d['requirements.json'].raw)),oldReq=JSON.parse(d['requirements.json'].raw);
 const sourceEvidence=[
  ['accepted_imports.json','accepted_imports.json'],
  ['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json'],
  ['accepted_dependencies/native_cnf_verification.json','reference/native_cnf_verification.json'],
  ['accepted_dependencies/native_cnf_canonical_summary.json','reference/native_cnf_canonical_summary.json'],
  ['source_api_review.json','compile_source/independent_source_API_review.json'],
  ['source_Root_API_review.json','reference/current_Root_source_API_review.json'],
  ['reviewed_input/'+C.name+'.lean.txt','compile_source/'+C.name+'.lean.txt']
 ];
 const evidenceMap=Object.fromEntries(sourceEvidence.map(([rel,path])=>['/workspace/scratch/41adaf5a294f/'+C.runtime+'/'+rel,path]));
 req.destinations=req.destinations.map(row=>{const path=evidenceMap[row.path];if(!path)return row;const pin=files[path].pin;return{...row,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256};});
 const contents={};
 for(const row of req.destinations){const path=evidenceMap[row.path];if(path){const pin=files[path].pin;contents[pin.sha256]={kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,origin:'EXACT_REPAIR1_SOURCE_API_OR_UNCHANGED_ACCEPTED_IMPORT_EVIDENCE',package_path:path};}
  else {const old=oldReq.contents[row.content_key];if(!old)throw Error('Missing unchanged locator '+row.path);contents[row.content_key]=clone(old);}}
 req.contents=contents;req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(contents).length;
 req.required_bytes=req.destinations.reduce((n,r)=>n+r.bytes,0);req.unique_bytes=Object.values(contents).reduce((n,r)=>n+r.bytes,0);
 json('requirements.json',req);
 const ex=rename(JSON.parse(d['compile_source/harness/execution_inputs.json'].raw));
 ex.source_bytes=C.source.bytes;ex.import_inventory_sha256=files['compile_source/harness/import_inventory.json'].pin.sha256;
 ex.requirements_sha256=files['requirements.json'].pin.sha256;
 ex.protected_files=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 json('compile_source/harness/execution_inputs.json',ex);
 const entries=Object.values(contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 const treeBytes=[];
 for(const row of entries){treeBytes.push(...H.utf8Bytes('100644 '+row.sha256+'\0'),...row.git_blob.match(/../g).map(x=>parseInt(x,16)));
  const supplier=Object.values(files).find(f=>f.pin.git_blob===row.git_blob);
  files['checkout_payloads/'+row.sha256]=supplier?{...supplier}:{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};}
 const checkoutTree=H.sha1Bytes([...H.utf8Bytes('tree '+treeBytes.length+'\0'),...treeBytes]);
 const ix=rename(JSON.parse(d['checkout_payload_index.json'].raw));ix.git_tree=checkoutTree;ix.origin_requirements=desc('requirements.json');ix.entries=entries;ix.entry_count=entries.length;
 ix.total_payload_bytes=entries.reduce((n,r)=>n+r.bytes,0);ix.maximum_payload_bytes=Math.max(...entries.map(r=>r.bytes));
 ix.direct_content_rows=entries.length;ix.direct_content_bytes=ix.total_payload_bytes;ix.requirements_sha256=files['requirements.json'].pin.sha256;
 json('checkout_payload_index.json',ix);
 const transport=rename(JSON.parse(d['checkout_transport_contract.json'].raw));
 transport.scope='One strict compilation of the current two-site repaired source, one same-object kernel replay and one fresh five-endpoint audit.';
 transport.source_bytes=C.source.bytes;transport.checkout={relative_directory:'checkout_payloads',git_tree:checkoutTree,unique_payloads:entries.length,total_payload_bytes:ix.total_payload_bytes,maximum_payload_bytes:ix.maximum_payload_bytes,index:desc('checkout_payload_index.json')};
 transport.donor={commit:C.donor_commit,requirements:d['requirements.json'].pin,checkout:d['checkout_payload_index.json'].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2};
 transport.requirements={path:'requirements.json',...files['requirements.json'].pin};
 json('checkout_transport_contract.json',transport);
 const shape=rename(JSON.parse(d['expected_official_protection_shape.json'].raw));shape.original_fixed_files=ex.protected_files;shape.original_fixed_paths=ex.protected_files.map(r=>r.path);
 shape.original_fixed_count=ex.protected_files.length;shape.newly_bound_count=shape.newly_bound_paths.length;shape.expected_complete_count=shape.original_fixed_count+shape.newly_bound_count;
 json('expected_official_protection_shape.json',shape);
 const contracts=clone(JSON.parse(d['acceptance_contracts.json'].raw));
 contracts.source_api={required_status:C.source_API_status,required_subject_commit:C.source_commit,target_selector:'$',actual_review:desc('compile_source/independent_source_API_review.json'),required_fields:JSON.parse(c['reference/independent_source_API_review.json'].raw)};
 contracts.Root_source_api={accepted_commit:C.Root_commit,actual_review:desc('reference/current_Root_source_API_review.json'),required_fields:JSON.parse(c['reference/Root_source_API_review.json'].raw)};
 contracts.source_inventory=desc('reference/accepted_source_inventory.json');
 json('acceptance_contracts.json',contracts);
 const dep=rename(JSON.parse(d['dependency_binding.json'].raw));dep.source_bytes=C.source.bytes;dep.source_api_review=desc('compile_source/independent_source_API_review.json');dep.Root_source_api_review=desc('reference/current_Root_source_API_review.json');dep.source_api_target_selector='$';
 dep.original_source_inventory_sha256=files['reference/accepted_source_inventory.json'].pin.sha256;dep.runtime_inventory_sha256=files['compile_source/harness/import_inventory.json'].pin.sha256;
 json('dependency_binding.json',dep);
 json('inputs/first_compile_prerequisites.json',{schema:'p196.persistent_prefix.repair1.first_compile_prerequisites.v1',source_commit:C.source_commit,source:C.source,source_API_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,accepted_dependencies:13,target_closure:14,accepted_source_inventory:desc('reference/accepted_source_inventory.json'),old_failed_actual:C.old_actual,closed_original_and_decoder:C.original_and_decoder_closed,failure_record:desc('reference/closed_original_failure.json'),actual:C.actual,source_status:'UNCOMPILED',source_only:true,old_checks_replayed:0});
 C.checkout={count:entries.length,bytes:ix.total_payload_bytes,maximum:ix.maximum_payload_bytes,tree:checkoutTree};
 C.parent_source_files=parentFiles.length;C.restoration_paths=req.destinations.length;C.distinct_payloads=Object.keys(contents).length;C.compile_protections=req.destinations.length+1;C.official_protections=shape.expected_complete_count;
 return{files,config:C,replacements,derivations:{},source_evidence:sourceEvidence};
}