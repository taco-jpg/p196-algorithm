function buildGeneric16Repair1Data(d, oldManifest, oldRequest, N, H) {
  const J=x=>JSON.stringify(x,null,2)+'\n', clone=x=>JSON.parse(JSON.stringify(x)), v=p=>d[p].value||JSON.parse(d[p].raw);
  const O=v('metadata/current_construction_config.json'), C=clone(O), files={};
  Object.assign(C,{
    runtime:'rolling_pair_residue_memory_0001/elaboration_repair1_compile',
    package:'reproduction/actual196_candidate110_split21_41ada/rolling_pair_residue_refinement_0001/elaboration_repair_0001/hosted_first_compile',
    source_prefix:'reproduction/actual196_candidate110_split21_41ada/rolling_pair_residue_refinement_0001/elaboration_repair_0001/source_preparation',
    source_commit:'7f63330a9380e3e32ee53626d68651bddab98667',source_tree:'03bea999bc88a060b3cab9c35d2c077ea45e9246',
    peer_commit:'418a2ed78f969c97b6ba092db35e4749f69846c0',peer_readback:'5a63a7cd75afc064af3e857cf60cb0c8b871b5ef',
    Root_commit:'9797aec951d068533e4d8466bd3d5a15a77c11e5',Root_tree:'61f84dc45333665c2b1c955fb6f76a3b0e5cfd44',
    source:N.source.pin,peer:N.peer.pin,Root:N.Root.pin,
    source_API_status:JSON.parse(N.peer.raw).status,Root_API_status:JSON.parse(N.Root.raw).status,
    donor_commit:'7c39f217f26cb657ee4ec93b1a1856bcbac5b824',donor_package:O.package,
    donor_Root_adoption:'81160ca007965e77f627d88a722e3dfe7cd391ba',
    branch:'research/41ada-rolling-pair-residue-memory-0001-elaboration-repair1-compile',
    workflow_path:'.github/workflows/research-41ada-rolling-pair-residue-memory-0001-elaboration-repair1-compile.yml',
    staging:'/tmp/p196_rolling_pair_residue_memory_0001_elaboration_repair1_compile_staging',
    operations_status:'PASS_ROLLING_PAIR_RESIDUE_MEMORY_0001_REPAIR1_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET',
    compile_status:'PASS_ROLLING_PAIR_RESIDUE_MEMORY_0001_REPAIR1_FIRST_COMPILE_SOURCE',
    decoder_status:'PASS_ROLLING_PAIR_RESIDUE_MEMORY_0001_REPAIR1_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE',
    decoder_function:'decodeRollingPairResidueMemory0001ElaborationRepair1OwnedCompileAndOfficialDiagnostics',
    protocol:'p196-rolling-pair-residue-memory-0001-elaboration-repair1-owned-original-compile-official-stdout-v1'
  });
  C.source_API={commit:C.peer_commit,record:C.peer,readback_commit:C.peer_readback,accepted_current_checks:137,prior_source_checks_adopted:1507,replayed:0};
  C.Root_source_API={commit:C.Root_commit,record:C.Root,consumer_record:JSON.parse(N.Root.raw).Root_consumer,accepted_current_checks:33,replayed:0};
  C.reviewed_donor={
    commit:C.donor_commit,prefix:O.package,manifest:oldManifest.pin,Root_source_adoption:C.donor_Root_adoption,
    independent_review_commit:'abff01d3f7f00240fc4ad394fd5499a0c1ff1cf7',
    independent_readback_commit:'be89fb486d0eadaa572c627f16a8602d0b601c84',
    current_source_review:N.prior_ops.pin,current_decoder_review:N.prior_decoder.pin,
    accepted_current_comparisons:1696,accepted_comparisons_replayed:0,
    proof_result:'ORIGINAL_TARGET_FAILED_COMPILATION_NO_OBJECT',
    prior_successful_template_lineage:O.reviewed_donor,
    subject_programs_executed:false
  };
  C.prior_failed_scope=clone(JSON.parse(N.Root.raw).prior_failed_scope);
  C.current_source_compiled=false;C.accepted_checks_replayed=0;
  const replacements=[
    [O.package,C.package],[O.source_prefix,C.source_prefix],[O.runtime,C.runtime],[O.staging,C.staging],
    [O.branch,C.branch],[O.workflow_path,C.workflow_path],
    ['p196-rolling-pair-residue-memory-0001-','p196-rolling-pair-residue-memory-0001-elaboration-repair1-'],
    ['p196.rolling_pair_residue_memory.','p196.rolling_pair_residue_memory.elaboration_repair1.'],
    [O.operations_status,C.operations_status],[O.compile_status,C.compile_status],[O.decoder_status,C.decoder_status],
    [O.decoder_function,C.decoder_function],[O.source_API_status,C.source_API_status],
    [O.source_commit,C.source_commit],[O.source_tree,C.source_tree],
    [O.source.sha256,C.source.sha256],[O.source.git_blob,C.source.git_blob],
    [O.peer_commit,C.peer_commit],[O.peer_readback,C.peer_readback],[O.peer.sha256,C.peer.sha256],[O.peer.git_blob,C.peer.git_blob],
    [O.Root_commit,C.Root_commit],[O.Root_tree,C.Root_tree],[O.Root.sha256,C.Root.sha256],[O.Root.git_blob,C.Root.git_blob]
  ].filter(([a,b])=>a!==b);
  const mapString=x=>replacements.reduce((z,[a,b])=>z.split(a).join(b),x);
  function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,val])=>[mapString(k),rename(val)]));return x;}
  function add(path,raw,existing=false){files[path]={raw,pin:H.pinText(raw),existing};return files[path].pin;}
  const json=(p,x)=>add(p,J(x));
  function alias(p,x){if(!x||!x.pin)throw Error('Missing exact alias '+p);files[p]={...(x.raw===undefined?{}:{raw:x.raw}),pin:{bytes:x.pin.bytes,sha256:x.pin.sha256,git_blob:x.pin.git_blob},existing:true};return files[p].pin;}
  const desc=p=>({path:p,bytes:files[p].pin.bytes,sha256:files[p].pin.sha256});
  for(const row of oldManifest.value.files)alias('history/accepted_generic16_source/'+row.path,{pin:row});
  alias('history/accepted_generic16_source/source_manifest.json',oldManifest);
  alias('history/accepted_generic16_source/review_request.json',oldRequest);
  for(const [p,r]of Object.entries(d))if(!p.startsWith('donor_inputs/'))alias('donor_inputs/'+p,r);
  for(const p of ['reference/current_custody_inventory.json','reference/native_cnf_verification.json','reference/native_cnf_canonical_summary.json','download_bootstrap_artifacts.py','restore_runtime_portable.py','helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py']){
    const r=oldManifest.value.files.find(r=>r.path===p);if(!r)throw Error('Missing unchanged donor file '+p);alias(p,{pin:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}});
  }
  alias('accepted_imports.json',d['accepted_imports.json']);
  alias('compile_source/'+C.name+'.lean.txt',N.source);
  alias('compile_source/independent_source_API_review.json',N.peer);
  alias('reference/current_Root_source_API_review.json',N.Root);
  alias('reference/accepted_generic16_operations_review.json',N.prior_ops);
  alias('reference/accepted_generic16_decoder_review.json',N.prior_decoder);
  for(const [p,r]of Object.entries(N.parent_files))alias('prepared_source/'+p,r);
  const parent=Object.entries(N.parent_files).map(([path,r])=>({path,mode:'100644',type:'blob',...r.pin})).sort((a,b)=>a.path.localeCompare(b.path));
  if(parent.length!==11)throw Error('Exactly eleven current source-directory files required');
  C.parent_source_files=11;
  json('history/parent_source_inventory.json',{schema:'p196-current-source-custody-inventory-v1',commit:C.source_commit,tree:C.source_tree,prefix:C.source_prefix,files:parent,file_count:11,source_only:true,compiler_calls:0,old_source_API_checks_replayed:0});
  json('history/prior_failed_scope.json',{schema:'p196.generic16.repair1.prior_failed_scope.v1',actual:C.prior_failed_scope,complete_custody_commit:'1159b31a6389771f0b960c43b7e85c03e7b4da21',failure_record:N.parent_files['actual_failure_verification.json'].pin,original_requests:1,decoder_invocations:1,archive_requests:0,scope_permanently_closed:true,changed_source_required:true,old_source_rerun_authorized:false,accepted_endpoint_count:0,object:null,source_repair_commit:C.source_commit});
  const si=rename(v('reference/accepted_source_inventory.json'));si.source_bytes=C.source.bytes;
  si.donor_source_inventory={commit:C.donor_commit,...d['reference/accepted_source_inventory.json'].pin};
  si.source_review_commit=C.peer_commit;si.Root_source_API_commit=C.Root_commit;
  json('reference/accepted_source_inventory.json',si);
  const inv=rename(v('compile_source/harness/import_inventory.json'));inv.source_bytes=C.source.bytes;inv.source_inventory_sha256=files['reference/accepted_source_inventory.json'].pin.sha256;
  json('compile_source/harness/import_inventory.json',inv);
  const ep=rename(v('compile_source/harness/endpoint_plan.json'));ep.source=C.source;ep.endpoint_count=5;
  ep.endpoints=C.endpoints.map(name=>({name,qualified_name:C.namespace+'.'+name,compiled:false,official_audited:false}));
  json('compile_source/harness/endpoint_plan.json',ep);
  const oldq=v('requirements.json'),q=rename(oldq);
  const evidence=[
    ['accepted_imports.json','accepted_imports.json'],
    ['accepted_dependencies/accepted_source_inventory.json','reference/accepted_source_inventory.json'],
    ['accepted_dependencies/native_cnf_verification.json','reference/native_cnf_verification.json'],
    ['accepted_dependencies/native_cnf_canonical_summary.json','reference/native_cnf_canonical_summary.json'],
    ['source_api_review.json','compile_source/independent_source_API_review.json'],
    ['source_Root_API_review.json','reference/current_Root_source_API_review.json'],
    ['reviewed_input/'+C.name+'.lean.txt','compile_source/'+C.name+'.lean.txt']
  ];
  const em=Object.fromEntries(evidence.map(([rel,p])=>['/workspace/scratch/41adaf5a294f/'+C.runtime+'/'+rel,p]));
  q.destinations=q.destinations.map(row=>{const p=em[row.path];if(!p)return row;const z=files[p].pin;return{...row,sha256:z.sha256,bytes:z.bytes,content_key:z.sha256};});
  q.contents={};
  for(const row of q.destinations){const p=em[row.path];if(p){const z=files[p].pin;q.contents[z.sha256]={kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:z.git_blob,bytes:z.bytes,sha256:z.sha256,origin:'EXACT_REPAIR1_SOURCE_API_OR_UNCHANGED_ACCEPTED_IMPORT_EVIDENCE',package_path:p};}else{const old=oldq.contents[row.content_key];if(!old)throw Error('Missing unchanged content '+row.path);q.contents[row.content_key]=clone(old);}}
  q.required_paths=q.destinations.length;q.distinct_payloads=Object.keys(q.contents).length;
  q.required_bytes=q.destinations.reduce((n,r)=>n+r.bytes,0);q.unique_bytes=Object.values(q.contents).reduce((n,r)=>n+r.bytes,0);
  json('requirements.json',q);
  const ex=rename(v('compile_source/harness/execution_inputs.json'));ex.source_bytes=C.source.bytes;ex.import_inventory_sha256=files['compile_source/harness/import_inventory.json'].pin.sha256;ex.requirements_sha256=files['requirements.json'].pin.sha256;ex.protected_files=q.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
  json('compile_source/harness/execution_inputs.json',ex);
  const entries=Object.values(q.contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256)), tb=[];
  for(const r of entries){tb.push(...H.utf8Bytes('100644 '+r.sha256+'\0'),...r.git_blob.match(/../g).map(x=>parseInt(x,16)));const supplier=Object.values(files).find(x=>x.pin.git_blob===r.git_blob);files['checkout_payloads/'+r.sha256]=supplier?{...supplier}:{pin:r,existing:true};}
  const tree=H.sha1Bytes([...H.utf8Bytes('tree '+tb.length+'\0'),...tb]),ix=rename(v('checkout_payload_index.json'));
  Object.assign(ix,{git_tree:tree,origin_requirements:desc('requirements.json'),entries,entry_count:entries.length,total_payload_bytes:entries.reduce((n,r)=>n+r.bytes,0),maximum_payload_bytes:Math.max(...entries.map(r=>r.bytes)),direct_content_rows:entries.length,requirements_sha256:files['requirements.json'].pin.sha256});ix.direct_content_bytes=ix.total_payload_bytes;
  json('checkout_payload_index.json',ix);
  const transport=rename(v('checkout_transport_contract.json'));
  transport.scope=C.name+' single-site repair1 strict compile, same-object kernel replay and fresh five-endpoint audit';transport.endpoint_count=5;transport.source_bytes=C.source.bytes;
  transport.checkout={relative_directory:'checkout_payloads',git_tree:tree,unique_payloads:entries.length,total_payload_bytes:ix.total_payload_bytes,maximum_payload_bytes:ix.maximum_payload_bytes,index:desc('checkout_payload_index.json')};
  transport.donor={commit:C.donor_commit,requirements:d['requirements.json'].pin,checkout:d['checkout_payload_index.json'].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2};transport.requirements={path:'requirements.json',...files['requirements.json'].pin};
  json('checkout_transport_contract.json',transport);
  const shape=rename(v('expected_official_protection_shape.json'));shape.original_fixed_files=ex.protected_files;shape.original_fixed_paths=ex.protected_files.map(r=>r.path);shape.original_fixed_count=35;shape.newly_bound_count=shape.newly_bound_paths.length;shape.expected_complete_count=35+shape.newly_bound_count;
  json('expected_official_protection_shape.json',shape);
  const contracts=rename(v('acceptance_contracts.json'));contracts.source_api={required_status:C.source_API_status,required_subject_commit:C.source_commit,actual_review:desc('compile_source/independent_source_API_review.json'),required_fields:JSON.parse(N.peer.raw)};
  contracts.Root_source_api={accepted_commit:C.Root_commit,actual_review:desc('reference/current_Root_source_API_review.json'),required_fields:JSON.parse(N.Root.raw)};contracts.source_inventory=desc('reference/accepted_source_inventory.json');
  json('acceptance_contracts.json',contracts);
  const dep=rename(v('dependency_binding.json'));dep.source_bytes=C.source.bytes;dep.source_api_review=desc('compile_source/independent_source_API_review.json');dep.Root_source_api_review=desc('reference/current_Root_source_API_review.json');dep.original_source_inventory_sha256=files['reference/accepted_source_inventory.json'].pin.sha256;dep.runtime_inventory_sha256=files['compile_source/harness/import_inventory.json'].pin.sha256;
  json('dependency_binding.json',dep);
  C.checkout={count:entries.length,bytes:ix.total_payload_bytes,maximum:ix.maximum_payload_bytes,tree};
  return {files,config:C,old_config:O,replacements,derivations:{},construction_calls:1,subject_calls:0};
}