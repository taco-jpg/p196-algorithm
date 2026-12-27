function buildRollingCollisionData(i,s,peerFile,root,H) {
  const files={}, J=v=>JSON.stringify(v,null,2)+'\n', clone=v=>JSON.parse(JSON.stringify(v));
  const C={
    name:'RollingPairResidueCollision0001',
    module:'P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueCollision0001',
    namespace:'Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001',
    slug:'rolling-pair-residue-collision-0001',
    runtime:'rolling_pair_residue_collision_0001/first_compile',
    package:'reproduction/actual196_candidate110_split21_41ada/rolling_pair_residue_refinement_0001/single_alias_negative_chain_hosted_first_compile',
    source_prefix:'reproduction/actual196_candidate110_split21_41ada/rolling_pair_residue_refinement_0001/single_alias_negative_chain_source_0001',
    source_commit:'ada04d29048150d6b557a00837df3ad0d86be57e',
    source_tree:'f778b7b7f9518e88a6e4c2ba00eef2c7cd186e69',
    peer_commit:'2dea40e0e0b0dfdd987df5b27e5ba608e464bea5',
    peer_readback:'6fc853d5b00839384717ccac7ca199723ffbadd6',
    Root_commit:root.commit, Root_tree:root.tree,
    source:s.source.pin, peer:peerFile.pin, Root:root.pin,
    donor_commit:'f8fede80144b044386064d57139387832233a83b',
    donor_package:'reproduction/actual196_candidate110_split21_41ada/depth_three_alias_separation_0001/hosted_first_compile',
    donor_Root_adoption:'42852d894fdf5fc2b4859504347bde4f27107d08',
    donor_actual_FULL_Root:'2704e66d31b9722257b9b1dd63ad626ddca4811c',
    endpoints:JSON.parse(peerFile.raw).complete_printed_endpoint_order,
    source_API_status:JSON.parse(peerFile.raw).status,
    Root_API_status:JSON.parse(root.raw).status,
    accepted_dependencies:13,target_closure:14,restoration_paths:35,compile_protections:36,official_protections:58
  };
  C.qualified_endpoints=C.endpoints.map(n=>C.namespace+'.'+n);
  C.branch='research/41ada-'+C.slug+'-first-compile';
  C.workflow_path='.github/workflows/research-41ada-'+C.slug+'-first-compile.yml';
  C.staging='/tmp/p196_rolling_pair_residue_collision_0001_first_compile_staging';
  C.operations_status='PASS_ROLLING_PAIR_RESIDUE_COLLISION_0001_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET';
  C.compile_status='PASS_ROLLING_PAIR_RESIDUE_COLLISION_0001_FIRST_COMPILE_SOURCE';
  C.decoder_status='PASS_ROLLING_PAIR_RESIDUE_COLLISION_0001_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE';
  C.decoder_function='decodeRollingPairResidueCollision0001OwnedCompileAndOfficialDiagnostics';
  C.protocol='p196-rolling-pair-residue-collision-0001-owned-original-compile-official-stdout-v1';
  const replacements=[
    ['reproduction/actual196_candidate110_split21_41ada/depth_three_alias_separation_0001/hosted_first_compile',C.package],
    ['reproduction/actual196_candidate110_split21_41ada/depth_three_alias_separation_0001/physical_certificate_source',C.source_prefix],
    ['DepthThreeAliasSeparation0001',C.name],
    ['depth_three_alias_separation_0001','rolling_pair_residue_collision_0001'],
    ['depth-three-alias-separation-0001',C.slug],
    ['DEPTH_THREE_ALIAS_SEPARATION_0001','ROLLING_PAIR_RESIDUE_COLLISION_0001'],
    ['p196.depth_three_alias.','p196.rolling_pair_residue_collision.'],
    ['depth_three_alias_current_accepted_dependencies','rolling_pair_residue_collision_current_accepted_dependencies'],
    ['ea41c38f8a5ffea5bb01fff118bd2c74c8e31a03',C.source_commit],
    ['4fd7e3c625d6de4d0e1c41636d56180c2a5f1b3108b643c03ac1460381ce9dfb',C.source.sha256],
    ['b216b09ace981b07c4946896511be9ab524aac11',C.source.git_blob],
    ['633a4b7fe37449c9a7e183a800550381288db7a7',C.peer_commit],
    ['15bf685e519b50d7b1805df9c2dc9369d86a05707345b0d539d45bc3ebb744ca',C.peer.sha256],
    ['1540ac3623a17b97f3fc31ede75c5952ccb96072',C.peer.git_blob],
    ['40e4b109d97d1531ab48cedb5e085711e782885c',C.Root_commit],
    ['2af0cba8ccd6a7af0fd3fcc167bde1d09b90db3e2d0b555390e3f7a49f87444d',C.Root.sha256],
    ['13bdb1c39b52925175565ccdb706e3fb15a0ae79',C.Root.git_blob]
  ];
  const mapString=x=>replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
  function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
  function add(path,raw,existing=false){const pin=H.pinText(raw);files[path]={raw,pin,existing};return pin;}
  function addJSON(path,o){return add(path,J(o));}
  function alias(path,o){files[path]={raw:o.raw,pin:clone(o.pin),existing:true};return files[path].pin;}
  function descriptor(path){const {bytes,sha256}=files[path].pin;return{path,bytes,sha256};}
  const donorManifest=JSON.parse(i['expected/source_manifest.json'].raw);
  for(const row of donorManifest.files) files['history/accepted_DepthThree_source/'+row.path]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};
  alias('history/accepted_DepthThree_source/source_manifest.json',i['expected/source_manifest.json']);
  alias('history/accepted_DepthThree_source/review_request.json',i['review_request.json']);
  alias('history/accepted_DepthThree_source/owned_decoder/review_request.json',i['owned_decoder/review_request.json']);
  for(const [path,o] of Object.entries(i))if(o.raw!==undefined)alias('donor_inputs/'+path,o);
  for(const path of ['reference/current_custody_inventory.json','reference/native_cnf_verification.json','reference/native_cnf_canonical_summary.json']){
    const row=donorManifest.files.find(r=>r.path===path);if(!row)throw Error('Missing unchanged reference '+path);
    files[path]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};
  }
  alias('accepted_imports.json',i['accepted_imports.json']);
  alias('compile_source/'+C.name+'.lean.txt',s.source);
  alias('compile_source/independent_source_API_review.json',peerFile);
  alias('reference/current_Root_source_API_review.json',root);
  for(const [path,key] of [
    [C.name+'.lean','source'],['review_request.json','request'],['accepted/Core.lean','core'],
    ['history/literal_diagnosis.lean','old_literal_source'],['exact_source_delta.json','source_delta'],
    ['bounded_supplier_lookup.json','supplier_lookup'],['inputs/rejected_result.json','rejected_result']
  ])alias('prepared_source/'+path,s[key]);
  const parentFiles=Object.entries(files).filter(([path])=>path.startsWith('prepared_source/')).map(([path,o])=>({path:path.slice(16),mode:'100644',type:'blob',...o.pin})).sort((a,b)=>a.path.localeCompare(b.path));
  addJSON('history/parent_source_inventory.json',{schema:'p196-current-source-custody-inventory-v1',commit:C.source_commit,tree:C.source_tree,prefix:C.source_prefix,files:parentFiles,file_count:parentFiles.length,source_only:true,compiler_calls:0,old_source_API_checks_replayed:0});
  const srcInv=rename(JSON.parse(i['reference/accepted_source_inventory.json'].raw));
  srcInv.source_bytes=C.source.bytes;
  srcInv.donor_source_inventory={commit:C.donor_commit,...i['reference/accepted_source_inventory.json'].pin};
  srcInv.source_review_commit=C.peer_commit;srcInv.Root_source_API_commit=C.Root_commit;
  addJSON('reference/accepted_source_inventory.json',srcInv);
  const inv=rename(JSON.parse(i['expected/import_inventory.json'].raw));
  inv.source_bytes=C.source.bytes;inv.source_inventory_sha256=files['reference/accepted_source_inventory.json'].pin.sha256;
  addJSON('compile_source/harness/import_inventory.json',inv);
  const ep=rename(JSON.parse(i['expected/endpoint_plan.json'].raw));
  ep.source=C.source;ep.endpoint_count=C.endpoints.length;ep.endpoints=C.endpoints.map(name=>({name,qualified_name:C.namespace+'.'+name,compiled:false,official_audited:false}));
  addJSON('compile_source/harness/endpoint_plan.json',ep);
  const req=rename(JSON.parse(i['expected/requirements.json'].raw)),oldReq=JSON.parse(i['expected/requirements.json'].raw);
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
  for(const row of req.destinations){const path=evidenceMap[row.path];if(path){const pin=files[path].pin;contents[pin.sha256]={kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,origin:'EXACT_CURRENT_ROLLING_COLLISION_SOURCE_API_OR_UNCHANGED_ACCEPTED_IMPORT_EVIDENCE',package_path:path};}
    else {const old=oldReq.contents[row.content_key];if(!old)throw Error('Missing unchanged content '+row.path);contents[row.content_key]=clone(old);}}
  req.contents=contents;req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(contents).length;
  req.required_bytes=req.destinations.reduce((n,r)=>n+r.bytes,0);req.unique_bytes=Object.values(contents).reduce((n,r)=>n+r.bytes,0);
  addJSON('requirements.json',req);
  const ex=rename(JSON.parse(i['expected/execution_inputs.json'].raw));
  ex.source_bytes=C.source.bytes;ex.import_inventory_sha256=files['compile_source/harness/import_inventory.json'].pin.sha256;
  ex.requirements_sha256=files['requirements.json'].pin.sha256;
  ex.protected_files=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
  addJSON('compile_source/harness/execution_inputs.json',ex);
  const entries=Object.values(contents).filter(r=>r.kind==='git_blob').map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  const treeBytes=[];
  for(const row of entries){treeBytes.push(...H.utf8Bytes('100644 '+row.sha256+'\0'),...row.git_blob.match(/../g).map(x=>parseInt(x,16)));
    const supplier=Object.values(files).find(f=>f.pin.git_blob===row.git_blob);
    files['checkout_payloads/'+row.sha256]=supplier?{...supplier}:{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};}
  const checkoutTree=H.sha1Bytes([...H.utf8Bytes('tree '+treeBytes.length+'\0'),...treeBytes]);
  const ix=rename(JSON.parse(i['checkout_payload_index.json'].raw));
  ix.git_tree=checkoutTree;ix.origin_requirements=descriptor('requirements.json');ix.entries=entries;ix.entry_count=entries.length;
  ix.total_payload_bytes=entries.reduce((n,r)=>n+r.bytes,0);ix.maximum_payload_bytes=Math.max(...entries.map(r=>r.bytes));
  ix.direct_content_rows=entries.length;ix.direct_content_bytes=ix.total_payload_bytes;ix.requirements_sha256=files['requirements.json'].pin.sha256;
  addJSON('checkout_payload_index.json',ix);
  const transport=rename(JSON.parse(i['checkout_transport_contract.json'].raw));
  transport.scope=C.name+' first strict compile, same-object kernel replay and fresh seven-endpoint audit on the unchanged accepted Core closure';
  transport.endpoint_count=C.endpoints.length;transport.source_bytes=C.source.bytes;
  transport.checkout={relative_directory:'checkout_payloads',git_tree:checkoutTree,unique_payloads:entries.length,total_payload_bytes:ix.total_payload_bytes,maximum_payload_bytes:ix.maximum_payload_bytes,index:descriptor('checkout_payload_index.json')};
  transport.donor={commit:C.donor_commit,requirements:i['expected/requirements.json'].pin,checkout:i['checkout_payload_index.json'].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2};
  transport.requirements={path:'requirements.json',...files['requirements.json'].pin};
  addJSON('checkout_transport_contract.json',transport);
  const shape=rename(JSON.parse(i['expected/official_protection_shape.json'].raw));
  shape.original_fixed_files=ex.protected_files;shape.original_fixed_paths=ex.protected_files.map(r=>r.path);
  shape.original_fixed_count=ex.protected_files.length;shape.newly_bound_count=shape.newly_bound_paths.length;
  shape.expected_complete_count=shape.original_fixed_count+shape.newly_bound_count;
  addJSON('expected_official_protection_shape.json',shape);
  const contracts=rename(JSON.parse(i['acceptance_contracts.json'].raw));
  contracts.source_api={required_status:C.source_API_status,required_subject_commit:C.source_commit,actual_review:descriptor('compile_source/independent_source_API_review.json'),required_fields:clone(JSON.parse(peerFile.raw))};
  contracts.Root_source_api={accepted_commit:C.Root_commit,actual_review:descriptor('reference/current_Root_source_API_review.json'),required_fields:clone(JSON.parse(root.raw))};
  contracts.source_inventory=descriptor('reference/accepted_source_inventory.json');
  addJSON('acceptance_contracts.json',contracts);
  const dep=rename(JSON.parse(i['dependency_binding.json'].raw));
  dep.source_bytes=C.source.bytes;dep.source_api_review=descriptor('compile_source/independent_source_API_review.json');dep.Root_source_api_review=descriptor('reference/current_Root_source_API_review.json');
  dep.original_source_inventory_sha256=files['reference/accepted_source_inventory.json'].pin.sha256;
  dep.runtime_inventory_sha256=files['compile_source/harness/import_inventory.json'].pin.sha256;
  addJSON('dependency_binding.json',dep);
  C.checkout={count:entries.length,bytes:ix.total_payload_bytes,maximum:ix.maximum_payload_bytes,tree:checkoutTree};
  C.parent_source_files=parentFiles.length;
  return {files,config:C,replacements};
}
