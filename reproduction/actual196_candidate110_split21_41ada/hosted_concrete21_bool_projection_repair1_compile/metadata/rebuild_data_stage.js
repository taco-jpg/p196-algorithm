function buildConcrete21Repair1Data(C,O,I,oldFiles,H,T,supportLoss) {
  const raw={}, files={}, json=v=>JSON.stringify(v,null,2)+'\n';
  const pin=s=>H.pinText(s), clone=v=>JSON.parse(JSON.stringify(v));
  const put=(path,s)=>{raw[path]=s;files[path]={path,mode:'100644',...pin(s)};return files[path];};
  const alias=(path,p)=>{files[path]={path,mode:'100644',bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};};
  for(const [p,d] of Object.entries(oldFiles)) alias('history/accepted_parent_packet/'+p,d);
  for(const p of ['accepted_imports.json','compile_source/harness/import_inventory.json',
    'download_bootstrap_artifacts.py','restore_runtime_portable.py','official/replay_owned_module.py',
    'reference/accepted_Mixed/Root_FULL.json','reference/accepted_Mixed/compile_receipt.json',
    'reference/accepted_Mixed/compiled_only_report.json','reference/accepted_Mixed/import_inventory.json',
    'reference/accepted_Mixed/requirements.json','reference/accepted_Mixed/independent_operations_review.json',
    'reference/accepted_Mixed/independent_decoder_review.json','reference/accepted_Mixed/root_operations_adoption.json']) {
      alias(p,oldFiles[p]); if(O[p]!==undefined)raw[p]=O[p];
  }
  const inputPaths={
    source:'compile_source/Candidate110Concrete21Checkpoint.lean.txt',
    source_API:'compile_source/independent_source_API_review.json',
    current_Root_API:'reference/current_source_Root_API_adoption.json',
    donor_operations_review:'reference/accepted_Concrete21/independent_operations_review.json',
    donor_decoder_review:'reference/accepted_Concrete21/independent_decoder_review.json',
    donor_Root_adoption:'reference/accepted_Concrete21/root_operations_adoption.json',
    failure:'reference/prior_failed_compile/verification.json',
    receipt:'reference/prior_failed_compile/receipt.json',
    log:'reference/prior_failed_compile/compiler.log',
    source_delta:'reference/material_source_repair.json',
    source_request:'reference/current_source_request.json',
    library:'reference/pinned_Lean4_19_Bool.lean'};
  for(const [k,p] of Object.entries(inputPaths))put(p,I[k].raw);
  put('reference/prior_failed_compile/source.lean',O['compile_source/Candidate110Concrete21Checkpoint.lean.txt']);
  put('metadata/rebuild_configuration.json',json(C));
  put('history/unpublished_draft_support_loss.json',supportLoss);
  const target=pin(I.source.raw);
  const projection=JSON.parse(O['accepted_dependency_projection.json']);projection.source=target;
  put('accepted_dependency_projection.json',json(projection));
  const endpoint=JSON.parse(O['compile_source/harness/endpoint_plan.json']);endpoint.source=target;
  put('compile_source/harness/endpoint_plan.json',json(endpoint));
  const oldEvidence=JSON.parse(O['metadata/current_restoration_evidence.json']);
  const historic=oldEvidence.evidence.map(x=>({...x,package_path:'history/accepted_parent_packet/'+x.package_path}));
  const current=oldEvidence.evidence.map(x=>({package_path:x.package_path,
    destination:x.destination.replace(C.old_runtime,C.runtime),
    bytes:files[x.package_path].bytes,sha256:files[x.package_path].sha256,git_blob:files[x.package_path].git_blob}));
  for(const [p,d] of [
    ['reference/current_source_Root_API_adoption.json','source_Root_API_review.json'],
    ['reference/prior_failed_compile/verification.json','prior_failure/verification.json'],
    ['reference/prior_failed_compile/receipt.json','prior_failure/receipt.json'],
    ['reference/prior_failed_compile/compiler.log','prior_failure/compiler.log'],
    ['reference/material_source_repair.json','material_source_repair.json']]) {
      current.push({package_path:p,destination:C.runtime+'/'+d,
        bytes:files[p].bytes,sha256:files[p].sha256,git_blob:files[p].git_blob});
  }
  const requirements=JSON.parse(O['requirements.json']);
  requirements.schema='p196-candidate110-concrete21-bool-repair1-restoration-requirements-v1';
  requirements.compile_preparation_commit=C.source_commit;
  requirements.new_runtime_destination=C.workspace+'/'+C.runtime+'/hosted_runtime';
  requirements.source_api_review_sha256=I.source_API.sha256;
  requirements.source_Root_API_adoption_sha256=I.current_Root_API.sha256;
  for(const e of current) {
    requirements.destinations.push({path:C.workspace+'/'+e.destination,sha256:e.sha256,bytes:e.bytes,content_key:e.sha256});
    if(!requirements.contents[e.sha256]) requirements.contents[e.sha256]={
      destination:e.destination,bytes:e.bytes,sha256:e.sha256,kind:'git_blob',
      blob:e.git_blob,repository:C.repository,origin:'EXACT_CURRENT_CHECKOUT_METADATA'};
  }
  requirements.required_paths=requirements.destinations.length;
  requirements.distinct_payloads=Object.keys(requirements.contents).length;
  requirements.required_bytes=requirements.destinations.reduce((s,r)=>s+r.bytes,0);
  requirements.unique_bytes=Object.values(requirements.contents).reduce((s,r)=>s+r.bytes,0);
  requirements.original_protected_paths_preserved=51;
  requirements.original_payload_locators_preserved=51;
  requirements.new_current_evidence_paths=current.length;
  put('requirements.json',json(requirements));
  const fixture=JSON.parse(O['compile_source/harness/execution_inputs.json']);
  fixture.source_sha256=target.sha256;fixture.source_bytes=target.bytes;
  fixture.requirements_sha256=files['requirements.json'].sha256;
  fixture.protected_files=requirements.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
  put('compile_source/harness/execution_inputs.json',json(fixture));
  const entries=Object.values(requirements.contents).filter(x=>x.kind==='git_blob')
    .map(x=>({bytes:x.bytes,git_blob:x.blob,sha256:x.sha256})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  const checkout=T(entries.map(x=>({path:x.sha256,mode:'100644',git_blob:x.git_blob})),H).tree;
  const index=JSON.parse(O['checkout_payload_index.json']);
  index.origin_requirements={path:'requirements.json',...pin(raw['requirements.json'])};
  index.git_tree=checkout;index.entry_count=entries.length;
  index.total_payload_bytes=entries.reduce((s,x)=>s+x.bytes,0);
  index.maximum_payload_bytes=Math.max(...entries.map(x=>x.bytes));index.entries=entries;
  put('checkout_payload_index.json',json(index));
  const transport=JSON.parse(O['checkout_transport_contract.json']);
  Object.assign(transport,{requirements_sha256:files['requirements.json'].sha256,
    index_sha256:files['checkout_payload_index.json'].sha256,index_bytes:files['checkout_payload_index.json'].bytes,
    git_tree:checkout,payload_count:entries.length,total_payload_bytes:index.total_payload_bytes,
    maximum_payload_bytes:index.maximum_payload_bytes});
  put('checkout_transport_contract.json',json(transport));
  for(const p of entries)alias('checkout_payloads/'+p.sha256,p);
  const evidence={schema:'p196-concrete21-repair1-current-restoration-evidence-v1',
    runtime_destinations:clone(oldEvidence.runtime_destinations),evidence:[...historic,...current],
    protected_paths:requirements.required_paths,distinct_payloads:requirements.distinct_payloads,
    original_paths:51,original_locators:51,new_current_evidence_paths:current.length,source_only:true};
  put('metadata/current_restoration_evidence.json',json(evidence));
  const sourceFiles=[
    ['Candidate110Concrete21Checkpoint.lean',I.source.raw],
    ['failed_source.lean',O['compile_source/Candidate110Concrete21Checkpoint.lean.txt']],
    ['exact_repair.json',I.source_delta.raw],['genuine_failure_verification.json',I.failure.raw],
    ['review_request.json',I.source_request.raw]];
  for(const [p,s] of sourceFiles)put('reference/current_source_preparation/'+p,s);
  put('history/parent_source_inventory.json',json({
    schema:'p196-selected-published-source-input-inventory-v1',commit:C.source_commit,prefix:C.source_prefix,
    selection_scope:'All five exact current material-repair source-preparation bodies; failed source and original failure are retained.',
    files:sourceFiles.map(([path,s])=>({path,...pin(s)})),selected_paths:5,
    complete_current_source_preparation_preserved:true,source_only:true}));
  const counts={imports:19,closure:20,protected_paths:requirements.required_paths,
    distinct_payloads:requirements.distinct_payloads,compile_protections:requirements.required_paths+1,
    official_protections:requirements.required_paths+23,checkout_payloads:entries.length,
    checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes};
  put('metadata/current_counts.json',json(counts));
  return {raw,files,counts,evidence,requirements,fixture,index,transport,target,inputPaths};
}
return buildConcrete21Repair1Data;
