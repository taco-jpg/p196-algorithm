
function deriveCore(raw, cfg, review, H) {
  const stringify = x => JSON.stringify(x, null, 2) + '\n';
  const files = {}, derivations = {};
  const oldModule = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactClauseCharacterization';
  const oldQualified = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.CompactCharacterization.direct_rows_canonical_exact_iff_compact_clauses';
  function derive(path, operations) {
    const original = raw[path];
    if (typeof original !== 'string') throw Error('Missing source ' + path);
    let current = original;
    const edits = [];
    for (const [oldText,newText] of operations) {
      if (oldText === newText) continue;
      const pieces = current.split(oldText), count = pieces.length - 1;
      if (count < 1) throw Error('Missing exact edit in ' + path + ': ' + oldText.slice(0,100));
      const before = current, offsets = [];
      let cursor = 0;
      while ((cursor = before.indexOf(oldText,cursor)) !== -1) { offsets.push(cursor); cursor += oldText.length; }
      current = pieces.join(newText);
      edits.push({old:oldText,new:newText,count,offsets_before:offsets});
    }
    let inverse = current;
    for (const e of [...edits].reverse()) {
      let shift=0;
      const offsetsAfter=e.offsets_before.map(p=>{const n=p+shift;shift+=e.new.length-e.old.length;return n;});
      for(const p of offsetsAfter.reverse()){
        if(inverse.slice(p,p+e.new.length)!==e.new)throw Error('Inverse slice mismatch '+path);
        inverse=inverse.slice(0,p)+e.old+inverse.slice(p+e.new.length);
      }
    }
    if (inverse!==original) throw Error('Exact inverse failed '+path);
    files[path]=current;
    derivations[path]={schema:'p196-exact-literal-source-derivation-v1',parent_commit:cfg.parent_commit,parent_path:cfg.parent_prefix+'/'+path,parent_sha256:H(original).sha256,output_sha256:H(current).sha256,output_bytes:H(current).bytes,operation_count:edits.length,replacement_count:edits.reduce((n,e)=>n+e.count,0),edits,forward_exact:true,inverse_exact:true,subject_calls:0};
    return current;
  }
  const rename = [
    ['ProfileCompactClauseCharacterization','ProfileCompactNativeWitness'],
    ['profile_compact_clause_characterization','profile_compact_native_witness'],
    ['profile-compact-clause-characterization','profile-compact-native-witness']
  ];
  const names = path => rename.filter(([from]) => raw[path].includes(from));
  const inv=cfg.inventory, invText=stringify(inv), invSHA=H(invText).sha256;
  files['compile_source/harness/import_inventory.json']=invText;
  const protection={...cfg.protectionWithoutReview};
  const reviewPath=cfg.root+'/'+cfg.snake+'/first_compile/source_api_review.json';
  protection[reviewPath]=review.sha256;
  const contents={...cfg.contentsWithoutReview};
  contents[review.sha256]={kind:'git_blob',repository:cfg.repository,commit:review.commit,path:review.path,blob:review.git_blob,sha256:review.sha256,bytes:review.bytes};
  const destinations=Object.keys(protection).sort().map(path=>{
    const sha256=protection[path],content=contents[sha256];
    if(!content)throw Error('Unresolved protection '+path);
    return {path,sha256,bytes:content.bytes,content_key:sha256};
  });
  const usedContents={};
  for(const r of destinations)usedContents[r.content_key]=contents[r.content_key];
  const protectedCount=destinations.length,payloadCount=Object.keys(usedContents).length;
  const input=JSON.parse(raw['compile_source/harness/execution_inputs.json']);
  Object.assign(input,{schema:'p196-profile-compact-native-witness-execution-inputs-v1',module:cfg.module,source_sha256:cfg.source_sha256,source_bytes:4111,dependency_count:90,complete_closure_count:91,import_inventory_sha256:invSHA,original_parent_protected_union:2788,protected_files:destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
  const inputText=stringify(input),inputSHA=H(inputText).sha256;
  files['compile_source/harness/execution_inputs.json']=inputText;
  const ep=JSON.parse(raw['compile_source/harness/endpoint_plan.json']);
  Object.assign(ep,{schema:'p196-single-new-compact-native-witness-source-endpoints-v1',module:cfg.module,namespace:cfg.namespace,source_sha256:cfg.source_sha256,source_bytes:4111,endpoints:[cfg.endpoint],qualified_endpoints:[cfg.qualified],required_import_count:90,complete_target_closure:91,direct_imports:inv.direct_imports,accepted_dependency_modules:90,prospective_total_module_closure:91,source:'ProfileCompactNativeWitness.lean.txt'});
  files['compile_source/harness/endpoint_plan.json']=stringify(ep);
  derive('compile_source/harness/compile_new_module.py',[
    ...names('compile_source/harness/compile_new_module.py'),
    ['86622e109c67c6138b8aa9d128fa844211e109a1b404b37c67a02cb269df2a2f',inputSHA],
    ['extra["dependency_count"]!=86 or extra["complete_closure_count"]!=87','extra["dependency_count"]!=90 or extra["complete_closure_count"]!=91']
  ]);
  const harnessSHA=H(files['compile_source/harness/compile_new_module.py']).sha256;
  const cc=JSON.parse(raw['compile_source/first_compile_contract.json']);
  Object.assign(cc,{schema:'p196-profile-compact-native-witness-new-compile-contract-v1',source_boundary_commit:cfg.source_commit,source_review_commit:review.commit,source_review_sha256:review.sha256,module:cfg.module,source_sha256:cfg.source_sha256,source_bytes:4111,endpoints:[cfg.qualified],harness_sha256:harnessSHA,execution_inputs_sha256:inputSHA,inventory_sha256:invSHA,endpoint_plan_sha256:H(files['compile_source/harness/endpoint_plan.json']).sha256,dependency_count:90,complete_closure_count:91,protected_paths:protectedCount,original_parent_normalized_protection_union:2788,command:['python3','-B',cfg.snake+'/first_compile/harness/compile_new_module.py',cfg.module,'--group',cfg.group,'--seconds','60','--stack-kib','262144']});
  files['compile_source/first_compile_contract.json']=stringify(cc);
  derive('install_new_source.py',[
    ...names('install_new_source.py'),
    ['c636c8df7125a3b6c018f3f854e33325abaf173d',cfg.source_commit],
    ['f72b8ae3c0c29a7a82c82c1219e162cf9437011f6c3043350ce1bd19fe4e8efb',H(files['compile_source/first_compile_contract.json']).sha256],
    ['c17a682787c4b9e69e403005daf388d9c587ad58fbe79aa76aebd8034baa2e31',review.sha256],
    ["contract['protected_paths']==1895","contract['protected_paths']=="+protectedCount],
    ['dadc8bd33d855d092cffb5c95782ad561b395245c3de299d76d202185b04b604',cfg.source_sha256]
  ]);
  const requirements=JSON.parse(raw['requirements.json']),base=JSON.parse(raw['history/accepted_compact_official/requirements.json']);
  Object.assign(requirements,{schema:'p196-profile-compact-native-witness-exact-input-restoration-v1',source_preparation_commit:cfg.source_commit,execution_inputs_sha256:inputSHA,accepted_dependencies:90,target_closure:91,required_paths:protectedCount,distinct_payloads:payloadCount,required_bytes:destinations.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(usedContents).reduce((n,r)=>n+r.bytes,0),destinations,contents:usedContents,original_parent_requirements_sha256:H(raw['history/accepted_compact_official/requirements.json']).sha256,original_parent_required_paths:base.destinations.length,original_parent_distinct_payloads:Object.keys(base.contents).length,parent_protection_union_paths:2788,new_runtime_destination:cfg.root+'/'+cfg.snake+'/first_compile/hosted_runtime'});
  files['requirements.json']=stringify(requirements);
  derive('restore_inputs.py',[
    ...names('restore_inputs.py'),
    ['68d4789062f41a19400698cc99dc68e9027c4063e1443e2ad061a4136af47f78',H(files['requirements.json']).sha256],
    ["int('1895')","int('"+protectedCount+"')"],
    ["int('1185')","int('"+payloadCount+"')"],
    ["'source_object_import_pairs': 86","'source_object_import_pairs': 90"],
    ["requirements['accepted_dependencies'] == 86 and requirements['target_closure'] == 87","requirements['accepted_dependencies'] == 90 and requirements['target_closure'] == 91"]
  ]);
  derive('print_retained_diagnostics.py',names('print_retained_diagnostics.py'));
  derive('workflow.yml.draft',names('workflow.yml.draft'));
  return {files,derivations,protection,protectedCount,payloadCount,inputSHA,inventorySHA:invSHA,harnessSHA,requirementsSHA:H(files['requirements.json']).sha256,source_API_review:review};
}
