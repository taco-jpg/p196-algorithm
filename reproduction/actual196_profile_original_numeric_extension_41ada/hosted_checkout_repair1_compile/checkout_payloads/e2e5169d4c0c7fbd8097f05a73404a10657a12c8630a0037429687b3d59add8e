
function deriveCoordinator(original,cfg,H,values) {
  let current=original;const edits=[];
  function edit(a,b){if(a===b)return;const parts=current.split(a),count=parts.length-1;if(count<1)throw Error('Coordinator edit missing '+a);const offsets=[];let p=0;while((p=current.indexOf(a,p))>=0){offsets.push(p);p+=a.length;}current=parts.join(b);edits.push({old:a,new:b,count,offsets_before:offsets});}
  edit('ProfileCompactClauseCharacterization','ProfileCompactNativeWitness');
  edit('profile_compact_clause_characterization','profile_compact_native_witness');
  edit('profile-compact-clause-characterization','profile-compact-native-witness');
  edit('Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.CompactCharacterization.direct_rows_canonical_exact_iff_compact_clauses',cfg.qualified);
  edit('P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileSeparatorCharacterization','P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage');
  edit('0426a17e4629adf9901c13a6c3c23fda4def1b94f3d0f8107792fa71dbad03df',values.planSHA);
  edit("int('1895')","int('"+values.protectedCount+"')");
  edit('== 86','== 90');edit('== 87','== 91');
  edit("'accepted_dependencies': 86","'accepted_dependencies': 90");
  edit("'Actual 86-import inventory'","'Actual 90-import inventory'");
  edit("len(parent_inventory['files']) == 19","len(parent_inventory['files']) == 20");
  edit("'Original nineteen reviewed source-preparation files'","'Original twenty reviewed source-preparation files'");
  edit("plan['source_sha256'], 2761","plan['source_sha256'], 4111");
  edit('PASS_ACTUAL_CHARACTERIZATION_COMPACT_BINDING','PASS_ACTUAL_IMAGE_COMPACT_BINDING');
  let inverse=current;
  for(const e of [...edits].reverse()){
    let shift=0;const offsets=e.offsets_before.map(p=>{const out=p+shift;shift+=e.new.length-e.old.length;return out;});
    for(const p of offsets.reverse()){if(inverse.slice(p,p+e.new.length)!==e.new)throw Error('Coordinator inverse');inverse=inverse.slice(0,p)+e.old+inverse.slice(p+e.new.length);}
  }
  if(inverse!==original)throw Error('Coordinator full inverse');
  return {source:current,derivation:{schema:'p196-exact-literal-source-derivation-v1',parent_commit:cfg.parent_commit,parent_path:cfg.parent_prefix+'/run_first_compile.py',parent_sha256:H(original).sha256,output_sha256:H(current).sha256,output_bytes:H(current).bytes,operation_count:edits.length,replacement_count:edits.reduce((n,e)=>n+e.count,0),edits,forward_exact:true,inverse_exact:true,subject_calls:0}};
}
