
function deriveGuard(original,cfg,review,H,values) {
  let text=original; const edits=[];
  function edit(oldText,newText) {
    if(oldText===newText)return;
    const parts=text.split(oldText),count=parts.length-1;
    if(count<1)throw Error('Guard edit missing: '+oldText.slice(0,120));
    const offsets=[];let p=0;while((p=text.indexOf(oldText,p))>=0){offsets.push(p);p+=oldText.length;}
    text=parts.join(newText);edits.push({old:oldText,new:newText,count,offsets_before:offsets});
  }
  edit('ProfileCompactClauseCharacterization','ProfileCompactNativeWitness');
  edit('profile_compact_clause_characterization','profile_compact_native_witness');
  edit('3eab3da4ccfdd746316532a96928ccec63b6ae7f52c59b4f73aa37d59ac06195',values.boundarySHA);
  edit('73c8f794710e6fcc1e91699137ac69320aded8e253a28d70d5065b9d9ea6c431',values.sourceInventorySHA);
  edit('c17a682787c4b9e69e403005daf388d9c587ad58fbe79aa76aebd8034baa2e31',review.sha256);
  edit("    if group == 'characterization':\n        need(original['status'] == 'PASS' and\n             acceptance['status'] == 'PASS_PROFILE_SEPARATOR_CHARACTERIZATION_ORIGINAL_FULL_ACCEPTANCE',\n             'Genuine Characterization full acceptance')\n        primary['plan_sha256'] = row['plan_sha256']\n        primary['wrapper_sha256'] = row['wrapper_sha256']",
       "    if group == 'image':\n        need(original['status'] == 'PASS' and\n             acceptance['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE' and\n             original['plan_sha256'] == acceptance['official_plan_sha256'] and\n             original['wrapper_sha256'] == acceptance['wrapper_sha256'],\n             'Genuine Image full acceptance with its original top-level plan and wrapper')");

  const sourceStart=text.indexOf("    need(type(source_inventory) is dict and");
  const sourceEnd=text.indexOf("    source_pins = source_inventory['modules']",sourceStart);
  if(sourceStart<0||sourceEnd<0)throw Error('Guard source-inventory boundary missing');
  edit(text.slice(sourceStart,sourceEnd),
"    need(type(source_inventory) is dict and\n"+
"         source_inventory['schema'] == 'p196-compact-native-witness-accepted-import-inventory-v1' and\n"+
"         source_inventory['status'] == 'SOURCE_ONLY_DERIVED_ACCEPTED_DEPENDENCIES' and\n"+
"         source_inventory['module'] == MODULE and source_inventory['source_sha256'] == plan['source_sha256'] and\n"+
"         type(source_inventory['source_bytes']) is int and source_inventory['source_bytes'] == 4111 and\n"+
"         type(source_inventory['accepted_dependency_modules']) is int and source_inventory['accepted_dependency_modules'] == 90 and\n"+
"         type(source_inventory['prospective_total_module_closure']) is int and source_inventory['prospective_total_module_closure'] == 91 and\n"+
"         source_inventory['direct_imports'] ==\n"+
"         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',\n"+
"          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and\n"+
"         type(source_inventory['modules']) is list and len(source_inventory['modules']) == 90 and\n"+
"         source_inventory['source_compiles'] == source_inventory['import_replays'] == 0 and\n"+
"         source_inventory['numeric_pending_imported'] is False and\n"+
"         source_inventory['certificate_completeness_pending_imported'] is False and\n"+
"         source_inventory['rank_exactness_imported'] is False and\n"+
"         source_inventory['derivation']['compact_accepted_closure'] == 85 and\n"+
"         source_inventory['derivation']['image_accepted_closure'] == 84 and\n"+
"         source_inventory['derivation']['shared_modules'] == 79 and\n"+
"         source_inventory['derivation']['actual_union'] == 90 and\n"+
"         source_inventory['derivation']['all_common_source_object_edges_equal'] is True,\n"+
"         'Exact source-derived accepted Image and Compact graph; no pending dependency')\n");

  edit('BOUND_ACTUAL_CHARACTERIZATION_COMPACT_ACCEPTANCE','BOUND_ACTUAL_IMAGE_COMPACT_ACCEPTANCE');
  edit("{'characterization', 'compact'}","{'image', 'compact'}");
  edit("('characterization', 'compact')","('image', 'compact')");
  const boundaryStart=text.indexOf("    need(boundary['status'] == 'UNCOMPILED'");
  const boundaryEnd=text.indexOf("    need(source_review['status']",boundaryStart);
  edit(text.slice(boundaryStart,boundaryEnd),
"    need(boundary['schema'] == 'p196-compact-native-witness-source-endpoint-plan-v1' and\n"+
"         boundary['status'] == 'UNCOMPILED' and boundary['module'] == MODULE and\n"+
"         boundary['accepted_dependency_modules'] == 90 and boundary['prospective_total_module_closure'] == 91 and\n"+
"         boundary['source_sha256'] == plan['source_sha256'] == contracts['source_sha256'] and\n"+
"         boundary['module_count'] == boundary['endpoint_count'] == 1 and\n"+
"         type(boundary['endpoints']) is list and len(boundary['endpoints']) == 1 and\n"+
"         boundary['endpoints'][0]['name'] == 'original_invariant_has_compact_native_witness' and\n"+
"         boundary['endpoints'][0]['qualified_name'] == plan['endpoints'][0] and\n"+
"         boundary['direct_imports'] == source_inventory['direct_imports'] and\n"+
"         boundary['actual_accepted_proof'] is None,\n"+
"         'Unchanged reviewed mathematical source boundary with its genuine endpoint-object schema')\n");
  const reviewStart=text.indexOf("    need(source_review['status']");
  const reviewEnd=text.indexOf("    need(original['status']",reviewStart);
  edit(text.slice(reviewStart,reviewEnd),values.reviewPredicate);
  edit("'Exact accepted Compact parent inventory and reviewed eighty-six-pair source boundary'",
       "'Exact accepted Compact ancestor inventory and reviewed ninety-pair source boundary'");
  edit("row['source']['sha256'], 'object': row['object']['sha256']","row['source_sha256'], 'object': row['object_sha256']");
  edit('P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileSeparatorCharacterization','P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage');
  edit("'Actual inventory adds only the two already accepted sibling modules'","'Actual inventory is the exact union of both accepted parent closures'");
  edit("         set(rows) - set(original_rows) == {contracts['groups'][group]['module'] for group in ('image', 'compact')} and",
       "         set(original_rows) < set(rows) and len(set(rows) - set(original_rows)) == 6 and\n"+
       "         all(contracts['groups'][group]['module'] in rows for group in ('image', 'compact')) and");
  edit("'Exactly the original eighty-four modules plus both accepted siblings'","'Exactly the original Compact ancestor graph plus the six accepted union additions'");
  edit("plan['protected_paths'] == 1895","plan['protected_paths'] == "+values.protectedCount);
  edit("'The new characterization object must not be supplied as an input'","'The new compact native witness object must not be supplied as an input'");
  edit('PASS_ACTUAL_CHARACTERIZATION_COMPACT_BINDING','PASS_ACTUAL_IMAGE_COMPACT_BINDING');
  edit('== 86','== 90');edit('== 87','== 91');
  edit("'accepted_dependency_modules': 86","'accepted_dependency_modules': 90");
  edit("'complete_target_closure': 87","'complete_target_closure': 91");
  let inverse=text;
  for(const e of [...edits].reverse()){
    let delta=0;const loc=e.offsets_before.map(p=>{const q=p+delta;delta+=e.new.length-e.old.length;return q;});
    for(const p of loc.reverse()){if(inverse.slice(p,p+e.new.length)!==e.new)throw Error('Guard inverse mismatch');inverse=inverse.slice(0,p)+e.old+inverse.slice(p+e.new.length);}
  }
  if(inverse!==original)throw Error('Guard inverse not original');
  return {source:text,derivation:{schema:'p196-exact-literal-source-derivation-v1',parent_commit:cfg.parent_commit,parent_path:cfg.parent_prefix+'/require_actual_dependencies.py',parent_sha256:H(original).sha256,output_sha256:H(text).sha256,output_bytes:H(text).bytes,operation_count:edits.length,replacement_count:edits.reduce((n,e)=>n+e.count,0),edits,forward_exact:true,inverse_exact:true,subject_calls:0}};
}
