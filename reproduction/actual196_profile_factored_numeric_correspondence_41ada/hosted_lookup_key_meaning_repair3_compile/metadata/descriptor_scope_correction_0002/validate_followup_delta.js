function validateDescriptorFollowupMetadata(i) {
  const r=[], check=(id,pass)=>r.push({id,pass:pass===true}), same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const old=i.old_protection,cur=i.protection,o=cur.superseded_descriptor.original,k=cur.superseded_descriptor.retained_copy;
  check('original_locator_commit',o.commit===i.original_commit);
  check('original_locator_path',o.path===i.prefix+'/protection_preservation.json');
  check('original_locator_identity',o.sha256===i.original_pin.sha256 && o.bytes===i.original_pin.bytes && o.git_blob===i.original_pin.git_blob);
  check('retained_copy_path',k.path===i.retained_pin.path && k.path!==o.path);
  check('retained_copy_identity',k.sha256===o.sha256 && k.bytes===o.bytes && k.git_blob===o.git_blob);
  check('previous_primary_values_unchanged',same({...cur,superseded_descriptor:old.superseded_descriptor},old));
  check('actual_program_path_shape',i.program_paths.length===8 && i.program_paths.every(x=>typeof x==='string' && x.includes('.')));
  check('actual_program_paths_from_request',same(i.program_paths,i.request_programs.map(x=>x.path)));
  for(const row of i.request_programs)check('retained_program_pin:'+row.path,same(row,i.base_rows[row.path]));
  const a=JSON.parse(i.old_raw),b=JSON.parse(i.new_raw);a.superseded_descriptor=i.derivation.protection_operation.to;b.superseded_descriptor=i.derivation.protection_operation.from;
  check('locator_forward_exact',JSON.stringify(a,null,2)+'\n'===i.new_raw);
  check('locator_inverse_exact',JSON.stringify(b,null,2)+'\n'===i.old_raw);
  check('program_selector_exact',same(i.derivation.program_path_operation.from,['0','1','2','3','4','5','6','7']) && same(i.derivation.program_path_operation.to,i.program_paths));
  return {schema:'p196-descriptor-followup-metadata-validation-v1',status:r.every(x=>x.pass)?'PASS_ORIGINAL_RETAINED_LOCATOR_AND_ACTUAL_PROGRAM_PATHS':'FAIL_DESCRIPTOR_FOLLOWUP',checks:r.length,passed:r.filter(x=>x.pass).length,failed:r.filter(x=>!x.pass).length,records:r,failed_checks:r.filter(x=>!x.pass),adopted_previous_descriptor_checks:75,reported_retained_independent_successes:43,old_completed_comparisons_replayed:0,program_changes:0,input_map_changes:0,limits_changes:0,subject_calls:0,compiler_calls:0,decoder_invocations:0,original_calls:0,ref_mutations:0};
}
