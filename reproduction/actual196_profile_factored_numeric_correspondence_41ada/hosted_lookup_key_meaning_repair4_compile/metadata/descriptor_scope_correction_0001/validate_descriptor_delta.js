function validateDescriptorMetadataDelta(i) {
  const r=[], check=(id,pass)=>r.push({id,pass:pass===true}), same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>a.sha256===b.sha256 && a.bytes===b.bytes && a.git_blob===b.git_blob;
  const p=i.protection,n=i.named,c=i.material,q=i.request,rows=i.rows;
  check('current_requirements_descriptor',pin(p.current_requirements,rows['requirements.json']) && p.current_requirements.path==='requirements.json');
  check('current_execution_inputs_descriptor',pin(p.current_execution_inputs,rows['compile_source/harness/execution_inputs.json']) && p.current_execution_inputs.path==='compile_source/harness/execution_inputs.json');
  check('current_requirements_matches_material_contract',p.current_requirements.sha256===c.current_requirements_sha256);
  check('current_execution_inputs_matches_material_contract',p.current_execution_inputs.sha256===c.current_execution_inputs_sha256);
  check('previous_operations_scope',p.previous_operations===c.previous_operations_commit);
  check('previous_requirements_descriptor',pin(p.previous_requirements,rows[c.previous_operations_requirements.path]));
  check('previous_execution_inputs_descriptor',pin(p.previous_execution_inputs,rows[c.previous_operations_inputs.path]));
  check('previous_counts',p.original_destination_count===c.previous_protected_paths && p.original_content_locator_count===c.previous_payload_locators && p.original_destination_count===2398 && p.original_content_locator_count===1422);
  check('current_counts',p.current_destination_count===c.protected_paths && p.current_content_locator_count===c.payload_locators && p.expected_compile_protection_count===c.prospective_compile_protections);
  check('request_counts',p.current_destination_count===q.required_review_fields.protected_paths && p.current_content_locator_count===q.required_review_fields.distinct_payloads && p.expected_compile_protection_count===2421);
  check('target_source_current',pin(p.target_source_added_only_by_new_installation,c.source) && p.target_source_added_only_by_new_installation.sha256===q.required_review_fields.source_sha256 && p.target_source_added_only_by_new_installation.bytes===22937);
  check('target_destination_unchanged',p.target_source_added_only_by_new_installation.path===i.old_protection.target_source_added_only_by_new_installation.path);
  check('current_scope_explicit',p.current_metadata_scope==='CURRENT_REPAIR2_INPUTS_AND_TARGET_SOURCE' && p.current_operations_package===i.prefix);
  check('source_contract_pin',pin(p.material_source_repair_contract,rows['material_source_repair_contract.json']));
  check('exact_alias_count',p.appended_evidence_aliases.length===c.added_protections.length && c.added_protections.length===22);
  for(let k=0;k<c.added_protections.length;k++) {
    const a=p.appended_evidence_aliases[k],b=c.added_protections[k];
    check('alias_destination:'+k,a.destination===b.destination);
    check('alias_current_source_descriptor:'+k,a.package.path===b.package.path && pin(a.package,rows[b.package.path]) && a.package.sha256===b.package.sha256 && a.package.bytes===b.package.bytes && a.package.git_blob===b.origin.blob);
  }
  check('unchanged_target_object_exclusion',p.target_object_in_inputs===false);
  for(const key of ['original_rows_retained_without_replacement','original_content_locators_retained_without_replacement','original_three_runtime_artifacts_unchanged','original_runtime_descriptor_unchanged','no_accepted_import_recompilation','no_original_reacquisition']) check('retained_preservation_claim:'+key,p[key]===i.old_protection[key]);
  check('current_named_coordinator_identity',n.source_sha256===rows['run_first_compile.py'].sha256 && n.source_sha256===q.actual_named_dispatch_digests.coordinator_sha256);
  check('named_fields_unchanged',same(n.fields,i.old_named.fields) && same(n.fields,q.actual_named_dispatch_digest_fields) && n.field_count===21);
  check('named_span_unchanged',n.source_span_sha256===i.old_named.source_span_sha256);
  check('named_metadata_one_value_delta',same({...n,source_sha256:i.old_named.source_sha256},i.old_named));
  check('all_current_counts_explicit',p.current_destination_count===2420 && p.current_content_locator_count===1444 && p.expected_compile_protection_count===2421);
  for(const change of i.derivation.changes) {
    const before=JSON.parse(i.old_raw[change.path]),after=JSON.parse(i.new_raw[change.path]),f={...before},b={...after};
    for(const op of change.operations){if(op.new_present)f[op.key]=op.new_value;else delete f[op.key];}
    for(const op of [...change.operations].reverse()){if(op.old_present)b[op.key]=op.old_value;else delete b[op.key];}
    const order=(obj,keys)=>Object.fromEntries(keys.map(k=>[k,obj[k]]));
    check('forward_exact:'+change.path,JSON.stringify(order(f,change.output_key_order),null,2)+'\n'===i.new_raw[change.path]);
    check('inverse_exact:'+change.path,JSON.stringify(order(b,change.input_key_order),null,2)+'\n'===i.old_raw[change.path]);
  }
  return {schema:'p196-two-current-descriptor-metadata-validation-v1',status:r.every(x=>x.pass)?'PASS_TWO_CURRENT_METADATA_DESCRIPTORS':'FAIL_TWO_CURRENT_METADATA_DESCRIPTORS',checks:r.length,passed:r.filter(x=>x.pass).length,failed:r.filter(x=>!x.pass).length,records:r,failed_checks:r.filter(x=>!x.pass),validation_scope:'New descriptor values and reversible metadata edits only; no source, input-map, old-validator or independent-review replay.',adopted_author_checks:9539,reported_retained_independent_derivative_checks:5951,reported_retained_independent_map_checks:7692,reported_retained_independent_selector_corrections:22,program_changes:0,input_map_changes:0,limits_changes:0,subject_calls:0,compiler_calls:0,decoder_invocations:0,original_calls:0,old_validator_replays:0,ref_mutations:0};
}
