return function finishTwoSampleFactsMetadataSelectors(current,initial){
 const p=JSON.parse(current['plan.json']),i=JSON.parse(current['compile_source/harness/import_inventory.json']);
 const expected=['harness_sha256','compile_contract_sha256','installer_sha256','restorer_sha256'].map(k=>[k]);
 p.compile_source_files.forEach((r,n)=>{if(r.path==='first_compile_contract.json'||r.path==='harness/compile_new_module.py')expected.push(['compile_source_files',String(n),'sha256']);});
 const observed=initial.plan_field_delta.map(r=>r.path).sort(),expectedSorted=expected.sort();
 const pairs=Number((current['restore_inputs.py'].match(/'source_object_import_pairs': ([0-9]+)/)||[])[1]);
 return {schema:'p196-sample-facts-two-metadata-selector-continuation-v1',adopted_prior_passes:51,replayed_prior_successes:0,records:[
  {id:'plan_only_affected_fields_correct_relative_paths',pass:JSON.stringify(observed)===JSON.stringify(expectedSorted),observed,expected:expectedSorted},
  {id:'resolved_restoration_receipt_pairs_actual_inventory_key',pass:pairs===i.accepted_dependency_modules,observed:pairs,expected:i.accepted_dependency_modules}
 ],source_changes:0,subject_calls:0,old_validator_calls:0};
};