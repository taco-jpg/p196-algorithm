return function inspectSampleFactsCorrectionDelta(o,pinText){
 const records=[],j=(f,p)=>JSON.parse(f[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,a,b)=>records.push({id,pass:eq(a,b),observed:a,expected:b});
 const a=o.original,b=o.current,pa=j(a,'plan.json'),pb=j(b,'plan.json'),inv=j(b,'compile_source/harness/import_inventory.json'),imports=j(b,'accepted_imports.json');
 const difference=(x,y,path=[])=>{
  if(eq(x,y))return [];
  if(x&&y&&typeof x==='object'&&typeof y==='object'&&Array.isArray(x)===Array.isArray(y)){
   return [...new Set([...Object.keys(x),...Object.keys(y)])].flatMap(k=>difference(x[k],y[k],[...path,k]));
  }
  return [{path,before:x===undefined?null:x,after:y===undefined?null:y}];
 };
 const planDelta=difference(pa,pb),contractDelta=difference(j(a,'compile_source/first_compile_contract.json'),j(b,'compile_source/first_compile_contract.json'));
 const expectedPlanKeys=['harness_sha256','compile_contract_sha256','installer_sha256','restorer_sha256'].map(k=>[k]);
 for(let i=0;i<pb.compile_source_files.length;i++){
  const p=pb.compile_source_files[i].path;
  if(p==='compile_source/first_compile_contract.json'||p==='compile_source/harness/compile_new_module.py')expectedPlanKeys.push(['compile_source_files',String(i),'sha256']);
 }
 ck('plan_only_affected_fields',planDelta.map(x=>x.path).sort(),expectedPlanKeys.sort());
 ck('contract_only_harness_digest',contractDelta.map(x=>x.path),[['harness_sha256']]);
 const coord=b['run_first_compile.py'],h=b['compile_source/harness/compile_new_module.py'],rest=b['restore_inputs.py'];
 const status=coord.match(/plan\['status'\] == '([^']+)'/);
 ck('resolved_plan_status',status&&status[1],pb.status);
 const direct=coord.match(/need\(direct == inventory\['direct_p196_imports'\] ==\s*(\[[^\]]*\])/);
 const actualDirect=direct?JSON.parse(direct[1]):null;
 ck('resolved_direct_import_inventory',actualDirect,inv.direct_p196_imports);
 ck('resolved_direct_import_source',actualDirect,b['compile_source/NativeSampleFactsCertificate.lean.txt'].split('\n').filter(s=>s.startsWith('import P196.')).map(s=>s.slice(7).trim()));
 ck('resolved_compiler_rows',Number((h.match(/len\(rows\)!=([0-9]+)/)||[])[1]),imports.protected_files.length);
 ck('resolved_compiler_distinct_paths',Number((h.match(/len\(\{row\["path"\] for row in rows\}\)!=([0-9]+)/)||[])[1]),new Set(imports.protected_files.map(r=>r.path)).size);
 ck('resolved_restoration_receipt_pairs',Number((rest.match(/'source_object_import_pairs': ([0-9]+)/)||[])[1]),inv.accepted_import_module_count);
 for(const [key,path] of Object.entries({harness_sha256:'compile_source/harness/compile_new_module.py',compile_contract_sha256:'compile_source/first_compile_contract.json',installer_sha256:'install_new_source.py',restorer_sha256:'restore_inputs.py'}))ck('current_plan_digest:'+key,pb[key],pinText(b[path]).sha256);
 ck('installer_current_contract',b['install_new_source.py'].includes(pinText(b['compile_source/first_compile_contract.json']).sha256),true);
 const protectedUntouched=['compile_source/NativeSampleFactsCertificate.lean.txt','compile_source/independent_source_API_review.json','reference/native_sample_unit_full_acceptance.json','compile_source/harness/import_inventory.json','compile_source/harness/endpoint_plan.json','compile_source/harness/execution_inputs.json','accepted_imports.json','requirements.json','restoration_additions.json','checkout_payload_index.json','checkout_transport_contract.json','expected_official_protection_shape.json','require_actual_dependencies.py','official/run_same_object.py','official/replay_owned_module.py','owned_decoder/decode_owned_original.js','owned_decoder/binding_contract.json','print_retained_diagnostics.py','stdout_export_contract.json','scope_and_acceptance_contract.json','original_intake_contract.json','stdout_budget.json'];
 for(const p of protectedUntouched)ck('unchanged_exact_bytes:'+p,pinText(b[p]),pinText(a[p]));
 const oldDisp=j(a,'activation_dispatch_contract.json'),newDisp=j(b,'activation_dispatch_contract.json'),allowed=['plan_sha256','coordinator_sha256','restorer_sha256','installer_sha256','harness_sha256','compile_contract_sha256'];
 ck('dispatch_only_six_changed_digests',difference(oldDisp,newDisp).map(x=>x.path).sort(),allowed.map(k=>['digest_bindings',k]).sort());
 ck('dispatch27keys_retained',Object.keys(newDisp.digest_bindings),Object.keys(oldDisp.digest_bindings));
 ck('dispatch_manifest_self_hash_null',newDisp.digest_bindings.source_manifest_sha256,null);
 const beforeDer=j(a,'metadata/sample_facts_program_derivations.json'),afterDer=j(b,'metadata/sample_facts_program_derivations.json');
 ck('retained_ten_programs',afterDer.derivations.map(r=>r.path),beforeDer.derivations.map(r=>r.path));
 ck('cumulative153plus9operations',afterDer.derivations.reduce((n,r)=>n+r.operations,0),162);
 ck('new_operations_only_nine',o.stage1_operations.length,9);
 ck('five_changed_programs_only',new Set(o.stage1_operations.map(x=>x.path)).size,5);
 const beforeCov=j(a,'metadata/sample_facts_consumer_path_coverage.json'),afterCov=j(b,'metadata/sample_facts_consumer_path_coverage.json');
 ck('source_manifest_self_binding_retained',afterCov.source_manifest_self_binding,beforeCov.source_manifest_self_binding);
 ck('external_source_aliases_retained',afterCov.external_parent_source_consumers,beforeCov.external_parent_source_consumers);
 for(const group of ['literal_consumers','descriptor_consumers','compile_source_consumers']){
  for(let i=0;i<afterCov[group].length;i++){
   const x=beforeCov[group][i],y=afterCov[group][i];
   if(x.identity&&y.identity&&x.identity.sha256!==y.identity.sha256)ck('changed_coverage_identity:'+group+':'+i,y.identity,{...x.identity,...pinText(b[y.path])});
  }
 }
 return {schema:'p196-sample-facts-new-current-correction-comparisons-v1',parent:o.parent,method:'New correction-data comparisons only; original successful source checks and old validators were not replayed.',records,passed:records.filter(r=>r.pass).length,failed:records.filter(r=>!r.pass).length,plan_field_delta:planDelta,contract_field_delta:contractDelta,subject_calls:0,old_validator_calls:0,compiler_calls:0,decoder_calls:0,original_intake_calls:0,ref_mutations:0};
};