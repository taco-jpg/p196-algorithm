function validateDependencyPrimaryFields(reports, expected, runtime) {
 const checks=[]; const need=(ok,name)=>{if(!ok)throw Error(name);checks.push(name);};
 for(const key of ['z','route','cutoff']) {
  const p=reports[key], e=expected[key], m=p.modules[0];
  for(const [field,value] of Object.entries({status:'PASS',incomplete_modules:0,module_count:1,fresh_kernel_replays:1,fresh_endpoint_audits:e.audits,accepted_dependency_modules:e.parents,logical_module_count:e.parents+1,accepted_dependency_compiles:0,accepted_dependency_replays:0,source_recompiles_during_official_gate:0,compiler_sha256:runtime.compiler_sha256,checker_sha256:runtime.checker_sha256,helper_sha256:runtime.fixed_helper_sha256})) need(p[field]===value,key+':report:'+field);
  need(p.modules.length===1,key+':single module');
  for(const [field,value] of Object.entries({module:e.module,source_sha256:e.source,object_sha256:e.object,closure_modules:e.parents+1,source_recompiles_during_official_gate:0,old_import_replays:0})) need(m[field]===value,key+':module:'+field);
  need(m.endpoints.length===e.audits,key+':ordered endpoint count');
  if(key==='cutoff') {
   need(m.first_successful_official_replay===true,'cutoff:first successful official replay');
   need(Number.isInteger(m.prior_interrupted_official_attempts)&&m.prior_interrupted_official_attempts===1,'cutoff:one original interrupted attempt');
   need(!Object.prototype.hasOwnProperty.call(m,'first_official_replay'),'cutoff:historical schema not relabelled');
   need(p.original_interrupted_attempt_classification==='UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED','cutoff:unknown classification unchanged');
   need(p.original_interrupted_receipt_relabelled===false,'cutoff:receipt not relabelled');
   need(Object.keys(p.original_interruption_inputs).length===16,'cutoff:all16 original interrupted inputs');
  } else need(m.first_official_replay===true,key+':original first official replay');
 }
 return {status:'PASS_RETAINED_DEPENDENCY_PRIMARY_FIELD_CHECK',checks,check_count:checks.length,method:'Independent retained JSON comparisons only; no Python scope or proof execution',source_scope_calls:0,proof_calls:0};
}
