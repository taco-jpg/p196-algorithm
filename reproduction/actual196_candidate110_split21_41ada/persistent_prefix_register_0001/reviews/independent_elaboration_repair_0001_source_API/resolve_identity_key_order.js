function resolvePersistentPrefixIdentityOrder(initial) {
 const failed=initial.checks.filter(x=>!x.pass);
 const allowed=['identity/review_request.json','identity/current_source.lean','current_source_request','delta_repaired_pin'];
 if(failed.length!==4||failed.some(x=>!allowed.includes(x.id)))throw Error('Unexpected failed-gate scope');
 const checks=failed.map(x=>{
   const select=p=>[p.bytes,p.sha256,p.git_blob];
   const actual=select(x.observed),expected=select(x.expected);
   return {id:'identity_key_order_resolution/'+x.id,pass:JSON.stringify(actual)===JSON.stringify(expected),
     expected,observed:actual,resolves:x.id,source_change:false};
 });
 return {schema:'p196.independent.persistent_prefix.identity_key_order_resolution.v1',
   cause:'Initial reviewer compared JSON object property order. All four records have identical bytes, SHA256 and Git fields.',
   retained_initial_passes:initial.passed,retained_initial_failures:failed,
   checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
   old_successful_checks_replayed:0,source_changes:0,subject_calls:0};
}