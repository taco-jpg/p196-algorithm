return function(H, SOURCEraw, externalRawByExactRole, mode="check") {
 const S=JSON.parse(SOURCEraw), checks=[], check=(ok,label)=>{checks.push({label,passed:!!ok});if(!ok)throw Error(label);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), F={};
 check(S.schema==="p196.saved-recovery.native-custody.SOURCE.v1","SOURCE-schema");
 check(S.status==="SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_ROOT_AUTHORITY_RUNTIME","SOURCE-only-status");
 check(Array.isArray(S.records)&&S.records.length===S.record_count,"finite-record-count");
 for(const row of S.records){
  check(typeof row.role==="string"&&!Object.prototype.hasOwnProperty.call(F,row.role),"unique-role:"+row.role);
  const raw=row.delivery==="inline"?row.complete_utf8:externalRawByExactRole[row.role];
  check(typeof raw==="string","complete-body:"+row.role);
  check(eq(H.pin(raw),row.identity),"whole-identity:"+row.role);
  F[row.role]=raw;
 }
 check(Object.keys(externalRawByExactRole).sort().join("\n")===S.records.filter(r=>r.delivery==="external").map(r=>r.role).sort().join("\n"),"exact-external-domain");
 check(S.actual.authority===null&&S.actual.acquisition===null&&S.actual.custody_commit===null&&S.actual.Root_DATA===null&&S.actual.Python===null&&S.actual.native===null,"all-current-outcomes-unbound");
 const config=JSON.parse(F["bundle/configuration.json"]);
 check(eq(S.current_operative.saved_target,config.saved_target)&&eq(S.current_operative.consumed_original,config.consumed_original),"fixed-current-targets");
 for(const [name,pin] of Object.entries(S.current_operative.programs))check(eq(H.pin(F["bundle/"+name]),pin),"operative-program:"+name);
 check(eq(S.current_operative.required_cases,{relay:26,saved_custody:14,upload_guard:6}),"current-case-contract");
 check(S.current_operative.blob_posts===0&&S.current_operative.original_producer_requests===0&&S.current_operative.original_LOG_requests===0,"forbidden-original-paths");
 const run=new Function(F["author/check.js"])()(H,F);
 const expected=JSON.parse(F["evidence/exact-source-check.json"]);
 check(eq(run,expected),"exact-current-source-replay");
 const bundle=Object.fromEntries(Object.entries(F).filter(([k])=>k.startsWith("bundle/")).map(([k,v])=>[k.slice(7),v]));
 if(mode==="render"){
  const rendered=new Function(F["controller/render.js"])()(H,bundle,F["controller/Root-controls.template.json"]);
  check(rendered.workflow===F["controller/workflow.yml"],"exact-inert-render");
  return rendered;
 }
 check(mode==="check","finite-reproduction-mode");
 return {schema:"p196.saved-recovery.native-custody.packaged-replay.v1",complete:true,
  source:H.pin(SOURCEraw),records:S.record_count,inline:S.records.filter(r=>r.delivery==="inline").length,
  external:S.records.filter(r=>r.delivery==="external").length,package_conditions:checks.length,package_checks:checks,
  source_conditions:run.conditions,whole_pairs:run.whole_pairs,whole_spans:run.whole_spans,
  rejecting_renderer_models:run.rejecting_renderer_models,qualified_scalar_models:run.qualified_scalar_models,
  exact_source_result:H.pin(F["evidence/exact-source-check.json"]),
  renderer:run.renderer,current_required_cases:run.current_required_cases,
  current_Python:null,current_acquisition:null,current_custody:null,current_Root_DATA:null,current_native:null};
};