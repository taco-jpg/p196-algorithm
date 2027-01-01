function guard38Static(x,H){
 const checks=[];const ck=(name,v)=>checks.push({name,ok:!!v});const eq=H.equal;
 const at=(o,p)=>p.reduce((v,k)=>v[k],o);
 ck("current10/20/17",x.targets.length===10&&x.types.rows.length===20&&x.targets.reduce((s,t)=>s+t.audits.length,0)===17);
 ck("source86723",x.targets.reduce((s,t)=>s+t.source.bytes,0)===86723);
 ck("driver36123",x.targets.reduce((s,t)=>s+t.public_type_audit.source.bytes,0)===36123);
 ck("provider77/47937200",x.graph.providers.length===77&&x.graph.providers.reduce((s,p)=>s+p.object.bytes,0)===47937200);
 ck("sorted980",eq(x.context.excluded_source_ids,[...x.prior.excluded_source_ids,...x.adoption.consumed.map(r=>r.source.git_blob)].sort())&&new Set(x.context.excluded_source_ids).size===980);
 ck("fresh10",x.targets.every(t=>!x.context.excluded_source_ids.includes(t.source.git_blob)));
 ck("currentApproach",x.targets[6].source.git_blob==="513c8c8943781d7268cc0bbcdcc1654d66923aca");
 ck("exactRoot37adoption",x.adoption.comparisons===4294&&x.adoption.findings.length===0&&x.adoption.source_and_type_admissions.length===18);
 ck("originalrecovery1/native0",x.adoption.evidence_recovery_archive_acquisitions===1&&x.adoption.original_native_archive_acquisitions===0);
 for(const k of x.inherited)ck("inherited "+k,eq(x.m[k],x.m37[k]));
 for(const k of x.shared)ck("authority "+k,eq(x.m[k],x.authority[k]));
 for(let i=0;i<10;i++){
  const t=x.targets[i],s=x.subjects[i],br=x.bundle.rows[i];
  ck("full source/driver "+i,eq(H.textPin(s.source),t.source)&&eq(H.textPin(s.driver),t.public_type_audit.source)&&br.full_source===s.source&&br.full_driver===s.driver&&eq(br.driver,t.public_type_audit));
  ck("source/driver peer "+i,eq(at(s.peer,t.source_authority_binding.peer_source_path),t.source)&&s.peer.status===t.source_authority_binding.peer_status&&eq(at(s.peer,t.driver_authority.peer_driver_path),t.public_type_audit.source));
  ck("current API/driver "+i,eq(at(s.api,t.source_authority_binding.api_source_path),t.source)&&at(s.api,t.driver_authority.api_driver_text_path)===s.driver);
  for(const r of x.types.rows.filter(r=>r.source_index===i)){
   const z=at(s.api,r.type_contract_path),d=at(s.api,r.source_declaration_path);
   ck("declaration "+i+"/"+r.type_index,d[r.source_declaration_text_key]===r.complete_source_declaration&&s.source.includes(r.complete_source_declaration));
   ck("source type "+i+"/"+r.type_index,z[r.type_header_key]===r.complete_source_header&&(z.full_type??z.complete_type??z.complete_source_type)===r.complete_source_type&&s.source.slice(r.source_header_start_utf16,r.source_header_end_utf16)===r.complete_source_header);
   ck("full example "+i+"/"+r.type_index,s.driver.slice(r.driver_example_start_utf16,r.driver_example_end_utf16)===r.complete_imported_example&&eq(H.textPin(r.complete_imported_example),r.imported_example_identity));
  }
 }
 for(const n of x.literal)ck("literal "+n,x.controller.includes(x.functions[n]));
 ck("disabled",x.controller.includes('PLAN_STATUS="DISABLED_UNTIL_ROOT_AUTHORITY"')&&x.authority.execution_authorized===false);
 ck("literal type-intake loop",x.validate.includes(x.typeLoop));
 ck("copy-before-source",x.main.indexOf("adopted37=restore_adopted_guard37")<x.main.indexOf("lean=install_runtime"));
 ck("38-only omissions",x.finalizer.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"'));
 ck("new18 full retention",x.finalizer.includes('"adopted_guard37_saved_objects":adopted37')&&x.finalizer.includes("len(rows)==18")&&x.finalizer.includes("==9004424"));
 ck("correct activation temp",x.workflow.includes("original-guard38-ACTIVATE.json")&&x.controller.includes('"original-guard38-ACTIVATE.json"'));
 ck("correct controller temp",x.workflow.includes('original-guard38-controller.py'));
 return {schema:"P196_GUARD38_CHANGED_DATA_AND_LITERAL_GATE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.ok),checks,execution:{native:0,helper:0,observer:0,endpoints:0}};
}