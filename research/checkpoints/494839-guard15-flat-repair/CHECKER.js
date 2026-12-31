function checkMeasuredFlat(input,H){
 const {api,oldApi,closure,inverse,cache,batch,stdout,receipt}=input;
 const checks=[];const check=(name,ok)=>checks.push({name,pass:!!ok});
 const pin=(name,raw,p)=>check(name,H.equal(H.textPin(raw),p));
 const eq=(name,a,b)=>check(name,H.equal(a,b));
 const before=inverse.before_source,after=inverse.after_source;
 pin("original.whole",before,inverse.original);pin("successor.whole",after,inverse.successor);
 check("inverse.regions",inverse.spans.length===8);
 let forward="",reverse="",oldAt=0,newAt=0;
 for(let i=0;i<inverse.spans.length;i++){
  const s=inverse.spans[i];check("span."+i+".old_order",oldAt<=s.before_start_utf16);
  check("span."+i+".new_order",newAt<=s.after_start_utf16);
  check("span."+i+".old_slice",before.slice(s.before_start_utf16,s.before_end_utf16)===s.before);
  check("span."+i+".new_slice",after.slice(s.after_start_utf16,s.after_end_utf16)===s.after);
  forward+=before.slice(oldAt,s.before_start_utf16)+s.after;
  reverse+=after.slice(newAt,s.after_start_utf16)+s.before;
  oldAt=s.before_end_utf16;newAt=s.after_end_utf16;
 }
 forward+=before.slice(oldAt);reverse+=after.slice(newAt);
 check("inverse.forward_whole",forward===after);check("inverse.reverse_whole",reverse===before);
 const od=oldApi.subjects[0].own_declarations,nd=api.subjects[0].own_declarations;
 check("declarations.count",od.length===24&&nd.length===24);
 const changed=[];
 for(let i=0;i<od.length;i++){
  const o=od[i],n=nd[i];eq("own."+i+".name",o.name,n.name);
  check("own."+i+".header_unchanged",o.full_header===n.full_header);
  check("own."+i+".full_type_unchanged",o.full_type===n.full_type);
  check("own."+i+".slice",after.slice(n.source_start_utf16,n.source_end_utf16)===n.full_declaration);
  pin("own."+i+".header_pin",n.full_header,n.header_identity);
  pin("own."+i+".declaration_pin",n.full_declaration,n.declaration_identity);
  if(o.full_declaration!==n.full_declaration)changed.push(n.name);
 }
 eq("changed.six_names",changed,api.measured_repair.changed_declarations);
 check("changed.other_bodies",od.length-changed.length===18);
 let p0=0,p1=0;
 for(let i=0;i<inverse.spans.length;i++){const s=inverse.spans[i];
  check("literal.unchanged_interval."+i,before.slice(p0,s.before_start_utf16)===after.slice(p1,s.after_start_utf16));
  p0=s.before_end_utf16;p1=s.after_end_utf16;
 }
 check("literal.unchanged_tail",before.slice(p0)===after.slice(p1));
 check("options_unchanged",JSON.stringify(before.match(/^set_option .+$/gm))===JSON.stringify(after.match(/^set_option .+$/gm)));
 check("imports_unchanged",JSON.stringify(before.match(/^import .+$/gm))===JSON.stringify(after.match(/^import .+$/gm)));
 check("audits_literal_unchanged",before.slice(before.indexOf("#print axioms"))===after.slice(after.indexOf("#print axioms")));
 check("no_unchecked_proof",!/\b(sorry|admit|native_decide)\b/.test(after));
 for(let j=0;j<api.subjects.length;j++){
  const s=api.subjects[j],o=oldApi.subjects[j];
  pin("subject."+j+".source_pin",s.source_text,s.source);
  check("subject."+j+".driver_literal",s.driver_text===o.driver_text);
  pin("subject."+j+".driver_pin",s.driver_text,s.driver);
  eq("subject."+j+".audit_names",s.ordered_audits,o.ordered_audits);
  check("subject."+j+".public_count",s.public_declarations.length===s.public_type_count);
  s.public_declarations.forEach((d,i)=>{
   check("subject."+j+".type."+i,d.full_type===o.public_declarations[i].full_type);
   check("subject."+j+".qualified."+i,d.qualified_name===o.public_declarations[i].qualified_name);
  });
 }
 check("adapter.literal",api.subjects[1].source_text===oldApi.subjects[1].source_text);
 check("api.total_types",api.subjects.reduce((s,x)=>s+x.public_type_count,0)===23);
 check("api.total_audits",api.subjects.reduce((s,x)=>s+x.ordered_audits.length,0)===19);
 check("api.total_bytes",api.subjects.reduce((s,x)=>s+x.source.bytes,0)===23626);
 check("closure.count",closure.modules.length===39);
 for(const m of closure.modules){
  pin("module."+m.module+".source",m.source_text,m.source);
  const imports=[...m.source_text.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  eq("module."+m.module+".imports",imports,m.imports);
  if(!api.subjects.some(s=>s.module===m.module)){
   const r=cache.restored_rows.find(r=>r.module===m.module);
   check("provider."+m.module+".exists",!!r);
   if(r){eq("provider."+m.module+".source",m.source,r.source);eq("provider."+m.module+".object",m.object,r.object);}
  }
 }
 for(let i=0;i<api.direct_defining_contracts.length;i++){
  const d=api.direct_defining_contracts[i],m=closure.modules.find(x=>x.module===d.module);
  check("contract."+i+".module",!!m);if(!m)continue;
  eq("contract."+i+".source",d.source,m.source);
  check("contract."+i+".slice",m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  pin("contract."+i+".header",d.full_header,d.header_identity);
  pin("contract."+i+".whole",d.full_declaration,d.declaration_identity);
 }
 eq("contracts.literal_reuse",api.direct_defining_contracts,oldApi.direct_defining_contracts);
 check("receipt.rejected",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.adoptable_object===false);
 eq("receipt.original_source",receipt.source,inverse.original);
 check("receipt.stdout_bytes",H.textPin(stdout).bytes===receipt.stdout.bytes);
 check("receipt.stdout_sha",H.textPin(stdout).sha256===receipt.stdout.sha256);
 const failed=batch.results.find(x=>x.index===2),uninvoked=batch.uninvoked.find(x=>x.index===3);
 check("batch.source2_rejected",failed?.status==="REJECTED");
 if(failed)eq("batch.source2_identity",failed.source,inverse.original);
 check("batch.adapter_uninvoked",uninvoked?.status==="EXPLICIT_UNINVOKED"&&uninvoked.compiler_invocations===0);
 if(uninvoked)eq("batch.adapter_identity",uninvoked.source,api.subjects[1].source);
 const findings=checks.filter(x=>!x.pass).map(x=>x.name);
 return {schema:"flat-guard15-measured-static-checks-v1",checks,check_count:checks.length,findings,finding_count:findings.length,execution:{lean:0,providers:0,certificates:0,trajectories:0,original_endpoints:0}};
}