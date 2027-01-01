function checkRankRepair(I,H){
 const checks=[];const ck=(name,a,b=true)=>checks.push({name,pass:H.equal(a,b)});
 const old=I.oldAPI, op=I.inverse.regions[0], src=I.source;
 ck("consumed whole source",H.textPin(old.full_source_utf8),old.subject.source);
 ck("fresh whole source",H.textPin(src),I.inverse.after);
 ck("one exact source region",I.inverse.regions.length,1);
 ck("whole forward",old.full_source_utf8.slice(0,op.offset)+op.after+old.full_source_utf8.slice(op.offset+op.before.length),src);
 ck("whole reverse",src.slice(0,op.offset)+op.before+src.slice(op.offset+op.after.length),old.full_source_utf8);
 ck("same driver bytes",H.textPin(old.full_driver_utf8),old.subject.driver);
 ck("source audit commands",src.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#print axioms ")),old.source_audit_commands);
 ck("driver audit names",old.full_driver_utf8.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),old.ordered_driver_audits);
 ck("15 complete declarations",I.declarations.length,15);
 for(let j=0;j<I.declarations.length;j++){
  const d=I.declarations[j],p=old.complete_declarations[j],tag=d.name;
  ck(tag+" unchanged header",d.full_header,p.full_header);
  ck(tag+" complete current slice",src.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  ck(tag+" header at declaration start",d.full_declaration.startsWith(d.full_header));
  ck(tag+" header hash",H.textPin(d.full_header),d.header_identity);
  ck(tag+" declaration hash",H.textPin(d.full_declaration),d.declaration_identity);
  ck(tag+" current source identity",d.source,I.inverse.after);
  ck(tag+" body delta",d.full_declaration,p.name==="original_successor_rank"?p.full_declaration.replace(op.before,op.after):p.full_declaration);
 }
 ck("nine complete public types",I.types.length,9);
 for(let j=0;j<I.types.length;j++){
  const r=I.types[j],p=old.public_types[j],tag=r.qualified_name;
  for(const k of ["qualified_name","complete_source_header","complete_source_type","complete_imported_example","source_header_identity","imported_example_identity","driver","driver_example_start_utf16","driver_example_end_utf16"])ck(tag+" unchanged "+k,r[k],p[k]);
  ck(tag+" complete current header slice",src.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.complete_source_header);
  ck(tag+" literal full driver example",old.full_driver_utf8.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
  ck(tag+" complete current declaration",r.complete_source_declaration,I.declarations.find(d=>d.name===r.source_declaration_name).full_declaration);
 }
 ck("32 exact prior providers",I.closure.modules.length-1,32);
 const ps=new Map(I.providers.providers.map(p=>[p.module,p]));
 for(const r of I.closure.modules.slice(0,-1)){const p=ps.get(r.module);for(const k of ["source","object","imports"])ck(r.module+" exact "+k,r[k],p[k]);}
 for(const c of I.contracts){const s=I.supplierSources[c.owner_identity.git_blob];ck(c.name+" exact owner",H.textPin(s),c.owner_identity);ck(c.name+" exact owner declaration",s.slice(c.start_utf16,c.end_utf16),c.exact_text);}
 ck("diagnostic source",I.receipt.source,old.subject.source);ck("actual exit1",I.receipt.exit_code,1);ck("actual rejection",I.receipt.status,"REJECTED");ck("original one invocation",I.receipt.original_invocations,1);
 ck("diagnostic whole identity",H.textPin(I.stdout).sha256,I.receipt.stdout.sha256);ck("single remaining measured type mismatch",I.stdout.includes(":111:4: error: type mismatch"));
 ck("explicit independent finite-domain binder",op.after.includes("have hAt (n : Nat)")&&op.after.includes("subst n"));
 ck("same qualified rank supplier",op.after.includes("exact rank_eq_getD (targetMarked pattern center p)"));
 ck("length rewrite only ordinary Nat equality",op.after.includes("exact hAt _ (by simp only [List.length_map])"));
 ck("no new proof bypass token",!/\\b(?:sorry|admit|native_decide|unsafe|axiom)\\b/.test(op.after));
 return{schema:"P196_GUARD30_RANK_REPAIR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_driver_provider_execution:0,original_endpoint_requests:0};
}
