function checkFiveRefinedFocused(inputs,P){
 const checks=[];const check=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 for(const s of inputs.subjects){
  check("source.identity."+s.module,P.equal(P.textPin(s.full_source),s.source),s.source);
  check("source.no-placeholder."+s.module,!/\\b(sorry|admit|native_decide|run_tac)\\b/.test(s.full_source),"Text scan only");
  const imports=[...s.full_source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  check("source.imports."+s.module,P.equal(imports,s.imports),imports);
  const audits=[...s.full_source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("source.audits."+s.module,P.equal(audits,s.audits.map(a=>a.name)),audits);
  for(const d of s.declarations){
   const k=s.module+"."+d.name;
   check("decl.body."+k,s.full_source.includes(d.full_declaration),d.declaration_identity);
   check("decl.offset."+k,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration,d.source_start_utf16);
   check("decl.type."+k,d.full_declaration.startsWith(d.full_type),d.visibility);
   const pin=P.textPin(d.full_declaration);
   check("decl.hash."+k,pin.git_blob===d.declaration_identity.git_blob&&pin.bytes===d.declaration_identity.bytes&&pin.sha256===d.declaration_identity.sha256,pin);
   check("decl.source."+k,P.equal(d.source,s.source),d.source);
  }
  for(const a of s.audits)check("audit.declaration."+s.module+"."+a.name,s.declarations.some(d=>d.name===a.name),a);
 }
 const der=inputs.derivation;let transformed=der.parent_prefix;
 check("derivation.parent-prefix",inputs.parent_actual.full_source.startsWith(der.parent_prefix),inputs.parent_actual.source);
 for(let i=0;i<der.operations.length;i++){
  const o=der.operations[i],count=transformed.split(o.before).length-1;
  check("derivation.unique-before."+i,count===1,{count,before:o.before,after:o.after});
  transformed=transformed.replace(o.before,o.after);
 }
 check("derivation.source",transformed+inputs.expected_tail===der.full_partial_source,der.source);
 check("derivation.subject",der.full_partial_source===inputs.subjects[1].full_source,der.source);
 const cut=der.full_partial_source.slice(0,-inputs.expected_tail.length);let reversed=cut;
 for(let i=der.operations.length-1;i>=0;i--){
  const o=der.operations[i],count=reversed.split(o.after).length-1;
  check("inverse.unique-after."+i,count===1,{count,after:o.after});
  reversed=reversed.replace(o.after,o.before);
 }
 check("inverse.parent-prefix",reversed===der.parent_prefix,"Exact reverse thirteen regions");
 for(const s of inputs.supporting_sources)check("support.source."+s.module,P.equal(P.textPin(s.full_source),s.source),s.source);
 for(const d of inputs.direct_contracts){const s=inputs.supporting_sources.find(s=>s.module===d.module);
  check("contract.source."+d.qualified_name,!!s&&P.equal(s.source,d.source),d.source);
  check("contract.body."+d.qualified_name,!!s&&s.full_source.includes(d.full_declaration),d.full_type);
 }
 return{schema:"P196_FIVE_REFINED_FOCUSED_STATIC_CHECKS_V1",checks_count:checks.length,findings:checks.filter(x=>!x.pass),checks,qualification:"Independent static source-text/inverse checks only; no Lean or certificate execution."};
}