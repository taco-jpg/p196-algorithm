function verifyScalarAllLabel(p,H){
 const checks=[], ck=(name,v)=>checks.push({name,pass:!!v});
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const nodes=new Map(p.closure.nodes.map(n=>[n.module,n]));
 ck("module_count",nodes.size===21);
 ck("qualified17",p.closure.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER").length===17);
 ck("pending2",p.closure.nodes.filter(n=>n.status==="PENDING_EXACT_SUBJECT_PROVIDER").length===2);
 ck("own2",p.closure.nodes.filter(n=>n.status==="OWN_SOURCE_ONLY_UNCOMPILED").length===2);
 for(const n of p.closure.nodes){
  ck(n.module+".full_source",pin(H.textPin(n.source_text),n.source));
  const imports=[...n.source_text.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck(n.module+".literal_imports",same(imports,n.imports));
  for(const imp of imports)ck(n.module+".closed."+imp,imp==="Std"||nodes.has(imp));
 }
 for(const s of p.sources){
  ck(s.module+".source_pin",pin(H.textPin(s.source_text),s.source));
  ck(s.module+".driver_pin",pin(H.textPin(s.driver.source_text),s.driver.source));
  ck(s.module+".no_unsupported_commands",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(s.source_text));
  const pubs=s.declarations.filter(d=>d.visibility==="public");
  ck(s.module+".examples",(s.driver.source_text.match(/^example\s/gm)||[]).length===pubs.length);
  ck(s.module+".audit_order",same([...s.driver.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),s.ordered_audits));
  for(const d of s.declarations){
   ck(d.qualified_name+".literal_body",s.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   ck(d.qualified_name+".body_pin",pin(H.textPin(d.full_declaration),d.declaration_identity));
   ck(d.qualified_name+".header_pin",pin(H.textPin(d.full_header),d.header_identity));
   if(d.visibility==="public")ck(d.qualified_name+".full_imported_example",s.driver.source_text.includes("example "+d.binders+" :\n    "+d.return_type+" := by\n  exact "+d.qualified_name+" "+d.explicit_arguments.join(" ")));
  }
 }
 ck("contracts51",p.contracts.length===51&&new Set(p.contracts.map(d=>d.qualified_name)).size===51);
 for(const d of p.contracts){
  const n=nodes.get(d.module);
  ck(d.qualified_name+".owner",!!n&&pin(n.source,d.source));
  ck(d.qualified_name+".whole_body",!!n&&n.source_text.includes(d.full_declaration));
  ck(d.qualified_name+".header",d.full_declaration.startsWith(d.full_header));
 }
 const helper=p.sources[0].declarations.find(d=>d.name==="path_append");
 ck("private_helper_literal_reuse",helper.full_declaration===p.private_helper_origin.full_declaration);
 ck("source0_types11",p.sources[0].public_types.length===11);
 ck("source1_types4",p.sources[1].public_types.length===4);
 ck("audits7plus3",p.sources[0].ordered_audits.length===7&&p.sources[1].ordered_audits.length===3);
 return{schema:"P196_SCALAR_ALL_LABEL_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,source_invocations:0,provider_invocations:0};
}
