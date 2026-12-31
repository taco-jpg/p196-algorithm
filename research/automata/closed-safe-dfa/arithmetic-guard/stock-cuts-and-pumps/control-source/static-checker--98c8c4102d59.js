function verifyActualStockPump(p,H) {
 const checks=[], ck=(name,value)=>checks.push({name,pass:!!value});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const cl=p.closure, by=new Map(cl.nodes.map(n=>[n.module,n]));
 ck("source.whole.pin",pin(H.textPin(p.source_text),p.source));
 ck("driver.whole.pin",pin(H.textPin(p.driver_text),p.driver));
 ck("source.no.unsupported.proof.commands",! /\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(p.source_text));
 ck("nodes.unique",by.size===19&&cl.nodes.length===19);
 for(const n of cl.nodes){
  ck(n.module+".whole_source",pin(H.textPin(n.source_text),n.source));
  const imports=[...n.source_text.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck(n.module+".imports",equal(imports,n.imports));
  for(const imp of imports) ck(n.module+".route."+imp,imp==="Std"||by.has(imp));
 }
 ck("edges.closed",cl.edges.every(e=>e.kind==="sdk"||by.has(e.from)&&by.has(e.to)));
 ck("provider.count",cl.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER").length===17);
 ck("pending.exact_stockcut",cl.nodes.filter(n=>n.status==="PENDING_EXACT_SUBJECT_PROVIDER").length===1&&by.get("P196.OriginalArithmeticGuard.AcceptedStockCut").source.git_blob==="b159cdc3a73aef9feedff5ae325d37e91f0d8e04");
 const nine=by.get("P196.OriginalArithmeticGuard.OriginalNineInterior");
 ck("nine.actual.source",nine.source.git_blob==="db377e0c539072552762e0097999e7c4fcc61195");
 ck("nine.actual.object",nine.object.git_blob==="5f26564b1e20cb169b0dc22e3640639aa4a3d3e1");
 ck("nine.actual.custody",nine.authority.row.original_run.run_id===53006821258&&nine.authority.row.public_types.status==="PASS"&&nine.authority.row.public_types.count===11);
 for(const d of p.contracts){
  const n=by.get(d.module);ck(d.qualified_name+".provider",!!n&&pin(n.source,d.source));
  ck(d.qualified_name+".whole_declaration",!!n&&n.source_text.includes(d.full_declaration));
  ck(d.qualified_name+".header",d.full_declaration.startsWith(d.full_header));
  ck(d.qualified_name+".header_identity",pin(H.textPin(d.full_header),d.header_identity));
 }
 ck("contracts.unique",new Set(p.contracts.map(d=>d.qualified_name)).size===32&&p.contracts.length===32);
 ck("public.types",p.declarations.filter(d=>d.visibility==="public").length===3);
 ck("private.helpers",p.declarations.filter(d=>d.visibility==="private").length===1);
 ck("driver.examples",(p.driver_text.match(/^example\s/gm)||[]).length===3);
 for(const d of p.declarations){
  ck(d.name+".own_source",pin(d.source,p.source));
  ck(d.name+".exact_declaration",p.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  if(d.visibility==="public")ck(d.name+".full_imported_example",p.driver_text.includes("example "+d.binders+" :\n    "+d.return_type+" := by\n  exact "+d.qualified_name+" "+d.explicit_arguments.join(" ")));
 }
 const pub=p.declarations.filter(d=>d.visibility==="public");
 ck("source.audit.order",equal([...p.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),pub.map(d=>d.name)));
 ck("driver.audit.order",equal([...p.driver_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),pub.map(d=>d.qualified_name)));
 ck("inverse.forward",p.initial.replace(p.edit.before,p.edit.after)===p.source_text);
 ck("inverse.reverse",p.source_text.replace(p.edit.after,p.edit.before)===p.initial);
 ck("inverse.single_site",p.initial.split(p.edit.before).length===2);
 return {schema:"P196_ACTUAL_STOCK_PUMP_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,source_invocations:0};
}
