function checkSixClock(d,H){
 const checks=[],failures=[];const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";const eq=(a,b)=>stable(a)===stable(b);
 const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)failures.push(name);};
 const tp=s=>H.textPin(s),source=d.source.raw,driver=d.driver.raw;
 ck("source identity",eq(tp(source),d.source.pin));ck("driver identity",eq(tp(driver),d.driver.pin));
 ck("six declarations",d.declarations.declarations.length===6);
 ck("four public full types",d.types.types.length===4);
 ck("no own structure",d.declarations.declarations.every(x=>x.kind!=="structure"));
 for(const r of d.declarations.declarations){
  ck(r.name+" current owner",eq(r.source,d.source.pin));
  ck(r.name+" full declaration extent",source.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.name+" full declaration hash",eq(tp(r.full_declaration),r.declaration_identity));
  ck(r.name+" full header hash",eq(tp(r.full_header),r.header_identity));
  ck(r.name+" exact header prefix",r.full_declaration.startsWith(r.full_header));
 }
 const pub=d.declarations.declarations.filter(x=>!x.private),audit=s=>s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14).trim());
 ck("source ordered audits",eq(audit(source),pub.map(x=>x.qualified_name)));
 ck("driver ordered audits",eq(audit(driver),pub.map(x=>x.qualified_name)));
 ck("driver examples complete",driver.split("\n").filter(x=>x.startsWith("example :")).length===4);
 for(const [i,t] of d.types.types.entries()){
  ck(t.name+" source owner",eq(t.source,d.source.pin));ck(t.name+" exact header",t.complete_source_type===pub[i].full_header);
  ck(t.name+" full quantified example",driver.includes(t.complete_imported_example));
  ck(t.name+" full type identity",eq(tp(t.complete_imported_type),t.type_identity));
  ck(t.name+" full example identity",eq(tp(t.complete_imported_example),t.example_identity));
  ck(t.name+" no parameter-instantiation shortcut",t.complete_imported_example.startsWith("example : ∀ "));
 }
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const nodes=d.closure.nodes,by=new Map(nodes.map(x=>[x.module,x])),reg=d.providers.providers;
 ck("complete current 33-module cone",nodes.length===33);ck("all 32 parents qualified",nodes.filter(x=>x.status==="EXACT_CURRENT130_QUALIFIED_PROVIDER").length===32);
 ck("no pending parent",d.closure.counts.pending_parent_sources===0);ck("current provider count130",reg.length===130);
 ck("own source fresh",!d.context.excluded_source_ids.includes(d.source.pin.git_blob));
 for(const n of nodes){
  const w=n.status==="OWN_SOURCE_UNCOMPILED"?d.source:d.sources[n.module];
  ck(n.module+" whole source",!!w&&eq(tp(w.raw),n.source));
  ck(n.module+" literal imports",!!w&&eq(imports(w.raw),n.imports));
  for(const q of n.imports)ck(n.module+" import resolves "+q,/^(Std|Lean|Init)(\.|$)/.test(q)||by.has(q));
  if(n.status!=="OWN_SOURCE_UNCOMPILED"){
   const r=reg[n.qualification.path[1]];
   ck(n.module+" exact current qualification row",eq(r,n.original_qualification_row));
   ck(n.module+" current source",eq(r.source,n.source));ck(n.module+" current object",eq(r.object,n.object));
   ck(n.module+" no own binary credit",n.object&&n.object.bytes>0);
  }else ck("own object absent",n.object===null);
 }
 ck("contract count30",d.contracts.contracts.length===30);
 const cw=new Map(d.contracts.whole_suppliers.map(x=>[x.module,x]));
 for(const w of cw.values())ck(w.module+" whole contract supplier",eq(tp(w.full_source_utf8),w.source));
 for(const r of d.contracts.contracts){
  const w=cw.get(r.module);
  ck(r.qualified_name+" source identity",eq(w.source,r.source));
  ck(r.qualified_name+" literal complete span",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" complete header",r.full_declaration.startsWith(r.full_header));
  ck(r.qualified_name+" declaration identity",eq(tp(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" header identity",eq(tp(r.full_header),r.header_identity));
  ck(r.qualified_name+" UTF8 start",tp(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);
  ck(r.qualified_name+" UTF8 end",tp(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
  ck(r.qualified_name+" current closure source",eq(by.get(r.module).source,r.source));
 }
 const sw=new Map(d.sdk.whole_sources.map(x=>[x.module,x]));
 ck("12 literal SDK declarations",d.sdk.contracts.length===12);ck("one explicitly generated binding",d.sdk.generated_bindings.length===1);
 for(const w of sw.values())ck(w.module+" whole official source",eq(tp(w.full_source_utf8),w.source));
 for(const r of d.sdk.contracts){
  const w=sw.get(r.module);
  ck(r.qualified_name+" exact SDK source",eq(r.source,w.source));
  ck(r.qualified_name+" complete SDK declaration",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" SDK declaration identity",eq(tp(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" SDK header identity",eq(tp(r.full_header),r.header_identity));
  ck(r.qualified_name+" SDK byte start",tp(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);
  ck(r.qualified_name+" SDK byte end",tp(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
 }
 const g=d.sdk.generated_bindings[0],gw=sw.get(g.module);
 ck("Prod.ext literal generation command",gw.full_source_utf8.slice(g.source_start_utf16,g.source_end_utf16)===g.complete_generation_command);
 ck("Prod.ext official generation identity",eq(tp(g.complete_generation_command),g.generation_identity));
 ck("private adapter exact donor",d.reuse.adapters[0].own_declaration===d.reuse.adapters[0].donor_declaration);
 ck("private adapter current own extent",d.reuse.adapters[0].own_declaration===d.declarations.declarations.find(x=>x.name==="state_offset").full_declaration);
 ck("source whole addition",d.addition.after.source_utf8===source&&d.addition.inverse.remove_exact_source_utf8===source);
 ck("driver whole addition",d.addition.after.driver_utf8===driver&&d.addition.inverse.remove_exact_driver_utf8===driver);
 ck("normalized conclusion does not claim original divisibility",d.reuse.claims.single_original_lap_gain_divisible_three===false);
 ck("no concrete actual certificate claimed",d.reuse.claims.actual_entry_certificate_constructed===false);
 ck("no complete counterexample claimed",d.reuse.claims.full_cap_counterexample_constructed===false);
 ck("source no trust override",!/^\s*(axiom|sorry|admit)\b/m.test(source)&&!source.includes("native_decide"));
 return {schema:"P196_SIX_CLOCK_PURE_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS",comparisons:checks.length,checks,findings:failures,source_execution:0,driver_execution:0,original_endpoint_requests:0};
}
