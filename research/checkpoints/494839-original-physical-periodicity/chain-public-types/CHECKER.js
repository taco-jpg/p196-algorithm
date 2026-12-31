function checkChainTypes(a,p,ds,inv,H){
 const checks=[], C=(name,pass)=>checks.push({name,pass:!!pass}), W=s=>s.replace(/\s+/g," ").trim();
 const ss=[a.import_aligned_supplier,...a.selected_sources], counts=[10,8,24,18,9], audits=[6,3,4,4,4];
 C("exact five targets",ss.length===5&&p.targets.length===5&&ds.length===5);
 for(let i=0;i<5;i++){
  const s=ss[i],t=p.targets[i],d=ds[i],pub=s.complete_declarations.filter(x=>!x.private);
  C(s.module+" source identity",H.equal(H.textPin(s.full_source_utf8),s.identity)&&H.equal(t.source,s.identity));
  C(s.module+" driver identity",H.equal(H.textPin(d),t.driver));
  C(s.module+" module/namespace",t.module===s.module&&t.namespace===s.namespace);
  C(s.module+" all public names",H.equal(t.types.map(x=>x.name),pub.map(x=>s.namespace+"."+x.name)));
  C(s.module+" exact type count",t.types.length===counts[i]&&(d.match(/^example :/gm)||[]).length===counts[i]);
  C(s.module+" one import",H.equal(d.split("\n").filter(x=>x.startsWith("import ")),["import "+s.module]));
  C(s.module+" lexical opens",H.equal(d.split("\n").filter(x=>x.startsWith("open ")),s.full_source_utf8.split("\n").filter(x=>x.startsWith("open "))));
  C(s.module+" namespace/scoping",d.includes("noncomputable section\nnamespace "+s.namespace+"\n")&&d.endsWith("end "+s.namespace+"\nend\n"));
  C(s.module+" exact audit sequence",H.equal(d.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),s.exact_ordered_audits)&&s.exact_ordered_audits.length===audits[i]);
  C(s.module+" no new proof or evaluation",!/\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval/.test(d));
  for(let j=0;j<pub.length;j++){
   const x=pub[j],y=t.types[j],n=s.module+"."+x.name;
   C(n+" literal header",x.exact_text.startsWith(y.header)&&H.equal(H.textPin(y.header),y.header_identity));
   C(n+" defining declaration",H.equal(H.textPin(x.exact_text),y.declaration_identity));
   C(n+" exact source span",s.full_source_utf8.slice(y.source_header_utf16.start,y.source_header_utf16.end)===y.header);
   C(n+" entire binder/result",x.kind==="abbrev"?x.exact_text.trim()==="abbrev MarkedRun := Nat × Option Nat"&&y.full_type==="Type":W(y.header.slice((x.kind+" "+x.name).length))===W(y.binders.join(" ")+" : "+y.result_type));
   C(n+" complete type",y.full_type===(y.binders.length?"∀ "+y.binders.join(" ")+",\n"+y.result_type:y.result_type));
   C(n+" exact imported assignment",d.split("example :\n  ("+y.full_type.replace(/\n/g,"\n   ")+") :=\n  @"+y.name+"\n").length===2);
  }
  const o=inv.operations[i];
  C(s.module+" whole addition",o.before===null&&o.complete_after_utf8===d&&H.equal(o.after,t.driver));
  C(s.module+" whole inverse",o.inverse.result===null&&H.equal(o.inverse.expected,t.driver)&&o.inverse.operation==="REMOVE_ONLY_IF_EXACT_BYTES");
 }
 C("69 full types",p.targets.reduce((s,x)=>s+x.types.length,0)===69);
 C("21 ordered audits",p.targets.reduce((s,x)=>s+x.expected_ordered_audits.length,0)===21);
 C("20580 driver bytes",p.targets.reduce((s,x)=>s+x.driver.bytes,0)===20580);
 return {schema:"P196_PHYSICAL_CHAIN_IMPORTED_TYPES_CHECKS_V1",total:checks.length,failed:checks.filter(x=>!x.pass).length,checks};
}