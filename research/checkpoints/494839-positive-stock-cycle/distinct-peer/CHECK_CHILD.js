function checkPositiveStockCyclePeer(x,H){
 const checks=[],c=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const p=z=>({git_blob:z.git_blob,bytes:z.bytes,sha256:z.sha256}),same=(a,b)=>H.equal(a,b),pin=s=>H.textPin(s),compact=s=>s.replace(/\s+/g,"");
 const a=x.api,ma=x.massAPI,ca=x.cycleAPI;
 c("Whole subject source",same(pin(x.source),p(a.subject.source))&&a.whole_source_utf8===x.source);
 c("Whole subject driver",same(pin(x.driver),p(a.subject.driver))&&a.complete_public_type_driver.full_source===x.driver);
 c("Complete driver pin",same(p(a.complete_public_type_driver.source),p(a.subject.driver)));
 c("Exactly two source declarations",a.own_declarations.length===2&&[...x.source.matchAll(/^theorem\s+/gm)].length===2);
 c("Exactly two full public types",a.public_types.length===2&&a.complete_public_type_driver.public_type_count===2);
 c("Source imports exact two parents",same(x.source.match(/^import .+$/gm),["import "+ma.subject.module,"import "+ca.subject.module]));
 c("Driver imports exact subject",same(x.driver.match(/^import .+$/gm),["import "+a.subject.module]));
 c("Source has no bypass or new evaluation",!/\b(sorry|admit|axiom|native_decide|unsafe)\b|^#eval\b/m.test(x.source));
 const sAudit=(x.source.match(/^#print axioms .+$/gm)||[]).map(z=>a.subject.namespace+"."+z.slice(14));
 const dAudit=(x.driver.match(/^#print axioms .+$/gm)||[]).map(z=>z.slice(14));
 c("Two source ordered audit names",same(sAudit,a.ordered_audits)&&sAudit.length===2);
 c("Two driver ordered audit names",same(dAudit,a.ordered_audits));
 c("Complete public type order",same(a.public_type_order,a.ordered_audits));
 const es=[...x.driver.matchAll(/example\s*:\s*\(([\s\S]*?)\)\s*:=\s*@([A-Za-z0-9_.]+)/g)];
 c("Two complete examples",es.length===2);
 for(let i=0;i<2;i++){
  const d=a.own_declarations[i];
  c(d.name+" full source extent",x.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  c(d.name+" source header prefix",d.full_declaration.startsWith(d.full_header+" := by"));
  c(d.name+" exact header hash",same(pin(d.full_header),p(d.header_identity)));
  c(d.name+" exact declaration hash",same(pin(d.full_declaration),p(d.declaration_identity)));
  c(d.name+" exact subject source",same(p(d.source),p(a.subject.source)));
  c(d.name+" full driver type",compact(es[i][1])===compact(d.full_type));
  c(d.name+" exact theorem alias",es[i][2]===d.qualified_name);
  c(d.name+" driver extent",x.driver.slice(d.driver_start_utf16,d.driver_end_utf16)===d.imported_example);
  c(d.name+" example identity",same(pin(d.imported_example),p(d.imported_example_identity)));
  c(d.name+" public row unchanged",same(d,a.public_types[i]));
 }
 for(const pa of [ma,ca])c(pa.subject.module+" full saved parent source",same(pin(pa.whole_source_utf8),p(pa.subject.source)));
 const parents=[...ma.direct_defining_contracts.contracts,...ca.direct_defining_contracts.contracts,...ma.own_declarations,...ca.own_declarations];
 c("Fifty-two full defining contracts",a.direct_defining_contracts.count===52&&a.direct_defining_contracts.contracts.length===52);
 for(const r of a.direct_defining_contracts.contracts){
  const matches=parents.filter(z=>z.module===r.module&&(z.qualified_name||z.name)===(r.qualified_name||r.name));
  c(r.module+"."+r.name+" inherited complete declaration",matches.some(z=>z.full_declaration===r.full_declaration&&z.full_header===r.full_header&&same(p(z.source),p(r.source))));
  c(r.module+"."+r.name+" full header hash",same(pin(r.full_header),p(r.header_identity)));
  c(r.module+"."+r.name+" full declaration hash",same(pin(r.full_declaration),p(r.declaration_identity)));
 }
 const by=new Map([...ca.complete_source_closure.modules,...ma.complete_source_closure.modules].map(r=>[r.module,r]));
 c("Sixty-five inherited modules",by.size===65);
 c("Sixty-six current modules",a.complete_source_closure.modules.length===66);
 const own=a.complete_source_closure.modules.find(r=>r.module===a.subject.module);
 c("Own closure identity",same(p(own.source),p(a.subject.source)));
 const order=x.qualification.topology.current_dependency_first_order;
 c("Qualified order preserves exact module set",same([...order].sort(),a.complete_source_closure.modules.map(r=>r.module).sort())&&new Set(order).size===66);
 let bad=0;const oldOrder=a.complete_source_closure.topological_order;
 for(const r of a.complete_source_closure.modules){
  if(r.module!==a.subject.module){
   const z=by.get(r.module);
   c(r.module+" source preserved",!!z&&same(p(r.source),p(z.source)));
   c(r.module+" imports preserved",same(r.imports,z.imports));
   c(r.module+" object scope preserved",[...ca.complete_source_closure.modules,...ma.complete_source_closure.modules].filter(u=>u.module===r.module).some(u=>same(r.object||null,u.object||null)));
  }
  for(const imp of r.imports.filter(i=>i.startsWith("P196."))){
   c(r.module+" ordered import "+imp,order.indexOf(imp)>=0&&order.indexOf(imp)<order.indexOf(r.module));
   if(oldOrder.indexOf(imp)>=oldOrder.indexOf(r.module))bad++;
  }
 }
 c("Sixteen recorded original order violations",bad===16&&x.qualification.topology.findings.length===16);
 c("Original API order retained",same(x.qualification.topology.original_order,oldOrder));
 c("Mass exact closed source peer",same(p(x.massPeer.subject.source),p(ma.subject.source))&&x.massPeer.counts.open_findings===0&&x.massPeer.status.startsWith("CLOSED"));
 c("Cycle parent proof remains unreviewed",x.qualification.parent_review_scope.cycle_status==="SOURCE_ONLY_NO_COMPLETED_DISTINCT_PARENT_SOURCE_PEER");
 c("Current native disposition retained",same(p(a.current_native_evidence),p(x.adoptionPin))&&x.adoption.source_and_type_admissions.length===0);
 const rp=a.complete_source_closure.modules.find(r=>r.module==="P196.CarrySwitchRunPairing"),rn=a.complete_source_closure.modules.find(r=>r.module==="P196.CarrySwitchRunNormalize");
 c("Historical RunPairing rejection explicit",rp.current_native_status==="ORIGINAL_GUARD23_REJECTED_NO_OBJECT"&&rp.source.git_blob===x.adoption.rejected_source);
 c("Normalize now-saved object exact",rn.current_saved_object===x.adoption.normalize_original_object_now_saved.object&&rn.binary_available===true);
 const body1=a.own_declarations[0].full_declaration,body2=a.own_declarations[1].full_declaration;
 c("One actual p-window fixes coordinate",body1.includes("c hc p hReturn p 0 3")&&body1.includes("hPhases 0 1 (by omega)"));
 c("Same complete CommonWindow projection",body1.includes("fun j hj => (hRows j hj).2.2.2")&&body2.includes("(fun j hj => (hRows j hj).2.2.2)"));
 c("Exact complete actualStock simplification",body1.includes("simpa only [Nat.mul_one,Nat.zero_add,Int.one_mul,actualStock,\n      hReturn,iterate,Nat.add_zero] using hOnce"));
 c("Period and coordinate precede requests",body2.indexOf("obtain ⟨i,hi,hPositive⟩")<body2.indexOf("intro t T H")&&body2.indexOf("refine ⟨p,hp,hReturn,i,hi,hPositive,?_⟩")<body2.indexOf("intro t T H"));
 c("Same row chosen after requests",body2.indexOf("intro t T H")<body2.indexOf("obtain ⟨n,hn,hRows,hSteps,hPhases⟩"));
 c("In-window phases use same hsk",body2.includes("have hPhase := hPhases s k hsk"));
 c("Strict product uses exact Int theorem",body2.includes("Int.mul_pos hkInt hPositive"));
 c("Strictness retains positive multiplier condition",a.public_types[1].full_type.includes("(0<k → actualStock"));
 c("Actual original step equations retained",a.public_types[1].full_type.includes("FoldedDecimal.nextColumns")&&a.public_types[1].full_type.includes("FoldedDecimal.nextWidth"));
 c("Official Int owner full bytes",same(pin(x.intOwner),p(x.intOwnerPin)));
 c("Official Int.mul_pos exact endpoint",x.intOwner.includes("protected theorem mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by"));
 return{schema:"P196_POSITIVE_STOCK_CYCLE_DISTINCT_CHECKS_V1",counts:{comparisons:checks.length,findings:0,metadata_findings_resolved_by_qualification:1},checks,execution:{source:0,driver:0,provider:0,native:0,original_endpoints:0,refs:0}};
}
