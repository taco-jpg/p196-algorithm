function reviewActualFixed(a,transport,graph,table,donors,suppliers,H){
 const checks=[],eq=(label,x,y)=>checks.push({label,ok:H.equal(x,y)}),ok=(label,x)=>checks.push({label,ok:!!x});
 const id=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),src=a.whole_source_utf8,driver=a.complete_public_type_driver.whole_source_utf8;
 const nodes=new Map(graph.modules.map(x=>[x.module,x])),qualified=new Map(table.providers.map(x=>[x.module,x]));
 nodes.set(a.subject.module,{module:a.subject.module,source:a.subject.source,imports:["P196.CarrySwitchOriginalActualMixedContacts","P196.CarrySwitchOriginalFixedContacts"]});
 eq("whole source pin",H.textPin(src),id(a.subject.source));eq("whole driver pin",H.textPin(driver),id(a.subject.driver));
 eq("four complete declarations",a.own_declarations.length,4);eq("one full public type",a.public_types.length,1);eq("one ordered audit",a.ordered_audits.length,1);
 for(const d of a.own_declarations){
  eq(d.name+" complete source extent",src.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(d.name+" complete header extent",src.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
  eq(d.name+" full declaration identity",H.textPin(d.full_declaration),id(d.declaration_identity));
  eq(d.name+" full header identity",H.textPin(d.full_header),id(d.header_identity));
  eq(d.name+" source owner",id(d.source),id(a.subject.source));
 }
 for(const p of a.public_types){
  const d=a.own_declarations[p.api_declaration_locator[1]];
  eq(p.name+" complete public header",p.full_header,d.full_header);eq(p.name+" complete public type",p.full_type,d.full_type);
  eq(p.name+" whole imported example",driver.slice(p.driver_start_utf16,p.driver_end_utf16),p.full_imported_example);
  eq(p.name+" type identity",H.textPin(p.full_type),id(p.type_identity));eq(p.name+" example identity",H.textPin(p.full_imported_example),id(p.example_identity));
 }
 const std=["Std"];
 const ordered=new Set(std);
 for(const name of a.complete_source_closure.topological_order){
  const n=a.complete_source_closure.modules.find(x=>x.module===name),g=nodes.get(name),q=qualified.get(name);
  ok(name+" current module",!!g);eq(name+" current source",id(n.source),id(g?.source));eq(name+" import edges",n.imports,g?.imports);
  ok(name+" topological imports",n.imports.every(x=>ordered.has(x)));ordered.add(name);
  if(q)eq(name+" admitted provider object",id(n.object),id(q.object));else ok(name+" native object absent",n.object==null);
 }
 eq("complete closure75",a.complete_source_closure.modules.length,75);
 for(const c of a.direct_defining_contracts.contracts){
  const s=suppliers.find(x=>x.module===c.module);
  ok(c.qualified_name+" supplier captured",!!s);if(!s)continue;
  eq(c.qualified_name+" current supplier",id(s.pin),id(c.source));
  eq(c.qualified_name+" full defining body",s.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq(c.qualified_name+" header identity",H.textPin(c.full_header),id(c.header_identity));eq(c.qualified_name+" declaration identity",H.textPin(c.full_declaration),id(c.declaration_identity));
 }
 for(const c of a.literal_private_adapter_copies){
  const donor=donors.find(x=>x.subject.source.git_blob===c.donor_source.git_blob),row=a.own_declarations.find(x=>x.name===c.name);
  ok(c.name+" exact donor",!!donor);if(!donor)continue;
  const dd=donor.own_declarations[c.donor_locator[1]];
  eq(c.name+" literal full adapter",row.full_declaration,dd.full_declaration);
  eq(c.name+" donor exact extent",donor.whole_source_utf8.slice(...c.donor_extent),row.full_declaration);
  eq(c.name+" current exact extent",src.slice(...c.current_extent),row.full_declaration);
 }
 for(const name of ["index_adapter","finite_choice_theorem"]){
  const p=transport[name];let f=p.before_utf8;
  eq(name+" before identity",H.textPin(f),id(p.before));eq(name+" after identity",H.textPin(p.after_utf8),id(p.after));
  for(const [i,r] of p.regions.entries()){eq(name+" before region"+i,f.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}
  eq(name+" forward identity",f,p.after_utf8);
  for(const [i,r] of [...p.regions.entries()].reverse()){eq(name+" reverse region"+i,f.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);f=f.slice(0,r.start_utf16)+r.before+f.slice(r.start_utf16+r.after.length);}
  eq(name+" inverse identity",f,p.before_utf8);
  ok(name+" exact old full body",donors[0].own_declarations.some(d=>d.full_declaration===p.before_utf8));
  ok(name+" exact current full body",a.own_declarations.some(d=>d.full_declaration===p.after_utf8));
 }
 const core=donors[0].own_declarations[a.public_core_reused.locator[1]];
 eq("FixedContactCore exact original body",H.textPin(core.full_declaration),id(a.public_core_reused.declaration_identity));
 ok("FixedContactCore imported without redefinition",!a.own_declarations.some(d=>d.name==="FixedContactCore"));
 eq("three existing finite-choice calls",src.match(/:=\n\s+live_finite_choice /g)?.length,3);
 ok("no forbidden proof primitive",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(src));
 const header=a.public_types[0].full_header;
 ok("ActualProfile hypothesis retained",header.includes("(hc : ActualProfile q L threshold c)"));
 ok("positive full return retained",header.includes("(hp : 0<p)")&&header.includes("(hReturn : iterate profileSuccessor p c=c)"));
 ok("negative timer retained",header.includes("(hNegative : cycleStockShift c p i0<0)"));
 ok("no greatest or low-support input",!/\bGreatestActual\b|\bhLow\b|\bL B threshold\b/.test(header));
 ok("same n,t in original core",header.includes("∀ H T : Nat, ∃ n t : Nat, T≤n ∧")&&header.includes("FixedContactCore q L threshold c p i0 g r i v n t"));
 return {schema:"P196_ROOT_ACTUAL_FIXED_COMPLETE_REVIEW_CHECKS_V1",status:checks.every(x=>x.ok)?"CLOSED_SOURCE_DRIVER_API_NATIVE_PENDING":"FINDINGS",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),native_execution:0};
}