function reviewActualQuotients(a,transport,graph,table,fixed,donor,suppliers,H){
 const checks=[],eq=(label,x,y)=>checks.push({label,ok:H.equal(x,y)}),ok=(label,x)=>checks.push({label,ok:!!x});
 const id=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),src=a.whole_source_utf8,driver=a.complete_public_type_driver.whole_source_utf8;
 const nodes=new Map(graph.modules.map(x=>[x.module,x])),qualified=new Map(table.providers.map(x=>[x.module,x]));
 nodes.set(fixed.subject.module,{module:fixed.subject.module,source:fixed.subject.source,imports:["P196.CarrySwitchOriginalActualMixedContacts","P196.CarrySwitchOriginalFixedContacts"]});
 nodes.set(a.subject.module,{module:a.subject.module,source:a.subject.source,imports:["P196.CarrySwitchOriginalActualFixedContacts","P196.CarrySwitchOriginalContactQuotients"]});
 eq("whole source identity",H.textPin(src),id(a.subject.source));eq("whole driver identity",H.textPin(driver),id(a.subject.driver));
 eq("five full declarations",a.own_declarations.length,5);eq("two full public types",a.public_types.length,2);eq("two ordered audits",a.ordered_audits.length,2);
 for(const d of a.own_declarations){
  eq(d.name+" full declaration extent",src.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(d.name+" full header extent",src.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
  eq(d.name+" declaration identity",H.textPin(d.full_declaration),id(d.declaration_identity));eq(d.name+" header identity",H.textPin(d.full_header),id(d.header_identity));
  eq(d.name+" own source identity",id(d.source),id(a.subject.source));
 }
 for(const p of a.public_types){
  const d=a.own_declarations[p.api_declaration_locator[1]];
  eq(p.name+" public header",p.full_header,d.full_header);eq(p.name+" complete public type",p.full_type,d.full_type);
  eq(p.name+" imported example extent",driver.slice(p.driver_start_utf16,p.driver_end_utf16),p.full_imported_example);
  eq(p.name+" type identity",H.textPin(p.full_type),id(p.type_identity));eq(p.name+" example identity",H.textPin(p.full_imported_example),id(p.example_identity));
  ok(p.name+" ActualProfile hypothesis",p.full_header.includes("(hc : ActualProfile q L threshold c)"));
  ok(p.name+" supplied positive full return",p.full_header.includes("(hp : 0<p)")&&p.full_header.includes("(hReturn : iterate profileSuccessor p c=c)"));
  ok(p.name+" negative timer hypothesis",p.full_header.includes("(hNegative : cycleStockShift c p i0<0)"));
  ok(p.name+" no GreatestActual or low-bound premise",!/\bGreatestActual\b|\bhLow\b|\bL B threshold\b/.test(p.full_header));
  ok(p.name+" same n in phase and contact",p.full_header.includes("FixedContactCore q L threshold c p i0 g r i v n t")&&p.full_header.includes("Realizes q L threshold (iterate profileSuccessor j c) H (n+j)")&&p.full_header.includes("(H : Int)≤actualStock q L c n t g"));
 }
 const audits=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 eq("driver audit order",audits,a.ordered_audits.map(x=>typeof x==="string"?x:x.qualified_name));
 const ordered=new Set(["Std"]);
 for(const name of a.complete_source_closure.topological_order){
  const n=a.complete_source_closure.modules.find(x=>x.module===name),g=nodes.get(name),q=qualified.get(name);
  ok(name+" current owner exists",!!g);eq(name+" exact current source",id(n.source),id(g?.source));eq(name+" exact imports",n.imports,g?.imports);
  ok(name+" all imports precede",n.imports.every(x=>ordered.has(x)));ordered.add(name);
  if(q)eq(name+" admitted object",id(n.object),id(q.object));else ok(name+" uncompiled object absent",n.object==null);
 }
 eq("complete closure76",a.complete_source_closure.modules.length,76);eq("42 full contracts",a.direct_defining_contracts.contracts.length,42);
 for(const c of a.direct_defining_contracts.contracts){
  const s=suppliers.find(x=>x.module===c.module&&x.pin.git_blob===c.source.git_blob);
  ok(c.qualified_name+" whole supplier captured",!!s);if(!s)continue;
  eq(c.qualified_name+" supplier pin",id(s.pin),id(c.source));eq(c.qualified_name+" exact defining body",s.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq(c.qualified_name+" header identity",H.textPin(c.full_header),id(c.header_identity));eq(c.qualified_name+" body identity",H.textPin(c.full_declaration),id(c.declaration_identity));
 }
 for(const c of a.literal_private_adapter_copies){
  const dd=fixed.own_declarations[c.locator[1]],row=a.own_declarations.find(x=>x.name===c.name);
  eq(c.name+" closed donor source",id(c.source),id(fixed.subject.source));eq(c.name+" full private copy",row.full_declaration,dd.full_declaration);
  eq(c.name+" donor full extent",fixed.whole_source_utf8.slice(...c.source_extent),row.full_declaration);eq(c.name+" current full extent",src.slice(...c.current_extent),row.full_declaration);
 }
 eq("two public transports",transport.public_transports.length,2);
 for(const p of transport.public_transports){
  let f=p.before_utf8;
  eq(p.new_name+" original declaration identity",H.textPin(f),id(p.before));eq(p.new_name+" current declaration identity",H.textPin(p.after_utf8),id(p.after));
  for(const [i,r] of p.regions.entries()){eq(p.new_name+" exact before region"+i,f.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}
  eq(p.new_name+" full forward reconstruction",f,p.after_utf8);
  for(const [i,r] of [...p.regions.entries()].reverse()){eq(p.new_name+" exact after region"+i,f.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);f=f.slice(0,r.start_utf16)+r.before+f.slice(r.start_utf16+r.after.length);}
  eq(p.new_name+" full inverse reconstruction",f,p.before_utf8);
  ok(p.new_name+" exact original body reused",donor.own_declarations.some(x=>x.full_declaration===p.before_utf8));
  ok(p.new_name+" exact current body",a.own_declarations.some(x=>x.full_declaration===p.after_utf8));
 }
 eq("three established finite choices",src.match(/:=\n\s+live_finite_choice /g)?.length,3);
 ok("joint larger reserve constructed before selection",src.includes("let S := K+2*p+3")&&src.includes("q L threshold ha c hc p K S"));
 ok("CommonWindow exact function interface",src.includes("obtain ⟨n,hn,hWindow⟩ :=")&&src.includes("hWindow j hj")&&!src.includes("hRows j hj"));
 ok("generic reserve bound imported without reproof",!a.own_declarations.some(x=>x.name==="fixed_contact_reserve_bound")&&src.includes("have hBound := fixed_contact_reserve_bound"));
 ok("independent H T Q requests",a.public_types[1].full_header.includes("∀ H T Q : Nat, ∃ n t : Nat, T≤n ∧ Q<t/p"));
 ok("no forbidden proof primitive",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(src));
 return {schema:"P196_ROOT_ACTUAL_QUOTIENTS_COMPLETE_REVIEW_CHECKS_V1",status:checks.every(x=>x.ok)?"CLOSED_SOURCE_DRIVER_API_NATIVE_PENDING":"FINDINGS",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),native_execution:0};
}