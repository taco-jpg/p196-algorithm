function checkFirstContact(p,parents,H){
 const checks=[];const eq=(name,a,b)=>{const ok=H.equal(a,b);checks.push({name,ok});if(!ok)throw Error(name);};
 const truth=(name,a)=>eq(name,Boolean(a),true);
 eq("source identity",H.textPin(p.whole_source_utf8),p.subject.source);
 eq("driver identity",H.textPin(p.complete_public_type_driver.full_text),p.subject.driver);
 eq("own count",p.own_declarations.length,10);eq("public count",p.public_types.length,3);
 eq("audit count",p.ordered_audits.length,3);eq("adapter count",p.literal_private_adapter_copies.length,7);
 eq("direct source import",[...p.whole_source_utf8.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalFirstReserveLoss"]);
 eq("direct driver import",[...p.complete_public_type_driver.full_text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[p.subject.module]);
 truth("no unchecked proof token",!/\b(sorry|admit|native_decide)\b|^axiom\b/m.test(p.whole_source_utf8));
 for(const d of p.own_declarations){
  eq(d.name+" slice",p.whole_source_utf8.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(d.name+" source",d.source,p.subject.source);
  eq(d.name+" header identity",H.textPin(d.full_header),d.header_identity);
  eq(d.name+" declaration identity",H.textPin(d.full_declaration),d.declaration_identity);
  truth(d.name+" complete proof delimiter",d.full_declaration.startsWith(d.full_header+" := by"));
  eq(d.name+" private token",d.visibility==="private",d.full_header.startsWith("private theorem "));
 }
 for(const r of p.public_types){
  const d=p.own_declarations[r.source_declaration_path[1]];
  eq(r.name+" declaration",d.qualified_name,r.name);eq(r.name+" visible",d.visibility,"public");
  eq(r.name+" header",r.full_header,d.full_header);eq(r.name+" full type",r.full_type,d.full_type);
  eq(r.name+" header extent",p.whole_source_utf8.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.full_header);
  eq(r.name+" example extent",p.complete_public_type_driver.full_text.slice(r.driver_start_utf16,r.driver_end_utf16),r.full_imported_example);
  eq(r.name+" example identity",H.textPin(r.full_imported_example),r.example_identity);
  eq(r.name+" complete example",r.full_imported_example,d.full_header.replace(new RegExp("^theorem "+d.name+"\\b"),"example")+" :=\n  @"+d.qualified_name+" "+d.explicit_arguments.join(" "));
  eq(r.name+" driver owner",r.driver,p.subject.driver);
 }
 const publicNames=p.own_declarations.filter(d=>d.visibility==="public").map(d=>d.qualified_name);
 eq("ordered public names",p.public_type_order,publicNames);eq("ordered audit names",p.ordered_audits,publicNames);
 eq("literal source audits",[...p.whole_source_utf8.matchAll(/^#print axioms (.+)$/gm)].map(m=>p.subject.namespace+"."+m[1]),publicNames);
 eq("literal driver audits",[...p.complete_public_type_driver.full_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),publicNames);
 eq("driver exact example count",[...p.complete_public_type_driver.full_text.matchAll(/^example\b/gm)].length,3);
 const moduleRows=new Map(p.complete_source_closure.modules.map(r=>[r.module,r]));
 const order=new Map(p.complete_source_closure.topological_order.map((m,i)=>[m,i]));
 eq("closure distinct modules",moduleRows.size,54);eq("closure order",order.size,54);
 eq("closure count",p.complete_source_closure.counts.modules,54);
 for(const old of parents.first.complete_source_closure.modules)eq("preserved owner "+old.module,moduleRows.get(old.module),old);
 for(const e of p.complete_source_closure.project_edges)truth("dependency first "+e.from+" -> "+e.to,order.get(e.to)<order.get(e.from));
 eq("own import row",moduleRows.get(p.subject.module).imports,["P196.CarrySwitchOriginalFirstReserveLoss"]);
 eq("own source row",moduleRows.get(p.subject.module).source,p.subject.source);
 eq("own object absent",moduleRows.get(p.subject.module).object,null);
 const oldContracts=[...parents.tail.direct_defining_contracts.contracts,...parents.first.direct_defining_contracts.contracts];
 for(const parent of [parents.tail,parents.first])for(const r of parent.own_declarations)oldContracts.push({...r,module:parent.subject.module,source:parent.subject.source});
 for(const r of p.direct_defining_contracts.contracts){
  const old=oldContracts.find(o=>o.qualified_name===r.qualified_name&&H.equal(o.source,r.source));truth("supplier present "+r.qualified_name,old);
  eq("supplier header "+r.qualified_name,r.full_header,old.full_header);
  eq("supplier body "+r.qualified_name,r.full_declaration,old.full_declaration);
  eq("supplier header hash "+r.qualified_name,H.textPin(r.full_header),r.header_identity);
  eq("supplier body hash "+r.qualified_name,H.textPin(r.full_declaration),r.declaration_identity);
  eq("supplier owner "+r.qualified_name,moduleRows.get(r.module).source,r.source);
 }
 for(const copy of p.literal_private_adapter_copies){
  const old=parents.tail.own_declarations.find(d=>d.name===copy.name);
  const now=p.own_declarations.find(d=>d.name===copy.name);
  eq("adapter literal "+copy.name,now.full_declaration,old.full_declaration);
  eq("adapter stored literal "+copy.name,copy.text,old.full_declaration);
  eq("adapter exact source "+copy.name,copy.source,parents.tail.subject.source);
  eq("adapter stored hash "+copy.name,H.textPin(copy.text),copy.text_identity);
  eq("adapter private "+copy.name,now.visibility,"private");
 }
 const pref=p.own_declarations.find(d=>d.name==="supplied_strict_prefix_stock_phases");
 truth("strict before hypothesis",pref.full_header.includes("(hBefore : ∀ j, j<t →"));
 truth("inclusive final formula",pref.full_header.includes("∀ s k, s+p*k≤t →"));
 const contact=p.own_declarations.find(d=>d.name==="original_first_contact_negative_timer");
 for(const token of ["(n t : Nat)","(hStart : Realizes q L threshold c (2*p+3) n)","(hOne : Realizes q L threshold (iterate profileSuccessor t c) 1 (n+t))","p<t ∧","cycleStockShift c p i<0","((t/p : Nat) : Int)*cycleStockShift c p i"])truth("contact retained "+token,contact.full_header.includes(token));
 eq("count direct contracts",p.direct_defining_contracts.count,p.direct_defining_contracts.contracts.length);
 eq("source status",p.status,"SOURCE_ONLY_UNCOMPILED");
 return {comparisons:checks.length,failures:checks.filter(x=>!x.ok).length,checks};
}
