function checkFixedContacts(H,I){
 const checks=[]; const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}); const ok=(name,x)=>eq(name,!!x,true);
 const {source,driver,sourcePin,driverPin,declarations,types,audits,contracts,closure,parentAPI,parentClosure,profileSource,profilePin,copies,inverse}=I;
 eq("source identity",H.textPin(source),sourcePin);eq("driver identity",H.textPin(driver),driverPin);
 eq("seven declarations",declarations.length,7);eq("five private helpers",declarations.filter(x=>x.visibility==="private").length,5);eq("two public types",types.length,2);eq("two ordered audits",audits.length,2);
 eq("one direct project import",Array.from(source.matchAll(/^import (P196\.[^\n]+)$/gm),m=>m[1]),["P196.CarrySwitchOriginalMixedContacts"]);
 ok("no unchecked proof placeholders",!/\b(?:sorry|admit|native_decide)\b/.test(source));ok("no new axiom declaration",!/^(?:private )?axiom\b/m.test(source));
 for(const [i,d] of declarations.entries()){
  eq("declaration "+i+" source",d.source,sourcePin);
  eq("declaration "+i+" whole slice",source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq("declaration "+i+" header slice",source.slice(d.source_start_utf16,d.source_start_utf16+d.full_header.length),d.full_header);
  eq("declaration "+i+" whole hash",H.textPin(d.full_declaration),d.declaration_identity);
  eq("declaration "+i+" header hash",H.textPin(d.full_header),d.header_identity);
  eq("declaration "+i+" qualified namespace",d.qualified_name,"N152CarrySeparation.CarrySwitchOriginalFixedContacts."+d.name);
 }
 for(const [i,t] of types.entries()){
  const d=declarations[t.source_declaration_path[1]];
  eq("type "+i+" header",t.full_header,d.full_header);eq("type "+i+" full quantified type",t.full_type,d.full_type);
  eq("type "+i+" source",t.source,sourcePin);eq("type "+i+" driver",t.driver,driverPin);
  eq("type "+i+" example slice",driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);
  eq("type "+i+" example hash",H.textPin(t.full_imported_example),t.example_identity);
  const expected=d.full_header.replace(new RegExp("^(?:def|theorem) "+d.name),"example")+" := by\n  exact "+d.name+" "+d.explicit_arguments.join(" ");
  eq("type "+i+" exact imported rendering",t.full_imported_example,expected);
 }
 eq("source audit order",Array.from(source.matchAll(/^#print axioms (.+)$/gm),m=>"N152CarrySeparation.CarrySwitchOriginalFixedContacts."+m[1]),audits);
 eq("driver audit order",Array.from(driver.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),audits);
 ok("driver child namespace",driver.includes("namespace N152CarrySeparation.CarrySwitchOriginalFixedContacts.ImportedPublicTypes\n"));
 ok("driver noncomputable scope",driver.includes("noncomputable section\n"));
 eq("four literal credited copies",copies.length,4);
 for(const c of copies){
  const pd=parentAPI.own_declarations[c.parent_declaration_path[1]],d=declarations.find(x=>x.name===c.name);
  eq("copy "+c.name+" parent source",c.parent_source,parentAPI.subject.source);eq("copy "+c.name+" full identity",c.full_declaration,pd.full_declaration);
  eq("copy "+c.name+" current declaration",c.full_declaration,d.full_declaration);eq("copy "+c.name+" hash",H.textPin(c.full_declaration),c.identity);
  eq("copy "+c.name+" parent span",c.parent_span,[pd.source_start_utf16,pd.source_end_utf16]);eq("copy "+c.name+" current span",c.current_span,[d.source_start_utf16,d.source_end_utf16]);
 }
 eq("thirty-six direct contracts",contracts.length,36);
 for(const [i,c] of contracts.entries()){
  eq("contract "+i+" header identity",H.textPin(c.full_header),c.header_identity);
  eq("contract "+i+" whole identity",H.textPin(c.full_declaration),c.declaration_identity);
  const r=c.current_parent_reference;
  if(r?.path[0]==="direct_defining_contracts"){
   const pc=parentAPI.direct_defining_contracts.contracts[r.path[2]];
   for(const k of ["module","name","source","source_start_utf16","source_end_utf16","full_header","full_declaration"])eq("contract "+i+" inherited "+k,c[k],pc[k]);
  } else if(c.module==="P196.CarrySwitchCofinalProfile"&&["Live","Downward","live_finite_choice"].includes(c.name)){
   eq("contract "+i+" accepted source",c.source,profilePin);
   eq("contract "+i+" exact supplier slice",profileSource.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  } else if(c.name==="original_cofinal_mixed_first_contacts"){
   const pd=parentAPI.own_declarations[r.path[1]];
   eq("contract "+i+" exact parent theorem",c.full_declaration,pd.full_declaration);eq("contract "+i+" parent source",c.source,parentAPI.subject.source);
  } else ok("contract "+i+" known binding",false);
 }
 eq("accepted finite-choice supplier hash",H.textPin(profileSource),profilePin);
 eq("fifty-nine graph nodes",closure.modules.length,59);
 eq("all fifty-eight inherited rows literal",closure.modules.slice(0,-1),parentClosure.modules);
 eq("own graph source",closure.modules.at(-1).source,sourcePin);eq("own graph text",closure.modules.at(-1).full_source_utf8,source);
 eq("graph dependency order",closure.topological_order,[...parentClosure.topological_order,"P196.CarrySwitchOriginalFixedContacts"]);
 eq("graph edges",closure.project_edges,[...parentClosure.project_edges,{from:"P196.CarrySwitchOriginalFixedContacts",to:"P196.CarrySwitchOriginalMixedContacts"}]);
 const positions=new Map(closure.topological_order.map((x,i)=>[x,i]));
 eq("all graph nodes unique",new Set(closure.modules.map(x=>x.module)).size,59);
 for(const e of closure.project_edges)ok("topology "+e.from+" -> "+e.to,positions.has(e.from)&&positions.has(e.to)&&positions.get(e.to)<positions.get(e.from));
 for(const [i,m] of closure.modules.entries()){
  eq("module "+i+" dependency list",closure.project_edges.filter(e=>e.from===m.module).map(e=>e.to).sort(),m.imports.filter(x=>x.startsWith("P196.")).sort());
  if(m.full_source_utf8)eq("module "+i+" embedded text identity",H.textPin(m.full_source_utf8),m.source);
 }
 eq("original provider count preserved",closure.counts.original_qualified_provider_rows,parentClosure.counts.original_qualified_provider_rows);
 eq("affine carrier gap count preserved",closure.counts.affine_carrier_gaps,5);
 eq("one new source-only node",closure.counts.source_only_rows_including_subject,parentClosure.counts.source_only_rows_including_subject+1);
 eq("historical control qualification",closure.control_status_qualification.status,"OLD_CONTROL_CLOSURE_BLOCKED_SUPERSEDED_BEFORE_ACTIVATION");
 eq("no active historical control interface","current_guard27_interface" in closure,false);
 eq("addition inverse two files",inverse.files.length,2);
 for(const [i,f] of inverse.files.entries()){
  eq("inverse "+i+" empty before",f.before_utf8,"");eq("inverse "+i+" before hash",H.textPin(f.before_utf8),f.before_identity);
  eq("inverse "+i+" complete after",f.after_utf8,i===0?source:driver);eq("inverse "+i+" after hash",H.textPin(f.after_utf8),f.after_identity);
  eq("inverse "+i+" added existence",[f.before_exists,f.after_exists],[false,true]);
 }
 eq("three existing finite-choice applications",(source.match(/\n    live_finite_choice /g)||[]).length,3);
 ok("separate reserve and time at final application",source.includes("hLiveV (max H T)"));
 ok("retains same actual contact core",source.includes("FixedContactCore q L threshold c p i0 g r i v n t"));
 ok("retains exact value and phase",source.includes("actualStock q L c n t i=v")&&source.includes("t%p=r"));
 return {schema:"P196_ORIGINAL_FIXED_CONTACTS_STATIC_CHECKS_V1",scope:"Source text, exact complete types, inherited literal contracts, dependency identities and current qualifications only. No Lean/source/provider/native execution.",count:checks.length,failed:checks.filter(x=>!x.pass),checks};
}
