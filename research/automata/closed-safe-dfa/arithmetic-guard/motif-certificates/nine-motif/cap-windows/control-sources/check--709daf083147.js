function audit(input, rawByBlob, H) {
 const checks=[],findings=[];
 function eq(label,a,b){const ok=H.equal(a,b);checks.push({label,ok});if(!ok)findings.push({label,expected:b,actual:a});}
 function yes(label,v){eq(label,!!v,true);}
 const docs={};
 for(const [k,p] of Object.entries(input.documents)){const raw=rawByBlob[p.git_blob];yes("document present "+k,typeof raw==="string");if(typeof raw!=="string")continue;eq("document hash "+k,H.textPin(raw),p);docs[k]=/^(SOURCE|DRIVER|HASH_HELPER|DIAGNOSTIC)$/.test(k)?raw:JSON.parse(raw);}
 const source=docs.SOURCE,driver=docs.DRIVER,decl=docs.DECLARATIONS,type=docs.TYPES,contracts=docs.CONTRACTS,sdk=docs.SDK,graph=docs.CLOSURE,providers=docs.PROVIDERS.providers;
 const srcPin=input.documents.SOURCE,driverPin=input.documents.DRIVER;
 const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("source driver audit order",audits(source),audits(driver));eq("type packet audits",type.ordered_axiom_audits,audits(source));eq("seven audits",audits(source).length,7);
 yes("source gate forbidden proof tokens absent",!/\b(sorry|admit|unsafe|axiom|native_decide)\b/.test(source));
 yes("driver gate forbidden proof tokens absent",!/\b(sorry|admit|unsafe|axiom|native_decide)\b/.test(driver));
 eq("own declarations",decl.declarations.length,17);eq("private declarations",decl.declarations.filter(x=>x.private).length,10);eq("types",type.types.length,7);
 function checkDeclaration(prefix,r,raw){
  eq(prefix+" complete declaration slice",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  if(r.source_start_byte!==undefined)eq(prefix+" start byte",H.utf8(raw.slice(0,r.source_start_utf16)).length,r.source_start_byte);
  if(r.source_end_byte!==undefined)eq(prefix+" end byte",H.utf8(raw.slice(0,r.source_end_utf16)).length,r.source_end_byte);
  eq(prefix+" declaration identity",H.textPin(r.full_declaration),r.declaration_identity);
  eq(prefix+" header identity",H.textPin(r.full_header),r.header_identity);
  yes(prefix+" complete header literal start",r.full_declaration.startsWith(r.full_header));
 }
 for(const r of decl.declarations){checkDeclaration("own "+r.name,r,source);eq("own source "+r.name,r.source,srcPin);}
 for(const t of type.types){
  const r=decl.declarations.find(x=>x.qualified_name===t.qualified_name);
  yes("public declaration "+t.name,r&&!r.private);eq("full source type "+t.name,t.complete_source_type,r.full_header);
  eq("type source slice "+t.name,source.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
  eq("type start byte "+t.name,H.utf8(source.slice(0,t.source_start_utf16)).length,t.source_start_byte);
  eq("type end byte "+t.name,H.utf8(source.slice(0,t.source_end_utf16)).length,t.source_end_byte);
  eq("full driver example "+t.name,driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  eq("driver start byte "+t.name,H.utf8(driver.slice(0,t.driver_start_utf16)).length,t.driver_start_byte);
  eq("driver end byte "+t.name,H.utf8(driver.slice(0,t.driver_end_utf16)).length,t.driver_end_byte);
  eq("type identity "+t.name,H.textPin(t.complete_imported_type),t.type_identity);eq("example identity "+t.name,H.textPin(t.complete_imported_example),t.example_identity);
  const h=t.complete_imported_example.split(":=")[0].trimEnd();eq("driver header "+t.name,h,t.complete_driver_type_header);
  if(r.kind==="theorem")eq("all quantified source/driver tokens "+t.name,h.slice("example".length).trim(),r.full_header.slice(("theorem "+r.name).length).trim());
 }
 const arrows=["Frame → Nat","List Nat → Nat","List Nat → List Nat","Nat → List Nat → Int"];
 for(let i=0;i<4;i++)eq("definition full arrow "+i,type.types[i].complete_imported_type,arrows[i]);
 eq("graph nodes",graph.nodes.length,30);eq("qualified nodes",graph.nodes.filter(n=>n.qualification).length,29);
 const qcheck=(label,mod,src,obj,q)=>{
  const path=q.path,ix=path[1];eq(label+" authority",q.document||q.authority,input.documents.PROVIDERS);eq(label+" row selector root",path[0],"providers");
  yes(label+" row nonnegative",Number.isInteger(ix)&&ix>=0);eq(label+" module",providers[ix]?.module,mod);
  eq(label+" full row",q.record||q.complete_original_scope,providers[ix]);eq(label+" source",providers[ix]?.source,src);if(obj)eq(label+" object",providers[ix]?.object,obj);
 };
 const names=new Set(graph.nodes.map(n=>n.module));
 for(const n of graph.nodes){
  eq("graph source "+n.module,H.textPin(n.full_source_utf8),n.source);
  const imports=[...n.full_source_utf8.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));eq("literal imports "+n.module,imports,n.imports);
  if(n.qualification)qcheck("graph "+n.module,n.module,n.source,n.object,n.qualification);
  else {eq("only own source uncompiled",n.module,input.module);eq("own graph source",n.source,srcPin);eq("own no object",n.object,null);}
  for(const p of imports)if(p.startsWith("P196.")){yes("project parent included "+n.module+" -> "+p,names.has(p));yes("parent topo "+n.module+" -> "+p,graph.topological_order.indexOf(p)<graph.topological_order.indexOf(n.module));}
 }
 eq("whole project owners",contracts.whole_sources.length,9);eq("project contracts",contracts.contracts.length,25);
 for(const s of contracts.whole_sources){eq("project whole hash "+s.module,H.textPin(s.full_source_utf8),s.source);qcheck("owner "+s.module,s.module,s.source,null,s.qualification);}
 for(const r of contracts.contracts){const s=contracts.whole_sources.find(s=>s.module===r.module);yes("contract whole owner "+r.qualified_name,!!s);if(s)checkDeclaration("contract "+r.qualified_name,r,s.full_source_utf8);qcheck("contract "+r.qualified_name,r.module,r.source,null,r.current_qualification);}
 eq("literal donor count",docs.REUSE.private_adapters.length,5);
 for(const d of docs.REUSE.private_adapters){const own=decl.declarations.find(r=>r.name===d.local_name),parent=contracts.contracts.find(r=>r.qualified_name===d.donor);eq("literal body "+d.local_name,own.full_declaration,parent.full_declaration);eq("reuse full body "+d.local_name,d.full_declaration,own.full_declaration);yes("private donor marked "+d.local_name,parent.private&&parent.visibility==="PRIVATE_LITERAL_DONOR_ONLY");}
 yes("Signs donor outside import graph",!names.has("P196.OriginalMotifNineReturnSigns"));
 eq("SDK count",sdk.contracts.length,38);eq("SDK source count",sdk.whole_sources.length,11);
 for(const s of sdk.whole_sources){eq("SDK whole hash "+s.module,H.textPin(s.full_source_utf8),s.source);yes("official SDK URL "+s.module,(s.official_url.startsWith("https://github.com/leanprover/lean4/blob/v4.19.0/") || s.official_url.startsWith("https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/")));}
 for(const r of sdk.contracts){const s=sdk.whole_sources.find(s=>s.module===r.module);yes("SDK owner "+r.qualified_name,!!s);if(s)checkDeclaration("SDK "+r.qualified_name,r,s.full_source_utf8);}
 eq("inherited SDK thirty contracts literal",sdk.contracts.slice(0,30),docs.OLD_SDK.contracts);
 eq("inherited SDK whole official sources literal",sdk.whole_sources,docs.OLD_SDK.whole_sources);
 eq("SDK anonymous defining instances",sdk.anonymous_defining_instances.length,2);
 for(const r of sdk.anonymous_defining_instances){const s=sdk.whole_sources.find(s=>s.module===r.module);yes("anonymous SDK owner "+r.qualified_name,!!s);if(s)checkDeclaration("anonymous SDK "+r.qualified_name,r,s.full_source_utf8);}
 const inv=docs.SOURCE_INVERSE;eq("inverse before hash",H.textPin(inv.before_utf8),inv.before);eq("inverse after hash",H.textPin(inv.after_utf8),inv.after);eq("inverse after source",inv.after_utf8,source);
 let f=inv.before_utf8;for(const e of inv.ordered_edits){eq("inverse forward "+e.at_utf16,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("inverse forward complete",f,source);
 let b=source;for(const e of [...inv.ordered_edits].reverse()){eq("inverse reverse "+e.at_utf16,b.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}eq("inverse reverse complete",b,inv.before_utf8);
 eq("whole addition source",docs.ADDITION.full_after_utf8,source);eq("whole addition driver",docs.ADDITION.full_driver_utf8,driver);eq("source packet source",docs.SOURCE_PACKET.subject.full_source_utf8,source);eq("source packet driver",docs.SOURCE_PACKET.subject.full_driver_utf8,driver);
 eq("current authority",graph.current_authority,docs.QUALIFICATION.current_authority);eq("qualified rows",docs.QUALIFICATION.qualified_parent_rows.length,29);
 const main=decl.declarations.find(r=>r.name==="nine_cap_window_sound").full_header;
 for(const fragment of ["PairPath u (a.right.drop K) Z e.finish","Terminal e.finish a.center","b.center = terminalCenter e.finish a.center","u.high ≤ 1","u.overflow = e.overflow","observedCore Y = [] →","e.rightAdded - observedNines Y","observedWeight e.overflow Y ≤ 1"])yes("scope literal "+fragment,main.includes(fragment));

 eq("exact195 provider count",providers.length,195);
 eq("first192 provider rows retained",providers.slice(0,192),docs.PREVIOUS_PROVIDERS.providers);
 yes("measured Native37 diagnostic exact atom",docs.DIAGNOSTIC.includes("Int.ofNat ((q + t.high) % 10)")&&docs.DIAGNOSTIC.includes("143:20: error: omega"));
 eq("one exact source change",inv.ordered_edits.length,1);
 eq("exact measured old proof site",inv.ordered_edits[0].before,"      (q + t.high) % 10 ≤ 9\n    constructor <;> omega");
 eq("exact explicit nonnegative successor",inv.ordered_edits[0].after,"      (q + t.high) % 10 ≤ 9\n    have hNonneg : (0 : Int) ≤ Int.ofNat ((q + t.high) % 10) := by\n      change Int.NonNeg (Int.ofNat ((q + t.high) % 10))\n      exact Int.NonNeg.mk _\n    constructor <;> omega");
 const nn=sdk.contracts.find(r=>r.qualified_name==="Int.NonNeg");
 yes("public NonNeg defining constructor",!!nn&&nn.full_declaration.includes("| mk (n : Nat) : NonNeg (ofNat n)"));
 yes("public NonNeg constructor binding",sdk.generated_constructor_bindings.some(r=>r.name==="Int.NonNeg.mk"&&r.defining_inductive==="Int.NonNeg"));
 for(const d of decl.declarations){const prior=docs.OLD_DECLARATIONS.declarations.find(x=>x.name===d.name);
  eq("retained header "+d.name,d.full_header,prior.full_header);
  if(d.name!=="transition_delay_bounds")eq("retained body "+d.name,d.full_declaration,prior.full_declaration);
 }
 for(const t of type.types){const prior=docs.OLD_TYPES.types.find(x=>x.name===t.name);
  eq("retained full type "+t.name,t.complete_imported_type,prior.complete_imported_type);
  eq("retained driver example "+t.name,t.complete_imported_example,prior.complete_imported_example);
  eq("retained public statement "+t.name,t.complete_source_type,prior.complete_source_type);
 }
 const edge=contracts.contracts.find(x=>x.qualified_name==="P196.OriginalMotifCertificate.MotifEdge");
 yes("literal original center field orientation",edge.full_declaration.includes("center_layout : terminalCenter finish a.center = b.center"));
 yes("public equality retains reversed orientation",main.includes("b.center = terminalCenter e.finish a.center"));
 yes("proof supplies exact Eq.symm argument",source.includes("e.terminal, e.center_layout.symm, hobs.1"));
 return {schema:"p196.reproducible-static-checks.v1",subject:{source:srcPin,driver:driverPin},comparisons:checks.length,findings,checks,counts:{declarations:17,types:7,audits:7,project_contracts:25,SDK_contracts:38,qualified_parents:29,own_uncompiled:1},execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0},scope:"Exact byte/type/owner checks only; no Lean elaboration or kernel evaluation is claimed."};
}
