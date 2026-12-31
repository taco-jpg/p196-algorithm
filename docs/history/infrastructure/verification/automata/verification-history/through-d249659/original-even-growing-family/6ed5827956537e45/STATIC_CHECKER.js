function checkEvenFamily(input,H){
 const {api,units,inverse,work,overlay}=input, rows=[];
 const check=(name,ok,detail)=>rows.push({name,ok:!!ok,...(ok?{}:{detail})});
 const eq=(name,a,b)=>check(name,H.equal(a,b),{actual:a,expected:b});
 const by=new Map(units.map(u=>[u.module,u]));
 eq("units.count",units.length,29);eq("units.unique",by.size,29);
 eq("subject.pin",H.textPin(api.subject.source_text),api.subject.source);
 for(const u of units){
  eq("unit.hash."+u.module,H.textPin(u.source_text),u.source);
  const imports=[...u.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  if(u.imports)eq("unit.imports."+u.module,imports,u.imports);
  for(const im of imports)check("unit.import.resolved."+u.module+"."+im,by.has(im)||im==="Std"||im==="Lean");
 }
 eq("source.sole.own.module",api.subject.module,"P196.OriginalArithmeticGuard.EvenCollarFamily");
 check("source.no.admissions",!/^\s*(?:axiom\b|sorry\b|admit\b)|\bnative_decide\b/m.test(api.subject.source_text));
 check("source.original.imports.only",api.subject.imports.every(x=>!x.includes("W20")));
 eq("own.count",api.own_declarations.length,21);
 eq("own.public",api.own_declarations.filter(d=>d.modifier==="public").length,12);
 eq("own.private",api.own_declarations.filter(d=>d.modifier==="private").length,9);
 for(const d of [...api.own_declarations,...api.direct_defining_contracts]){
  const u=by.get(d.module);check("decl.module."+d.qualified_name,!!u);if(!u)continue;
  eq("decl.source."+d.qualified_name,d.source,u.source);
  eq("decl.header.hash."+d.qualified_name,H.textPin(d.full_header),d.header_identity);
  eq("decl.body.hash."+d.qualified_name,H.textPin(d.full_declaration),d.declaration_identity);
  eq("decl.body.extent."+d.qualified_name,u.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  check("decl.header.literal."+d.qualified_name,d.full_declaration.startsWith(d.full_header));
 }
 eq("contracts.count",api.direct_defining_contracts.length,40);
 eq("contracts.unique",new Set(api.direct_defining_contracts.map(d=>d.qualified_name)).size,40);
 for(const name of ["even_growing_caps_realized","all_even_stocks_realized","even_growing_caps_two_steps"]){
  const d=api.own_declarations.find(d=>d.name===name);
  check("let.header.complete."+name,d.full_header.includes("let w := sourceWord")&&d.full_header.includes("Ready w ∧ G w"));
 }
 const publicDs=api.own_declarations.filter(d=>d.modifier==="public");
 eq("driver.hash",H.textPin(api.public_type_audit.full_driver),api.public_type_audit.driver);
 eq("driver.count",api.public_type_audit.examples.length,12);
 check("driver.namespace",api.public_type_audit.full_driver.includes("namespace "+api.subject.module));
 check("driver.noncomputable",api.public_type_audit.full_driver.includes("noncomputable section"));
 eq("driver.import",[...api.public_type_audit.full_driver.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[api.subject.module]);
 for(let i=0;i<publicDs.length;i++){
  const d=publicDs[i],ex=api.public_type_audit.examples[i];
  eq("driver.name."+i,ex.qualified_name,d.qualified_name);
  eq("driver.source.header."+i,ex.source_header,d.full_header);
  eq("driver.full.type."+i,ex.driver_header,d.full_header.replace(/^(?:def|theorem|lemma|abbrev)\s+\S+/,"example"));
  check("driver.application."+i,ex.application.startsWith(d.name+" "));
  check("driver.literal."+i,api.public_type_audit.full_driver.includes(ex.driver_header+" :=\n  "+ex.application));
 }
 const audits=[...api.subject.source_text.matchAll(/^#print axioms (\S+)$/gm)].map((m,i)=>({index:i,command:m[0],qualified_name:api.subject.module+"."+m[1],expected_output:api.subject.module+"."+m[1]}));
 eq("audits.count",audits.length,11);eq("audits.exact",audits,api.ordered_audits);
 const driverAudits=[...api.public_type_audit.full_driver.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 eq("audits.driver",driverAudits,audits.map(a=>a.expected_output));
 for(const a of audits)check("audit.public."+a.index,publicDs.some(d=>d.qualified_name===a.qualified_name&&d.kind==="theorem"));
 eq("inverse.forward.count",inverse.forward.length,1);eq("inverse.reverse.count",inverse.reverse.length,1);
 eq("inverse.forward.content",inverse.forward[0].content,api.subject.source_text);
 eq("inverse.forward.identity",inverse.forward[0].identity,api.subject.source);
 eq("inverse.reverse.expected",inverse.reverse[0].expected,api.subject.source);
 check("inverse.absent",inverse.before.absent===true);
 eq("work.source",work.source,api.subject.source);
 eq("helpers.count",api.private_helper_reuse.original_declarations.length,5);
 for(const old of api.private_helper_reuse.original_declarations){
  const current=api.own_declarations.find(d=>d.name===old.name);
  eq("helper.literal."+old.name,current.full_declaration,old.full_declaration);
  eq("helper.old.extent."+old.name,by.get(old.module).source_text.slice(old.source_start_utf16,old.source_end_utf16),old.full_declaration);
  check("helper.new.private."+old.name,current.modifier==="private");
 }
 eq("private.imported.aliases",api.private_helper_reuse.imported_private_name,false);
 const p=[],s=[];
 for(const u of units)for(const im of [...u.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))(by.has(im)?p:s).push([u.module,im]);
 eq("graph.project.exact",api.graph.project_edges,p);eq("graph.sdk.exact",api.graph.sdk_edges,s);
 eq("graph.project.count",p.length,39);eq("graph.sdk.count",s.length,1);
 eq("graph.node.count",api.graph.topological_order.length,29);
 eq("graph.node.unique",new Set(api.graph.topological_order).size,29);
 eq("graph.missing",api.graph.missing,[]);eq("graph.cycles",api.graph.cycles,[]);
 const order=new Map(api.graph.topological_order.map((m,i)=>[m,i]));
 for(const [a,b] of p)check("graph.order."+a+"."+b,order.get(b)<order.get(a));
 eq("providers.count",api.current_provider_catalogue.length,27);
 eq("providers.unique",new Set(api.current_provider_catalogue.map(p=>p.module)).size,27);
 for(const p of api.current_provider_catalogue){
  eq("provider.source."+p.module,p.source,by.get(p.module).source);
  check("provider.object."+p.module,!!p.object?.git_blob&&Number.isInteger(p.object.bytes)&&p.object.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256));
  check("provider.status."+p.module,p.status.includes("PASS"));
 }
 for(const p of overlay.current_admissions){
  const current=api.current_provider_catalogue.find(x=>x.module===p.module);
  eq("guard9.source."+p.module,current.source,p.source);
  eq("guard9.object."+p.module,current.object,p.object);
  eq("guard9.receipt."+p.module,current.qualified_receipt,p.qualified_receipt);
  eq("guard9.types."+p.module,current.imported_type_receipt,p.imported_type_receipt);
 }
 eq("pending.count",api.current_pending_prerequisites.length,1);
 eq("pending.module",api.current_pending_prerequisites[0].module,"P196.OriginalArithmeticGuard.OddNearFullAllParity");
 eq("pending.source",api.current_pending_prerequisites[0].source,by.get(api.current_pending_prerequisites[0].module).source);
 check("subject.no.admission",!api.current_provider_catalogue.some(x=>x.module===api.subject.module));
 check("pending.no.admission",!api.current_provider_catalogue.some(x=>x.module===api.current_pending_prerequisites[0].module));
 eq("counts",{own:api.own_declarations.length,public:publicDs.length,audits:audits.length,contracts:api.direct_defining_contracts.length,modules:by.size,providers:api.current_provider_catalogue.length,pending:api.current_pending_prerequisites.length},{own:21,public:12,audits:11,contracts:40,modules:29,providers:27,pending:1});
 eq("execution",{source:api.source_execution,finite:api.finite_search,provider:api.provider_replay,ref:api.ref_actions},{source:0,finite:0,provider:0,ref:0});
 return {schema:"P196_ORIGINAL_EVEN_COLLAR_FAMILY_STATIC_CHECKS_V1",scope:"Exact text, type, graph and immutable metadata only; no Lean or finite arithmetic evaluation.",comparisons:rows.length,findings:rows.filter(x=>!x.ok),rows};
}