function buildWindowPeerBindings(contractPacket,targetPacket,H){
 const c=contractPacket.value,t=targetPacket.value,checks=[];
 const eq=(a,b)=>!!a&&!!b&&a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const ck=(id,pass)=>checks.push({id,pass:!!pass});
 const sourceMap=new Map(c.sources.map(s=>[s.module,s]));
 const docMap=new Map(c.defining_documents.map(d=>[d.module,d]));
 const accepted=new Map(c.accepted_provider_closure.map(d=>[d.module,d]));
 const pending=new Map(c.pending_source_dependencies.map(d=>[d.module,d]));
 ck("contract:whole",eq(H(contractPacket.raw),contractPacket.pin));
 ck("targets:whole",eq(H(targetPacket.raw),targetPacket.pin));
 for(const s of c.sources){
  ck(s.module+":whole",eq(H(s.complete_source),s.source));
  ck(s.module+":imports",JSON.stringify([...s.complete_source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(s.imports));
  ck(s.module+":exports",JSON.stringify([...s.complete_source.matchAll(/^#print axioms (\w+)$/gm)].map(m=>s.namespace+"."+m[1]))===JSON.stringify(s.ordered_public_endpoints));
  const x=t.targets.find(x=>x.module===s.module);
  ck(s.module+":target-source",eq(x?.source,s.source));
  ck(s.module+":target-imports",JSON.stringify(x?.imports)===JSON.stringify(s.imports));
  ck(s.module+":target-endpoints",JSON.stringify(x?.ordered_public_endpoints)===JSON.stringify(s.ordered_public_endpoints));
  ck(s.module+":target-audit",JSON.stringify(x?.ordered_audit_endpoints)===JSON.stringify(s.ordered_public_endpoints));
  ck(s.module+":namespace",s.complete_source.includes("namespace "+s.namespace+"\n")&&s.complete_source.includes("end "+s.namespace));
  for(const d of s.declarations){
   ck(d.qualified_name+":span",s.complete_source.slice(d.start,d.end)===d.complete_text);
   ck(d.qualified_name+":whole",eq(H(d.complete_text),d.complete_pin));
   ck(d.qualified_name+":header",eq(H(d.header),d.header_pin));
  }
 }
 for(const d of c.defining_documents){
  ck(d.module+":defining-source",eq(H(d.complete_source),d.source));
  for(const i of d.selected_interfaces){
   ck(d.module+":"+i.name+":defining-span",d.complete_source.slice(i.exact_start,i.exact_end)===i.complete_text);
   ck(d.module+":"+i.name+":definition-pin",eq(H(i.complete_text),i.complete_pin));
   ck(d.module+":"+i.name+":definition-header",eq(H(i.header),i.header_pin));
  }
  const binding=accepted.get(d.module)||pending.get(d.module)||sourceMap.get(d.module);
  ck(d.module+":provider-binding",eq(binding?.source,d.source));
 }
 for(const x of c.attributed_exact_copies){
  const original=docMap.get(x.module).selected_interfaces.find(i=>i.name===x.original_name);
  const current=c.sources.flatMap(s=>s.declarations).find(i=>i.name===x.current_name);
  ck(x.current_name+":donor-span",original.complete_text===x.original.complete_text);
  ck(x.current_name+":new-span",current.complete_text===x.current.complete_text);
  ck(x.current_name+":exact-renaming",original.complete_text.replace(x.original_name,x.current_name)===current.complete_text);
  ck(x.current_name+":zero-credit",x.novelty===0&&current.visibility==="private");
 }
 for(const [a,b] of c.original_language_projection_chain){
  const span=c.defining_documents.flatMap(d=>d.selected_interfaces).find(i=>i.name===a);
  ck(a+":previous-link",!!span&&new RegExp("previous\\s*:\\s*"+b+"\\b").test(span.complete_text));
 }
 const changes=c.original_record_transforms;
 const body=x=>x.slice(x.indexOf(":=")+2).trim();
 ck("terminal:entire-old-body-retained",body(changes[0].current.complete_text).startsWith(body(changes[0].old.complete_text)+" ∧"));
 ck("terminal:b-one-preserved",changes[0].current.complete_text.includes("(b=1 → BOneIncomingHistory (t-1) K c digits)"));
 const oldHistory=body(changes[1].old.complete_text);
 const newHistory=body(changes[1].current.complete_text);
 ck("history:unchanged-earlier-conjunction",oldHistory.slice(0,oldHistory.indexOf("C2Terminal"))===newHistory.slice(0,newHistory.indexOf("C2Terminal")));
 ck("incoming:whole-old-record",changes[2].current.complete_text.includes("previous : IncomingSeventeenC2BZeroEmittedNine t W L K g d p"));
 for(const d of c.direct_import_bindings){
  const source=sourceMap.get(d.from);
  const binding=accepted.get(d.module)||pending.get(d.module)||sourceMap.get(d.module);
  ck(d.from+"->"+d.module+":direct-binding",source.imports.includes(d.module)&&eq(d.source,binding?.source));
 }
 ck("dependency-order",JSON.stringify(t.targets.map(x=>x.module))===JSON.stringify(c.sources.map(x=>x.module)));
 const bindings={
  schema:"p196.construction.emitted-window.current-bindings.v1",
  complete_contract:contractPacket.pin,original_targets:targetPacket.pin,
  sources:c.sources.map(s=>({module:s.module,namespace:s.namespace,source:s.source,complete_source:s.complete_source,imports:s.imports,ordered_public_endpoints:s.ordered_public_endpoints,declarations:s.declarations})),
  documents:c.defining_documents.map(d=>({module:d.module,source:d.source,status:d.status,accepted_binding:d.accepted_binding,selected_interfaces:d.selected_interfaces})),
  copies:c.attributed_exact_copies,
  record_transforms:c.original_record_transforms,
  original_language_projection_chain:c.original_language_projection_chain,
  direct_import_bindings:c.direct_import_bindings,
  pending_source_dependencies:c.pending_source_dependencies,
  checks,
  counts:{data:checks.length,failed:checks.filter(x=>!x.pass).length,current_sources:c.sources.length,declarations:c.sources.reduce((n,s)=>n+s.declarations.length,0),documents:c.defining_documents.length,selected_interfaces:c.defining_documents.reduce((n,d)=>n+d.selected_interfaces.length,0)}
 };
 return bindings;
}
