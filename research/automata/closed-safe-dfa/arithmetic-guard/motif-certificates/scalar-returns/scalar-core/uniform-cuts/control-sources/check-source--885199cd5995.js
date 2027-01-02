function checkUniformCuts42MeasuredRepair(I,O,H) {
 const checks=[];const ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=H.equal,pin=H.textPin,bytes=s=>H.utf8(s).length,D=I.docs,old=O.docs,S=I.subject;
 ck("current source identity",eq(pin(I.source),S.source));ck("unchanged driver identity",eq(pin(I.driver),S.driver)&&I.driver===O.driver.raw);
 ck("original source identity",eq(pin(O.source.raw),O.subject.source));
 ck("original measured diagnostic identity",eq(pin(I.original_diagnostic),I.original_diagnostic_pin));
 ck("exact two measured sites",I.original_diagnostic.includes(":100:48: error: omega")&&I.original_diagnostic.includes(":157:2: error: dsimp made no progress"));
 const inv=I.source_inverse;ck("whole source inverse before",inv.complete_before_source===O.source.raw&&eq(inv.before_source,O.subject.source));
 ck("whole source inverse after",inv.complete_after_source===I.source&&eq(inv.after_source,S.source));
 let forward=O.source.raw;for(const e of inv.ordered_replacements){
  ck("forward repair exact slice "+e.offset_utf16,forward.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);
  ck("forward repair byte offset "+e.offset_utf16,bytes(forward.slice(0,e.offset_utf16))===e.offset_byte);
  forward=forward.slice(0,e.offset_utf16)+e.after+forward.slice(e.offset_utf16+e.before.length);
 }ck("complete forward inverse",forward===I.source);
 let reverse=I.source;for(const e of [...inv.ordered_replacements].reverse()){ck("reverse repair exact slice "+e.offset_utf16,reverse.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);reverse=reverse.slice(0,e.offset_utf16)+e.before+reverse.slice(e.offset_utf16+e.after.length);}
 ck("complete reverse inverse",reverse===O.source.raw);
 const before=H.contractDeclarations(O.source.raw),after=H.contractDeclarations(I.source);
 ck("all seven declarations retained",before.length===7&&after.length===7);
 const changed=[];for(let j=0;j<7;j++){ck(after[j].name+" header literal",before[j].name===after[j].name&&before[j].full_header===after[j].full_header);if(before[j].full_declaration!==after[j].full_declaration)changed.push(after[j].name);}
 ck("only measured private and public proof bodies changed",eq(changed,["ready_canonical_width","scalar_core_middle_packets_zero_uniform"]));
 ck("explicit positive width projection",I.source.includes("have hw : 0 < width w := hReady.1\n        omega"));
 ck("source ordinary Lean",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(I.source)));
 for(const[k,d]of Object.entries(D))ck(k+" whole document identity",eq(pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]));
 for(const d of D.DECLARATIONS.declarations){
  const p=after.find(x=>x.name===d.name);
  ck(d.name+" complete current declaration",p?.full_declaration===d.full_declaration&&I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck(d.name+" complete current header",p?.full_header===d.full_header);
  ck(d.name+" current source pin",eq(d.source,S.source));
  ck(d.name+" exact header declaration identities",eq(pin(d.full_header),d.header_identity)&&eq(pin(d.full_declaration),d.declaration_identity));
  ck(d.name+" UTF8 declaration extents",bytes(I.source.slice(0,d.source_start_utf16))===d.source_start_byte&&bytes(I.source.slice(0,d.source_end_utf16))===d.source_end_byte);
 }
 for(let j=0;j<D.TYPES.types.length;j++){const t=D.TYPES.types[j],o=old.TYPES.types[j],d=after.find(x=>x.name===t.name);
  for(const k of ["name","qualified_name","complete_source_type","complete_imported_type","complete_imported_example","axiom_audit","example_style","direct_rhs","type_identity","example_identity","driver_start_utf16","driver_end_utf16"])ck(t.name+" literal type field "+k,eq(t[k],o[k]));
  ck(t.name+" current source provenance",eq(t.source,S.source));
  ck(t.name+" complete declaration provenance",I.source.slice(t.source_start_utf16,t.source_end_utf16)===d.full_declaration);
  ck(t.name+" declaration UTF8 range",bytes(I.source.slice(0,t.source_start_utf16))===t.source_start_byte&&bytes(I.source.slice(0,t.source_end_utf16))===t.source_end_byte);
  ck(t.name+" explicit complete source header",t.full_source_header===d.full_header&&I.source.slice(t.source_header_start_utf16,t.source_header_end_utf16)===d.full_header);
  ck(t.name+" explicit header UTF8 range",bytes(I.source.slice(0,t.source_header_start_utf16))===t.source_header_start_byte&&bytes(I.source.slice(0,t.source_header_end_utf16))===t.source_header_end_byte);
  ck(t.name+" complete forall presentation",H.typeFromHeader(d.full_header)===t.complete_imported_type);
  ck(t.name+" actual complete driver example",I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
 }
 const audits=I.source.split("\n").filter(x=>x.startsWith("#print axioms"));
 ck("two unchanged source audits",audits.length===2&&eq(audits,O.source.raw.split("\n").filter(x=>x.startsWith("#print axioms"))));
 ck("complete driver audit order",eq(audits,I.driver.split("\n").filter(x=>x.startsWith("#print axioms")))&&eq(audits,D.TYPES.ordered_axiom_audits.map(x=>"#print axioms "+x)));
 ck("all driver bytes in type packet",D.TYPES.full_driver_utf8===I.driver);
 const providers=I.authority_records.providers.providers,project=new Map(D.CONTRACTS.whole_sources.map(x=>[x.module,x]));
 ck("all whole project suppliers literal",eq(D.CONTRACTS.whole_sources,old.CONTRACTS.whole_sources));
 for(const w of project.values())ck(w.module+" whole source identity",eq(pin(w.full_source_utf8),w.source));
 for(let j=0;j<D.CONTRACTS.contracts.length;j++){const r=D.CONTRACTS.contracts[j],o=old.CONTRACTS.contracts[j],w=project.get(r.module);
  ck(r.qualified_name+" original complete contract retained",eq({...r,qualification:o.qualification},o));
  ck(r.qualified_name+" exact source owner",!!w&&eq(w.source,r.source));
  ck(r.qualified_name+" complete declaration slice",w?.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" full header and identities",r.full_declaration.startsWith(r.full_header)&&eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" byte range",!!w&&bytes(w.full_source_utf8.slice(0,r.source_start_utf16))===r.source_start_byte&&bytes(w.full_source_utf8.slice(0,r.source_end_utf16))===r.source_end_byte);
  const q=r.qualification;if(q.status==="QUALIFIED_ACTUAL211"){const p=providers[q.provider_index];ck(r.qualified_name+" exact current supplier row",q.path[0]==="providers"&&q.path[1]===q.provider_index&&p?.module===r.module&&eq(p.source,r.source)&&eq(p.object,q.object));}
  else if(q.module==="P196.OriginalMotifScalarCoreMiddlePacket")ck(r.qualified_name+" exact reviewed Middle pending",eq(q,D.QUALIFICATION.pending_imports[0])&&eq(q.source,r.source));
  else ck(r.qualified_name+" exact external private donor only",r.private&&q.status==="LITERAL_LOCAL_ADAPTER_DONOR_NATIVE_PENDING_NOT_IMPORTED"&&eq(q,o.qualification)&&eq(q.source,r.source));
 }
 ck("SDK all rows literal",eq(D.SDK.contracts,old.SDK.contracts));ck("SDK whole sources literal",eq(D.SDK.whole_sources,old.SDK.whole_sources));
 ck("SDK generated owner bindings literal",eq(D.SDK.generated_declaration_bindings,old.SDK.generated_declaration_bindings));
 const sdk=new Map(D.SDK.whole_sources.map(x=>[x.module,x]));
 for(const w of sdk.values())ck(w.module+" whole official source identity",eq(pin(w.full_source_utf8),w.source));
 for(const r of D.SDK.contracts){const w=sdk.get(r.module);
  ck(r.qualified_name+" official exact owner",!!w&&eq(w.source,r.source));
  ck(r.qualified_name+" full official declaration",w?.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.qualified_name+" full official header",r.full_declaration.startsWith(r.full_header));
  ck(r.qualified_name+" header and body digests",eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" official byte extents",!!w&&bytes(w.full_source_utf8.slice(0,r.source_start_utf16))===r.source_start_byte&&bytes(w.full_source_utf8.slice(0,r.source_end_utf16))===r.source_end_byte);
 }
 for(const g of D.SDK.generated_declaration_bindings){const r=D.SDK.contracts[g.contract_index];ck(g.name+" exact generated owner index",!!r&&(r.name===g.owner||r.qualified_name===g.owner)&&eq(r.source,g.source)&&r.full_header===g.owner_header);}
 const nodes=new Map(D.CLOSURE.nodes.map(n=>[n.module,n])),order=D.CLOSURE.topological_order;
 ck("same complete import cone",eq(D.CLOSURE.nodes.map(n=>n.module),old.CLOSURE.nodes.map(n=>n.module))&&nodes.size===43);
 ck("all project edges unchanged",eq(D.CLOSURE.edges,old.CLOSURE.edges)&&eq(D.CLOSURE.standard_edges,old.CLOSURE.standard_edges)&&eq(order,old.CLOSURE.topological_order));
 for(const n of nodes.values()){
  ck(n.module+" whole closure source identity",eq(pin(n.full_source_utf8),n.source));
  const imports=n.full_source_utf8.split("\n").filter(x=>/^import\s/.test(x)).flatMap(x=>x.replace(/^import\s+/,"").trim().split(/\s+/));
  ck(n.module+" exact literal imports",eq(imports,n.imports));
  for(const m of imports.filter(x=>x.startsWith("P196.")))ck(n.module+" -> "+m,nodes.has(m)&&order.indexOf(m)<order.indexOf(n.module));
  const q=n.qualification;
  if(n.module===S.module)ck("own source remains uncompiled",n.status==="SOURCE_ONLY_UNCOMPILED"&&n.object===null&&eq(n.source,S.source));
  else if(q.status==="QUALIFIED_ACTUAL211"){const p=providers[q.provider_index];ck(n.module+" exact actual211 source object owner",q.path[0]==="providers"&&q.path[1]===q.provider_index&&p?.module===n.module&&eq(p.source,n.source)&&eq(p.object,n.object));}
  else ck(n.module+" exact only Middle pending",n.module==="P196.OriginalMotifScalarCoreMiddlePacket"&&eq(q,D.QUALIFICATION.pending_imports[0])&&n.object===null);
 }
 ck("41 qualified one pending closure",D.CLOSURE.counts.qualified_parents===41&&D.CLOSURE.counts.pending_parents===1);
 for(const q of D.QUALIFICATION.qualified_imports){const p=providers[q.qualification.provider_index];ck(q.module+" complete provider row literal",eq(q.complete_provider_record,p)&&eq(q.source,p.source)&&eq(q.object,p.object));}
 for(const[k,p]of Object.entries(I.authority))ck(k+" full authority identity",eq(pin(JSON.stringify(I.authority_records[k],null,2)+"\n"),p));
 ck("actual211 provider count",providers.length===211);
 ck("historical actual208 prefix retained",eq(providers.slice(0,208),JSON.parse(O.authority_records.providers.raw).providers));
 ck("same reviewed Middle parent",I.parents.length===1&&I.parents[0].module==="P196.OriginalMotifScalarCoreMiddlePacket"&&eq(I.parents[0],O.parents.find(p=>p.module===I.parents[0].module)));
 for(const group of ["literal_private_adapters","external_literal_private_adapters"]){for(const r of D.REUSE[group]){
  ck(r.name+" complete donor owner",eq(pin(r.whole_source_utf8),r.source));
  ck(r.name+" literal donor declaration",r.old_declaration.full_declaration===r.new_declaration.full_declaration&&after.some(d=>d.name===r.name&&d.full_declaration===r.new_declaration.full_declaration));
 }}
 ck("direct supplier reuse remains literal",eq(D.REUSE.direct_public_uses,old.REUSE.direct_public_uses));
 ck("historical body review untouched",eq(D.BODY_REVIEW,old.BODY_REVIEW));
 ck("whole fresh repaired source addition",D.ADDITION.before===old.ADDITION.before&&D.ADDITION.after===I.source);
 ck("source packet exact source driver",D.SOURCE_PACKET.full_source_utf8===I.source&&D.SOURCE_PACKET.full_driver_utf8===I.driver);
 return {schema:"P196_MEASURED_SOURCE_TYPE_METADATA_CHECKS_V1",status:"STATIC_ONLY_NO_LEAN_EXECUTION",subject:S,comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),counts:{headers_unchanged:7,other_declarations_unchanged:5,public_types:2,audits:2,qualified_parents:41,pending_parents:1},execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,original_endpoint_requests:0}};
}