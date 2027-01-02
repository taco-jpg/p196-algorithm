function checkReturnedScalarCapPhasePacket(I,H){
 const c=[],ck=(name,ok)=>c.push({name,ok:!!ok}),eq=H.equal,pin=H.textPin,B=s=>H.utf8(s).length,D=I.documents;
 const source=I.source.raw,driver=I.driver.raw,ds=H.contractDeclarations(source);
 ck("complete original Root source identity",eq(pin(source),I.source.pin)&&eq(I.subject.source,I.source.pin));
 ck("complete original Root driver identity",eq(pin(driver),I.driver.pin)&&eq(I.subject.driver,I.driver.pin));
 ck("ordinary Lean source",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(H.maskLean(source)));
 ck("exact original source packet",JSON.parse(I.source_packet.raw).source?.git_blob===I.source.pin.git_blob||I.source_packet.raw.includes(I.source.pin.git_blob));
 ck("exact two source declarations",ds.length===2&&D.DECLARATIONS.declarations.length===2);
 for(const d of D.DECLARATIONS.declarations){const x=ds.find(q=>q.name===d.name);ck(d.name+" complete exact header and body",!!x&&x.full_header===d.full_header&&x.full_declaration===d.full_declaration);ck(d.name+" UTF16 extent",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck(d.name+" UTF8 extent",B(source.slice(0,d.source_start_utf16))===d.source_start_byte&&B(source.slice(0,d.source_end_utf16))===d.source_end_byte);ck(d.name+" complete identities",eq(pin(d.full_header),d.header_identity)&&eq(pin(d.full_declaration),d.declaration_identity)&&eq(d.source,I.source.pin));}
 const t=D.TYPES.types[0],d=D.DECLARATIONS.declarations.find(x=>x.name===t.name);
 ck("one complete public type",D.TYPES.types.length===1&&D.DECLARATIONS.declarations.filter(x=>!x.private).length===1);
 ck("complete source type",t.complete_source_type===d.full_header);
 ck("complete quantified imported type",t.complete_imported_type===H.typeFromHeader(d.full_header)&&eq(pin(t.complete_imported_type),t.type_identity));
 ck("complete literal bound imported example",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example&&eq(pin(t.complete_imported_example),t.example_identity));
 const eh=t.complete_imported_example.slice(0,t.complete_imported_example.indexOf(" :=\n"));
 ck("all actual binder and result text preserved",eh===d.full_header.replace("theorem "+d.name,"example"));
 ck("complete theorem application",t.complete_imported_example.endsWith(t.qualified_name+"\n    p hp f e hreturn hinitial"));
 ck("current exact own type source",eq(t.source,I.source.pin)&&source.slice(t.source_start_utf16,t.source_end_utf16)===d.full_header);
 ck("current exact own type byte extent",B(source.slice(0,t.source_start_utf16))===t.source_start_byte&&B(source.slice(0,t.source_end_utf16))===t.source_end_byte);
 const au=source.split("\n").filter(s=>s.startsWith("#print axioms"));
 ck("one literal source and driver audit",au.length===1&&eq(au,driver.split("\n").filter(s=>s.startsWith("#print axioms")))&&eq(au,D.TYPES.ordered_axiom_audits));
 for(const[k,doc]of Object.entries(D))ck(k+" complete immutable metadata",eq(pin(JSON.stringify(doc,null,2)+"\n"),I.document_pins[k]));
 const graph=D.CLOSURE,ns=new Map(graph.nodes.map(n=>[n.module,n])),providers=JSON.parse(I.providers.raw).providers;
 ck("complete actual214 authority",providers.length===214&&eq(pin(I.providers.raw),I.providers.pin));
 ck("all55 modules unique",ns.size===55&&graph.nodes.length===55);
 const pos=new Map(graph.topological_order.map((n,j)=>[n,j]));
 for(const n of graph.nodes){
  ck(n.module+" whole source identity",eq(pin(n.full_source_utf8),n.source));
  const imports=[...n.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  ck(n.module+" literal imports",eq(imports,n.imports));
  for(const dep of imports)if(ns.has(dep))ck(n.module+" topological "+dep,pos.get(dep)<pos.get(n.module));
  if(n.object){const q=n.qualification,p=providers[q.provider_index];ck(n.module+" exact qualified owner locator",q.path==="providers["+q.provider_index+"]"&&p?.module===n.module&&eq(q.authority,I.providers.pin));ck(n.module+" exact qualified source and object",eq(p?.source,n.source)&&eq(p?.object,n.object)&&eq(q.source,n.source)&&eq(q.object,n.object));}
  else if(n.module!==I.subject.module){const p=graph.reviewed_pending_parents.find(x=>x.module===n.module);ck(n.module+" exact reviewed pending source",!!p&&eq(p.source,n.source)&&eq(p.API,n.qualification.API)&&eq(p.peer,n.qualification.peer)&&n.status===p.status);}
 }
 ck("own fresh source stays unqualified",ns.get(I.subject.module).object===null&&ns.get(I.subject.module).status==="SOURCE_ONLY_UNCOMPILED");
 ck("exact full cone counts",graph.nodes.filter(n=>n.object).length===48&&graph.reviewed_pending_parents.length===6&&graph.counts.qualified_parents===48&&graph.counts.pending_parents===6);
 ck("qualified whole rows complete",D.QUALIFICATION.bindings.length===48);
 for(const b of D.QUALIFICATION.bindings)ck(b.module+" full actual214 row",eq(b.record,providers[b.qualification.provider_index])&&eq(b.qualification,ns.get(b.module).qualification));
 const os=new Map(D.CONTRACTS.whole_sources.map(o=>[o.module,o]));
 for(const o of os.values())ck(o.module+" complete project owner",eq(pin(o.full_source_utf8),o.source)&&o.full_source_utf8===ns.get(o.module).full_source_utf8&&eq(o.current_qualification,ns.get(o.module).qualification));
 for(const r of D.CONTRACTS.contracts){
  const o=os.get(r.module),src=o.full_source_utf8;
  ck(r.qualified_name+" public callable contract",r.private===false&&["PUBLIC","PUBLIC_IMPORTED","public"].includes(r.visibility)&&eq(r.source,o.source));
  ck(r.qualified_name+" whole declaration extent",src.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&r.full_declaration.startsWith(r.full_header));
  ck(r.qualified_name+" full declaration bytes",B(src.slice(0,r.source_start_utf16))===r.source_start_byte&&B(src.slice(0,r.source_end_utf16))===r.source_end_byte);
  ck(r.qualified_name+" full header/body identities",eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));
  ck(r.qualified_name+" current complete owner qualification",eq(r.current_qualification,ns.get(r.module).qualification));
  if(r.module==="P196.OriginalMotifScalarSingleStockCaps")ck(r.name+" complete let-bound result",/\blet\s+\w+\s*:=/.test(r.full_header)&&r.full_declaration.slice(r.full_header.length).startsWith(" := by"));
 }
 const so=new Map(D.SDK.whole_sources.map(o=>[o.source.git_blob,o]));
 for(const o of so.values())ck(o.module+" exact official whole owner",eq(pin(o.full_source_utf8),o.source)&&o.official_url.includes("/v4.19.0/"));
 for(const r of D.SDK.contracts){const o=so.get(r.source.git_blob);ck(r.qualified_name+" exact complete SDK declaration",!!o&&o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&r.full_declaration.startsWith(r.full_header));ck(r.qualified_name+" exact SDK header/body identities",eq(pin(r.full_header),r.header_identity)&&eq(pin(r.full_declaration),r.declaration_identity));ck(r.qualified_name+" exact SDK byte extents",B(o.full_source_utf8.slice(0,r.source_start_utf16))===r.source_start_byte&&B(o.full_source_utf8.slice(0,r.source_end_utf16))===r.source_end_byte);}
 for(const b of D.SDK.generated_declaration_bindings){const r=D.SDK.contracts[b.contract_index];ck(b.name+" actual generated owner",!!r&&r.qualified_name===b.owner&&eq(r.source,b.source)&&r.full_header===b.owner_header);}
 ck("no private donor duplication",D.REUSE.private_literal_donors.length===0&&D.REUSE.public_endpoint_reuse.length===4);
 ck("literal full source addition",D.ADDITION.after.full_source_utf8===source&&eq(D.ADDITION.after.source,I.source.pin)&&D.ADDITION.before.full_source_utf8==="");
 for(const p of I.parents){
  const a=JSON.parse(p.API.raw),r=JSON.parse(p.peer.raw),n=ns.get(p.binding.module);
  ck(p.binding.module+" complete parent API identity",eq(pin(p.API.raw),p.API.pin)&&eq(a.subject.source,p.binding.source));
  ck(p.binding.module+" complete closed parent peer",r.status===p.binding.status&&["CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE","CLOSED_STATIC_COMPLETE_API_NATIVE_PENDING"].includes(r.status)&&r.findings.length===0&&eq(r.subject.source,p.binding.source)&&eq(r.subject.driver,p.binding.driver)&&eq(r.subject.API,p.binding.API));
  ck(p.binding.module+" literal current parent full source",a.subject.full_source_utf8===n.full_source_utf8&&eq(n.qualification.API,p.binding.API));
 }
 const strip=ns.get("P196.OriginalMotifScalarPrefixStrip"),min=ns.get("P196.OriginalMotifScalarPrefixMinimal"),word=ns.get("P196.OriginalMotifScalarPrefixWordShift");
 ck("current Strip42 source resolved",strip.source.git_blob==="64cfc53a88f95c575a5e5720f9e1e000cbd98b25");
 ck("current Minimal adjunct explicit",eq(min.qualification.current_parent_qualification,I.parent_qualifications.Minimal.pin));
 ck("current WordShift adjunct explicit",eq(word.qualification.current_parent_qualification,I.parent_qualifications.WordShift.pin));
 ck("FiniteBad remains h versus f only",d.full_header.includes("FiniteBad ((h j).word 0) ↔ FiniteBad ((f j).word 0)")&&!d.full_header.includes("FiniteBad ((c j)"));
 ck("current-value width and selected actual overflow retained",d.full_header.includes("(v j hj).overflow = 1")&&d.full_header.includes("W = decimalLength x")&&d.full_header.includes("W = width ((c j).word k) + 1"));
 return{schema:"P196_RETURNED_SCALAR_CAP_PHASE_STATIC_REVIEW_V1",subject:I.subject,comparisons:c.length,checks:c,findings:c.filter(x=>!x.ok),mathematical_topics:8,execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,original_endpoint_requests:0,grid_evaluations:0,ref_mutations:0}};
}