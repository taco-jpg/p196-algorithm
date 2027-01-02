function checkPowerNormalForm(I,H,T) {
 const checks=[], ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const S=I.source,D=I.driver,C=I.closure;
 ck("whole source identity",pinEq(H.textPin(S),I.source_pin));
 ck("whole driver identity",pinEq(H.textPin(D),I.driver_pin));
 ck("own source and driver forbidden-token gate",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S.replace(/^#print axioms .*$/gm,""))&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(D.replace(/^#print axioms .*$/gm,"")));
 ck("three public types",I.types.types.length===3);
 ck("nine complete declarations",I.declarations.declarations.length===9);
 for(const r of I.declarations.declarations){
   ck(r.name+" whole declaration extent",S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
   ck(r.name+" complete header prefix",r.full_declaration.startsWith(r.full_header));
   ck(r.name+" header hash",pinEq(H.textPin(r.full_header),r.header_identity));
   ck(r.name+" declaration hash",pinEq(H.textPin(r.full_declaration),r.declaration_identity));
   ck(r.name+" source byte extents",H.textPin(S.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(S.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
 }
 for(const r of I.types.types){
   const own=I.declarations.declarations.find(d=>d.qualified_name===r.qualified_name);
   ck(r.qualified_name+" complete source header",!!own&&!own.private&&own.full_header===r.full_source_header);
   ck(r.qualified_name+" complete Pi type",T.typeFromHeader(own.full_header)===r.full_public_type);
   ck(r.qualified_name+" exact imported example",D.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
   ck(r.qualified_name+" exact explicit theorem reference",r.full_imported_example==="example : "+r.full_public_type+" :=\n  @"+r.qualified_name);
   ck(r.qualified_name+" type identity",pinEq(H.textPin(r.full_public_type),r.type_identity));
   ck(r.qualified_name+" example identity",pinEq(H.textPin(r.full_imported_example),r.example_identity));
 }
 const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 ck("source complete ordered audit list",eq(audits(S),I.types.ordered_qualified_audits));
 ck("driver complete ordered audit list",eq(audits(D),I.types.ordered_qualified_audits));
 ck("all public theorem audits present",eq(I.declarations.declarations.filter(r=>!r.private).map(r=>r.qualified_name),audits(S)));
 for(const doc of I.addition.documents){
   ck(doc.name+" whole before",pinEq(H.textPin(doc.before.utf8),doc.before.pin));
   ck(doc.name+" whole after",pinEq(H.textPin(doc.after.utf8),doc.after.pin));
   const f=doc.forward,b=doc.inverse;
   ck(doc.name+" forward addition",doc.before.utf8.slice(0,f.at_utf16)+f.insert_utf8+doc.before.utf8.slice(f.at_utf16+f.remove_utf8.length)===doc.after.utf8);
   ck(doc.name+" inverse removal",doc.after.utf8.slice(0,b.at_utf16)+b.insert_utf8+doc.after.utf8.slice(b.at_utf16+b.remove_utf8.length)===doc.before.utf8);
 }
 for(const [label,doc,ownerField]of [["project",I.contracts,"whole_suppliers"],["SDK",I.standard,"whole_sources"]]){
   for(const w of doc[ownerField])ck(label+" "+w.module+" whole source",pinEq(H.textPin(w.full_source_utf8),w.source));
   for(const r of doc.contracts){
     const w=doc[ownerField].find(w=>w.module===r.module);
     ck(r.qualified_name+" whole defining source",!!w&&pinEq(w.source,r.source));
     ck(r.qualified_name+" declaration extent",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
     ck(r.qualified_name+" full header prefix",r.full_declaration.startsWith(r.full_header));
     ck(r.qualified_name+" declaration hash",pinEq(H.textPin(r.full_declaration),r.declaration_identity));
     ck(r.qualified_name+" header hash",pinEq(H.textPin(r.full_header),r.header_identity));
     ck(r.qualified_name+" exact byte extents",H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
   }
 }
 const strong=I.standard.contracts.find(r=>r.qualified_name==="Nat.strongRecOn");
 ck("existing strong-induction declaration includes full attribute",strong.full_header.startsWith("@[elab_as_elim] protected noncomputable def strongRecOn"));
 ck("default Init explicitly imports Init.WF",I.standard.default_import_route.some(r=>r.path==="Init.lean"&&r.full_source_utf8.includes("\nimport Init.WF\n")));
 ck("current135 and current1041 exact",I.providers.providers.length===135&&I.context.count===1041);
 const seen=new Set();
 for(const node of C.nodes){
   ck(node.module+" exact source",pinEq(H.textPin(node.full_source_utf8),node.source));
   for(const dep of node.imports.filter(m=>m.startsWith("P196.")))ck(node.module+" prior import "+dep,seen.has(dep));
   if(node.object){
     const i=node.qualification.path[1],p=I.providers.providers[i];
     ck(node.module+" exact current provider source",p?.module===node.module&&pinEq(p.source,node.source));
     ck(node.module+" exact current provider object",pinEq(p.object,node.object));
   }else{
     ck(node.module+" no consumed source identity",!I.context.excluded_source_ids.includes(node.source.git_blob));
     ck(node.module+" pending source explicitly unqualified",/PENDING|UNCOMPILED|FINDING_OPEN/.test(node.status));
   }
   seen.add(node.module);
 }
 ck("18-module closure",C.nodes.length===18);
 ck("16 admitted parents",C.nodes.filter(n=>n.object).length===16);
 ck("one source-only pending parent",C.nodes.filter(n=>!n.object&&n.module!==C.root).length===1);
 const parent=C.nodes.find(n=>n.module==="P196.OriginalMotifPowerReduction");
 ck("external two-site pre-entry correction bound",parent.status==="EXTERNAL_SOURCE_ONLY_UNCOMPILED_CORRECTED_PENDING_DISTINCT_PEER"&&!/\bby_contra\b/.test(parent.full_source_utf8)&&pinEq(parent.source_inverse,I.parent_inverse_pin));
 ck("parent full API exact source",pinEq(I.parent_API.subject.source,parent.source)&&I.parent_API.whole_source_utf8===parent.full_source_utf8);
 ck("parent complete API pin",pinEq(H.textPin(I.parent_API_raw),parent.API));
 ck("parent own five full types",I.parent_API.public_types.length===5&&I.parent_API.ordered_audits.length===5);
 ck("historical source packet remains explicit",I.historical_source_packet.subject.source.git_blob===I.source_pin.git_blob);
 ck("original full word and period preserved in endpoint",I.types.types[2].full_public_type.includes("g t = g 0")&&I.types.types[2].full_public_type.includes("w = (g 0).word k'"));
 ck("no-proper-power endpoint explicit",I.types.types[2].full_public_type.includes("(g 0).motif ≠ motifPower B r"));
 return {schema:"P196_POWER_NORMAL_FORM_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.ok)?"PASS":"FAIL",checks,counts:{comparisons:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok).length},qualification_blockers:[{module:parent.module,source:parent.source,status:parent.status,reported_finding:parent.reported_finding}],execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,provider_recompilations:0,original_endpoint_requests:0,ref_mutations:0}};
}