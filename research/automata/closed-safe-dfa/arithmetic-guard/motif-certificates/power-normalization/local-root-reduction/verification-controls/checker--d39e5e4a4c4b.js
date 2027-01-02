function checkPowerReduction(I,H,P,T){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,norm=s=>s.replace(/\s+/g," ").trim();
 const S=I.source,D=I.driver;
 ck("whole current source",pinEq(H.textPin(S),I.source_pin));ck("whole unchanged driver",pinEq(H.textPin(D),I.driver_pin));
 ck("current forbidden token gate",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S.replace(/^#print axioms .*$/gm,""))&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(D.replace(/^#print axioms .*$/gm,"")));
 ck("23 complete own declarations",I.declarations.declarations.length===23);ck("five full public imported types",I.types.types.length===5);
 const before=P.contractDeclarations(I.inverse.before.utf8),after=P.contractDeclarations(S);
 for(const r of I.declarations.declarations){
  const old=before.find(x=>x.name===r.name);
  ck(r.name+" whole extent",S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.name+" full header prefix",r.full_declaration.startsWith(r.full_header));
  ck(r.name+" header identity",pinEq(H.textPin(r.full_header),r.header_identity));
  ck(r.name+" declaration identity",pinEq(H.textPin(r.full_declaration),r.declaration_identity));
  ck(r.name+" byte extents",H.textPin(S.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(S.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
  ck(r.name+" unchanged header",old?.full_header===r.full_header);
  if(!["high_tail_ge","high_tail_le"].includes(r.name))ck(r.name+" unchanged body",old?.full_declaration===r.full_declaration);
 }
 for(const r of I.types.types){
  const own=I.declarations.declarations.find(x=>x.qualified_name===r.qualified_name),ex=r.full_imported_example;
  ck(r.name+" public exact header",own&&!own.private&&own.full_header===r.full_source_header);
  ck(r.name+" exact full source Pi type",T.typeFromHeader(own.full_header)===r.full_public_type);
  ck(r.name+" complete imported Pi type",norm(r.full_public_type)===norm(r.full_imported_type));
  ck(r.name+" full imported example extent",D.slice(r.driver_start_utf16,r.driver_end_utf16)===ex);
  ck(r.name+" explicit applied theorem",ex.slice(ex.indexOf(":=")+2).trim().startsWith(r.name+" "));
  ck(r.name+" type identity",pinEq(H.textPin(r.full_public_type),r.type_identity));
  ck(r.name+" example identity",pinEq(H.textPin(ex),r.example_identity));
 }
 const audit=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 ck("source local audit resolution",eq(audit(S).map(n=>I.module+"."+n),I.types.ordered_qualified_audits));
 ck("driver exact ordered audits",eq(audit(D),I.types.ordered_qualified_audits));
 ck("all five public theorem audits",eq(after.filter(r=>!r.private).map(r=>I.module+"."+r.name),I.types.ordered_qualified_audits));
 let f=I.inverse.before.utf8;
 ck("inverse whole before hash",pinEq(H.textPin(f),I.inverse.before.pin));ck("inverse whole after hash",pinEq(H.textPin(I.inverse.after.utf8),I.inverse.after.pin));
 for(const r of I.inverse.sequential_regions){ck("region "+r.index+" removed text",f.slice(r.at_utf16,r.at_utf16+r.remove_utf8.length)===r.remove_utf8);f=f.slice(0,r.at_utf16)+r.insert_utf8+f.slice(r.at_utf16+r.remove_utf8.length);}
 ck("whole forward source",f===S);
 for(const r of [...I.inverse.sequential_regions].reverse()){ck("region "+r.index+" inverse text",f.slice(r.at_utf16,r.at_utf16+r.insert_utf8.length)===r.insert_utf8);f=f.slice(0,r.at_utf16)+r.remove_utf8+f.slice(r.at_utf16+r.insert_utf8.length);}
 ck("whole inverse restores external source",f===I.inverse.before.utf8);
 ck("exactly two local corrections",I.inverse.sequential_regions.length===2&&I.inverse.sequential_regions.every(r=>r.remove_utf8==="      by_contra hn"&&r.insert_utf8==="      apply Classical.byContradiction\n      intro hn"));
 for(const r of I.reuse.literal_private_copies){
  ck(r.name+" donor whole extent",I.donor_source.slice(r.donor_start_utf16,r.donor_end_utf16)===r.whole_declaration);
  ck(r.name+" recipient whole extent",S.slice(r.recipient_start_utf16,r.recipient_end_utf16)===r.whole_declaration);
  ck(r.name+" literal identity",pinEq(H.textPin(r.whole_declaration),r.identity));
 }
 for(const [label,doc,field]of [["project",I.contracts,"whole_suppliers"],["SDK",I.standard,"whole_sources"]]){
  for(const w of doc[field])ck(label+" whole "+w.module,pinEq(H.textPin(w.full_source_utf8),w.source));
  for(const r of doc.contracts){const w=doc[field].find(w=>w.module===r.module);
   ck(r.qualified_name+" defining owner",w&&pinEq(w.source,r.source));
   ck(r.qualified_name+" full declaration extent",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
   ck(r.qualified_name+" complete header prefix",r.full_declaration.startsWith(r.full_header));
   ck(r.qualified_name+" declaration identity",pinEq(H.textPin(r.full_declaration),r.declaration_identity));
   ck(r.qualified_name+" header identity",pinEq(H.textPin(r.full_header),r.header_identity));
   ck(r.qualified_name+" byte extent",H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
  }
 }
 const seen=new Set();
 for(const n of I.closure.nodes){
  ck(n.module+" whole source",pinEq(H.textPin(n.full_source_utf8),n.source));
  ck(n.module+" exact import list",eq([...n.full_source_utf8.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/)),n.imports));
  for(const dep of n.imports.filter(x=>x.startsWith("P196.")))ck(n.module+" topological "+dep,seen.has(dep));
  if(n.object){const row=I.providers.providers[n.qualification.path[1]];ck(n.module+" actual source",row?.module===n.module&&pinEq(row.source,n.source));ck(n.module+" actual object",pinEq(row?.object,n.object));}
  else{ck(n.module+" not consumed",!I.context.excluded_source_ids.includes(n.source.git_blob));ck(n.module+" source only",/PENDING|UNCOMPILED/.test(n.status));}
  seen.add(n.module);
 }
 ck("15-module complete closure",I.closure.nodes.length===15);ck("all closed project imports have an owner",I.closure.edges.every(e=>seen.has(e.from)&&seen.has(e.to)));
 ck("current authority counts",I.providers.providers.length===130&&I.context.count===1036);
 ck("native source and driver remain unexecuted",I.inverse.native_invocations===0&&I.inverse.source_compiler_invocations===0);
 return {schema:"P196_ORIGINAL_MOTIF_POWER_REDUCTION_AUTHOR_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS":"FAIL",checks,counts:{comparisons:checks.length,passed:checks.filter(c=>c.ok).length,findings:checks.filter(c=>!c.ok).length},scope:"Exact static declarations/types/contracts/whole source inverse and custody joins. This is not a Lean elaboration result.",execution:{source_compiler_invocations:0,driver_invocations:0,provider_recompilations:0,original_endpoint_requests:0,ref_mutations:0}};
}