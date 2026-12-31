function checkBinaryPacket(ctx,H){
 const checks=[],add=(id,ok)=>checks.push({id,pass:!!ok});
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const all=ctx.closure.modules,by=new Map(all.map(m=>[m.module,m]));
 add("complete38",all.length===38&&by.size===38);
 for(const m of all){
  add(m.module+".source",H.equal(H.textPin(m.source_text),pin(m.source)));
  add(m.module+".imports",H.equal(imports(m.source_text),m.imports));
  if(m.provider){add(m.module+".accepted",H.equal(pin(m.source),pin(m.provider.source)));add(m.module+".object",m.provider.object.bytes>0&&/^[0-9a-f]{40}$/.test(m.provider.object.git_blob));}
  for(const p of m.imports)add(m.module+".edge."+p,by.has(p)||p==="Std");
 }
 const seen=new Set(),active=new Set();let cycle=false;
 function visit(k){if(active.has(k)){cycle=true;return;}if(seen.has(k))return;active.add(k);for(const p of by.get(k).imports)if(by.has(p))visit(p);active.delete(k);seen.add(k);}
 ctx.subjects.forEach(s=>visit(s.module));add("completeAcyclicCone",!cycle&&seen.size===all.length);
 for(const s of ctx.subjects){
  const driver=s.public_type_audit,raw=s.source_text,pubs=s.declarations.filter(d=>d.modifier==="public");
  add(s.module+".driverHash",H.equal(H.textPin(driver.source_text),pin(driver.source)));
  add(s.module+".noBypass",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\b|^unsafe\b|^partial\b|^#eval\b)/m.test(raw));
  add(s.module+".allTypes",pubs.length===driver.public_type_count&&[...driver.source_text.matchAll(/^example\b/gm)].length===pubs.length);
  add(s.module+".driverScope",driver.source_text.includes("noncomputable section")&&driver.source_text.includes("namespace "+s.module+".ImportedTypes"));
  add(s.module+".sourceAudits",H.equal([...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>s.module+"."+m[1]),s.audits));
  add(s.module+".driverAudits",H.equal([...driver.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),s.audits));
  for(const d of s.declarations){
   add(d.qualified_name+".slice",raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   add(d.qualified_name+".header",d.full_declaration.startsWith(d.full_header));
   add(d.qualified_name+".headerHash",H.equal(H.textPin(d.full_header+"\n"),d.header_identity));
   add(d.qualified_name+".bodyHash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
   if(d.modifier==="public")add(d.qualified_name+".example",driver.source_text.includes(d.example));
  }
 }
 for(const d of ctx.contracts){const m=by.get(d.module);add(d.qualified_name+".contractSource",!!m&&m.source.git_blob===d.source.git_blob);add(d.qualified_name+".literalContract",!!m&&m.source_text.includes(d.full_declaration));add(d.qualified_name+".fullContractHeader",d.full_declaration.startsWith(d.full_header));}
 const inv=ctx.headBoundInverse,e=inv.edits[0];
 add("headBoundForward",inv.old_text.slice(0,e.position_utf16)+e.new+inv.old_text.slice(e.position_utf16+e.old.length)===inv.new_text);
 add("headBoundReverse",inv.new_text.slice(0,e.position_utf16)+e.old+inv.new_text.slice(e.position_utf16+e.new.length)===inv.old_text);
 add("headBoundCurrent",inv.new_text===ctx.subjects[0].source_text);
 add("headBoundOldHash",H.equal(H.textPin(inv.old_text),pin(inv.prior_source)));
 add("headBoundNewHash",H.equal(H.textPin(inv.new_text),pin(inv.source)));
 add("types22",ctx.subjects.reduce((n,s)=>n+s.public_type_audit.public_type_count,0)===22);
 add("audits17",ctx.subjects.reduce((n,s)=>n+s.audits.length,0)===17);
 add("bytes14071",ctx.subjects.reduce((n,s)=>n+s.source.bytes,0)===14071);
 add("actual32",all.filter(m=>m.provider).length===32);
 add("rejected1",all.filter(m=>m.status==="ORIGINAL_GUARD13_REJECTED_AWAITING_MEASURED_SUCCESSOR").length===1);
 add("uninvoked2",all.filter(m=>m.status==="EXPLICIT_UNINVOKED").length===2);
 const pc=ctx.closure.subject_cones.find(x=>x.module===ctx.subjects[0].module).topological_modules;
 add("pureCone13With12Actual",pc.length===13&&pc.filter(k=>by.get(k).provider).length===12);
 return {schema:"P196_BINARY_NINE_AUTHOR_STATIC_CHECKS_V1",checks,total:checks.length,failed:checks.filter(x=>!x.pass).length,source_execution:false,provider_replay:false,trajectory_evaluations:0};
}