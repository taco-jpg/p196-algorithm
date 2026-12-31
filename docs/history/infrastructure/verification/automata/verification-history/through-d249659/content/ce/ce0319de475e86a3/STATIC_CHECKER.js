function checkLiteralBridge(x,H){
 const {api:a,inputs:i,source,known}=x, rows=[];
 const samePin=(p,q)=>p?.git_blob===q?.git_blob&&p?.bytes===q?.bytes&&p?.sha256===q?.sha256;
 const ck=(name,ok,detail)=>rows.push({name,ok:!!ok,...(ok?{}:{detail})});
 const eq=(name,p,q)=>ck(name,H.equal(p,q),{actual:p,expected:q});
 const pin=(name,raw,p)=>ck(name,samePin(H.textPin(raw),p));
 pin("source.hash",source,a.source);eq("source.api.exact",source,a.complete_source);
 pin("driver.hash",a.complete_driver,a.driver);
 eq("source.static.exact",i.source.raw,source);pin("source.static.hash",i.source.raw,i.source.pin);
 eq("driver.static.exact",i.driver.raw,a.complete_driver);pin("driver.static.hash",i.driver.raw,i.driver.pin);
 eq("public.count",a.public_declarations.length,4);
 eq("audit.count",a.ordered_audits.length,4);
 const audits=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>a.module+"."+m[1]);
 eq("audit.source",audits,a.ordered_audits);
 const drAudits=[...a.complete_driver.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 eq("audit.driver",drAudits,a.ordered_audits);
 const ems=[...a.complete_driver.matchAll(/^example\b/gm)];
 eq("driver.types.count",ems.length,4);
 const norm=s=>s.replace(/List\.ofFn \(fun i : Fin L => q i\.val\)/g,"List.ofFn fun i : Fin L => q i.val").replace(/\s+/g," ").trim();
 for(let n=0;n<4;n++){
  const d=a.public_declarations[n];
  ck("decl.literal."+n,source.startsWith(d.declaration,d.source_start_utf16));
  eq("decl.type.complete."+n,d.declaration.slice(("theorem "+d.local_name).length,d.declaration.indexOf(":= by")).trim(),d.full_type);
  eq("decl.name."+n,d.name,a.module+"."+d.local_name);
  ck("decl.ready.or.admissible."+n,d.full_type.includes(n===1?"(hr : Ready w)":"(ha : Admissible L q)"));
  const end=ems[n+1]?.index??a.complete_driver.indexOf("\n#print",ems[n].index);
  const block=a.complete_driver.slice(ems[n].index,end).trim(),cut=block.lastIndexOf(":=");
  eq("driver.full.type."+n,norm(block.slice("example ".length,cut)),norm(d.full_type));
  ck("driver.application."+n,block.slice(cut+2).trim().startsWith(d.local_name+" "));
 }
 ck("source.no.holes",!/\b(?:sorry|admit|native_decide)\b/.test(source));
 ck("source.no.private.call",!source.includes("_private."));
 ck("source.only.four.theorems",[...source.matchAll(/^theorem /gm)].length===4&&!/^(?:def|axiom|instance|opaque) /m.test(source));
 ck("driver.Word.qualified",!/\bw\s*:\s*Word\b/.test(a.complete_driver));
 ck("driver.noncomputable",a.complete_driver.includes("noncomputable section"));
 const g=a.reused_private_geometry;
 eq("geometry.original",g.complete_original,i.geometry.private_declaration);
 ck("geometry.parent.literal",i.numeric.raw.includes(g.complete_original));
 ck("geometry.parent.pin",samePin(H.textPin(i.numeric.raw),g.original_source));
 const publicCopy=g.complete_original.replace("private theorem full_fold","theorem fullCoefficients_foldPrefix").trim();
 eq("geometry.fresh.public.body",a.public_declarations[0].declaration.trim(),publicCopy);
 eq("geometry.no.imported.alias",g.policy.includes("No private imported symbol"),true);
 const nz=i.nodes["P196.Foundations.PeriodicQuotient.PhaseDynamics.ZeroPeriodDecimalCompatibility"];
 for(const d of a.direct_list_contracts){
  ck("list.contract.pin."+d.name,samePin(d.source,nz.pin));
  ck("list.contract.literal."+d.name,nz.raw.includes(d.declaration));
  ck("list.contract.type."+d.name,d.declaration.includes(d.full_type+" := by"));
 }
 ck("numeric.ready.available",i.numeric.raw.includes("theorem ready_foldPrefix {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :\n    Ready (foldPrefix L q)"));
 ck("numeric.foldback.available",i.numeric.raw.includes("theorem stepWord_foldPrefix {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :\n    stepWord (foldPrefix L q) =\n      foldPrefix (nextWidth q L) (nextColumns q L)"));
 const fd=i.nodes["P196.Foundations.LychrelDigitSums"].raw;
 ck("next.admissible.available",fd.includes("theorem admissible_next (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :\n    Admissible (nextWidth q L) (nextColumns q L)"));
 eq("dependencies.count",Object.keys(i.nodes).length,26);
 eq("dependencies.api.exact",a.dependencies,i.dependencies);
 const dep=a.dependencies.rows,actual=dep.filter(p=>p.object),pending=dep.filter(p=>!p.object);
 eq("dependencies.actual.count",actual.length,8);eq("dependencies.pending.count",pending.length,18);
 eq("dependencies.missing",a.dependencies.counts.missing,0);
 const order=new Map(a.dependencies.topological_order.map((m,j)=>[m,j]));
 const kmap=new Map(known.map(p=>[p.module,p]));
 for(const [m,u] of Object.entries(i.nodes)){
  pin("node.hash."+m,u.raw,u.pin);
  const imports=[...u.raw.matchAll(/^import (\S+)$/gm)].map(v=>v[1]);
  eq("node.imports."+m,imports,u.imports);
  const row=dep.find(p=>p.module===m);
  ck("node.row."+m,!!row);if(!row)continue;
  ck("node.row.source."+m,samePin(row.source,u.pin));
  eq("node.row.imports."+m,imports,row.imports);
  for(const im of imports){
   ck("node.import.resolved."+m+"."+im,!!i.nodes[im]||im==="Std"||im==="Lean");
   if(i.nodes[im])ck("node.order."+m+"."+im,order.get(im)<order.get(m));
  }
  if(row.object){
   const kp=kmap.get(m);ck("actual.existing."+m,!!kp);
   if(kp){ck("actual.source."+m,samePin(kp.source,row.source));ck("actual.object."+m,samePin(kp.object,row.object));}
  }else{
   eq("pending.authority."+m,row.authority,null);
   eq("pending.status."+m,row.status,"SOURCE_READ_ONLY_OBJECT_AUTHORITY_NOT_ESTABLISHED_IN_THIS_LANE");
  }
 }
 eq("inverse.files",i.inverse.files.length,2);
 const fileTexts=[source,a.complete_driver],filePins=[a.source,a.driver];
 for(let n=0;n<2;n++){
  eq("inverse.before."+n,i.inverse.files[n].before,null);
  eq("inverse.after.text."+n,i.inverse.files[n].after.text,fileTexts[n]);
  ck("inverse.after.pin."+n,samePin(i.inverse.files[n].after.pin,filePins[n]));
 }
 return{schema:"P196_LITERAL_AGENT8_BRIDGE_BOUNDED_PEER_CHECKS_V1",scope:"Four new source bodies, direct contract/type bindings and immutable source graph qualification only; no parent proof replay.",comparisons:rows.length,findings:rows.filter(r=>!r.ok),rows};
}