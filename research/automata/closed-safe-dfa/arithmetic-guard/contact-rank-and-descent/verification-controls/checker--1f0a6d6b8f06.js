function checkContactCastSubjects(input,H){
 const rows=[]; const eq=(id,ok,detail=null)=>rows.push({id,pass:!!ok,...(detail===null?{}:{detail})});
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const same=(a,b)=>canon(a)===canon(b);
 const pin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const baseline=new Map(input.rootGraph.modules.map(x=>[x.module,x]));
 const replacements=new Map(input.subjects.map(s=>[s.current.subject.module,s.current.subject.source]));
 for(const s of input.subjects){
  const tag=s.tag,a=s.current,old=s.prior,inv=s.inverse,r=inv.regions[0];
  eq(tag+".source.before.pin",pin(H.textPin(s.before),old.subject.source));
  eq(tag+".source.after.pin",pin(H.textPin(s.after),a.subject.source));
  eq(tag+".driver.pin",pin(H.textPin(s.driver),a.subject.driver));
  eq(tag+".driver.literal",s.driver===old.complete_public_type_driver.whole_utf8&&s.driver===a.complete_public_type_driver.whole_utf8);
  eq(tag+".one.region",inv.regions.length===1);
  eq(tag+".before.region.unique",s.before.indexOf(r.before)===r.start_utf16&&s.before.indexOf(r.before,r.start_utf16+1)===-1);
  eq(tag+".forward",s.before.slice(0,r.start_utf16)+r.after+s.before.slice(r.start_utf16+r.before.length)===s.after);
  eq(tag+".inverse",s.after.slice(0,r.start_utf16)+r.before+s.after.slice(r.start_utf16+r.after.length)===s.before);
  eq(tag+".whole.inverse.texts",inv.before_utf8===s.before&&inv.after_utf8===s.after);
  eq(tag+".source.imports.literal",same(s.before.match(/^import .+$/gm),s.after.match(/^import .+$/gm)));
  eq(tag+".options.literal",same(s.before.match(/^set_option .+$/gm),s.after.match(/^set_option .+$/gm)));
  eq(tag+".decl.count",old.own_declarations.length===a.own_declarations.length);
  let changed=0;
  for(let i=0;i<a.own_declarations.length;i++){
   const x=old.own_declarations[i],y=a.own_declarations[i],p=tag+".decl."+i;
   eq(p+".prior.slice",s.before.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
   eq(p+".current.slice",s.after.slice(y.source_start_utf16,y.source_end_utf16)===y.full_declaration);
   eq(p+".header.literal",x.full_header===y.full_header&&y.full_declaration.startsWith(y.full_header));
   eq(p+".header.pin",pin(H.textPin(y.full_header),y.header_identity));
   eq(p+".body.pin",pin(H.textPin(y.full_declaration),y.declaration_identity));
   eq(p+".current.source",pin(y.source,a.subject.source));
   eq(p+".type.literal",x.full_type===y.full_type&&x.binders===y.binders&&x.return_type===y.return_type);
   eq(p+".name.visibility",x.name===y.name&&x.qualified_name===y.qualified_name&&x.visibility===y.visibility);
   if(x.full_declaration!==y.full_declaration){changed++;eq(p+".sole.changed",y.name===s.changedDeclaration);}
   else eq(p+".unchanged.body",y.name!==s.changedDeclaration);
  }
  eq(tag+".exact.one.body",changed===1);
  eq(tag+".public.count",a.public_types.length===old.public_types.length);
  for(let i=0;i<a.public_types.length;i++){
   const x=old.public_types[i],y=a.public_types[i],p=tag+".public."+i,name=y.name||y.declaration_name;
   const d=a.own_declarations.find(z=>z.name===name);
   const header=y.full_header||y.complete_source_header,type=y.full_type||y.complete_source_type,example=y.full_imported_example||y.complete_imported_example;
   eq(p+".header.literal",header===(x.full_header||x.complete_source_header)&&header===d.full_header);
   eq(p+".type.literal",type===(x.full_type||x.complete_source_type)&&type===d.full_type);
   eq(p+".example.literal",example===(x.full_imported_example||x.complete_imported_example));
   eq(p+".source",pin(y.source,a.subject.source));
   eq(p+".driver",pin(y.driver,a.subject.driver));
   eq(p+".example.slice",s.driver.slice(y.driver_start_utf16??y.driver_example_start_utf16,y.driver_end_utf16??y.driver_example_end_utf16)===example);
   eq(p+".declaration.span",(y.source_start_utf16??y.source_declaration_start_utf16)===d.source_start_utf16&&(y.source_end_utf16??y.source_declaration_end_utf16)===d.source_end_utf16);
   if(y.source_header_start_utf16!==undefined)eq(p+".header.span",s.after.slice(y.source_header_start_utf16,y.source_header_end_utf16)===header);
  }
  eq(tag+".public.order.literal",same(a.public_type_order,old.public_type_order));
  eq(tag+".audit.order.literal",same(a.ordered_audits,old.ordered_audits));
  eq(tag+".whole.driver.record.literal",same(a.complete_public_type_driver,old.complete_public_type_driver));
  eq(tag+".contracts.historical.literal",same(a.direct_defining_contracts,old.direct_defining_contracts));
  eq(tag+".private.copy.provenance.literal",same(a.literal_private_adapter_copies||a.literal_private_adapter,old.literal_private_adapter_copies||old.literal_private_adapter));
  const cl=a.complete_source_closure,position=new Map(cl.topological_order.map((m,i)=>[m,i]));
  eq(tag+".closure.order.length",cl.topological_order.length===cl.modules.length&&new Set(cl.topological_order).size===cl.modules.length);
  for(const node of cl.modules){
   const original=baseline.get(node.module),p=tag+".closure."+node.module;
   eq(p+".source",pin(node.source,replacements.get(node.module)||original.source));
   eq(p+".object",same(node.object,original.object));
   eq(p+".imports",same(node.imports,original.imports));
   eq(p+".order",node.imports.every(m=>m==="Std"||m.startsWith("Init")||(position.has(m)&&position.get(m)<position.get(node.module))));
   if(!replacements.has(node.module))eq(p+".prior.authority.literal",same(node,original));
   else eq(p+".pending",node.object===null&&node.current_source_peer===null&&node.status==="PREENTRY_CAST_NORMALIZATION_SOURCE_ONLY_NATIVE_PENDING");
  }
  eq(tag+".closure.counts",cl.counts.modules===cl.modules.length&&cl.counts.qualified_artifact_rows===cl.modules.filter(n=>n.object).length&&cl.counts.pending_parent_sources===cl.modules.filter(n=>!n.object).length-1);
  eq(tag+".not.consumed",!input.excluded.includes(a.subject.source.git_blob));
  eq(tag+".no.native.failure.claim",inv.native_failure_of_subject===false&&a.proof_delta.native_failure_of_subject===false);
  eq(tag+".native.pending",a.status==="COMPLETE_PREENTRY_LOCAL_CAST_SOURCE_DRIVER_API_NATIVE_PENDING"&&Object.values(a.execution).every(x=>x===false));
 }
 eq("three.subjects",input.subjects.length===3);
 eq("public.types.12",input.subjects.reduce((n,s)=>n+s.current.public_types.length,0)===12);
 eq("ordered.audits.9",input.subjects.reduce((n,s)=>n+s.current.ordered_audits.length,0)===9);
 eq("source.total.232310",input.baselineSourceBytes+input.subjects.reduce((n,s)=>n+s.current.subject.source.bytes-s.prior.subject.source.bytes,0)===232310);
 eq("driver.total.99038",input.baselineDriverBytes===99038);
 const findings=rows.filter(r=>!r.pass);
 return {schema:"P196_GUARD35_CONTACT_CAST_AUTHOR_CHECKS_V1",scope:"Three never-entered proof-only source corrections and exact current own API/driver/import bindings",comparisons:rows.length,failures:findings.length,findings,checks:rows,execution:{source:false,driver:false,provider:false,native:false,original_endpoints:false,refs:false}};
}
