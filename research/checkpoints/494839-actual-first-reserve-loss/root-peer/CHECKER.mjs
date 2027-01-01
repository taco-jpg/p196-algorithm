function checkActualFirstLoss(H,x){
 const {api:a,reads,graph,context,cp}=x,checks=[];const eq=(name,v,w)=>checks.push({name,pass:H.equal(v,w)});
 const id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),s=a.whole_source_utf8,d=a.complete_public_type_driver.whole_utf8;
 eq("whole source",H.textPin(s),id(a.subject.source));eq("whole driver",H.textPin(d),id(a.subject.driver));
 eq("exact3 declarations",a.own_declarations.length,3);eq("exact3 types",a.public_types.length,3);eq("exact3 audits",a.ordered_audits.length,3);
 eq("no admitted source identity",context.excluded_source_ids.includes(a.subject.source.git_blob),false);
 const srcAudits=Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>a.subject.namespace+"."+m[1]);eq("literal ordered source audits",srcAudits,a.ordered_audits);
 const drvAudits=Array.from(d.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);eq("literal ordered imported audits",drvAudits,a.ordered_audits);
 for(const row of a.own_declarations){eq(row.name+" complete declaration",s.slice(row.source_start_utf16,row.source_end_utf16),row.full_declaration);eq(row.name+" full header",s.slice(row.source_header_start_utf16,row.source_header_end_utf16),row.full_header);eq(row.name+" declaration identity",H.textPin(row.full_declaration),row.declaration_identity);eq(row.name+" header identity",H.textPin(row.full_header),row.header_identity);eq(row.name+" public",row.visibility,"PUBLIC");}
 for(const t of a.public_types){const decl=a.own_declarations.find(z=>z.qualified_name===t.qualified_name);
  eq(t.name+" exact source",id(t.source),id(a.subject.source));eq(t.name+" exact driver",id(t.driver),id(a.subject.driver));
  eq(t.name+" complete type",t.full_type,decl.full_type);eq(t.name+" header",t.full_header,decl.full_header);
  eq(t.name+" imported example",d.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);eq(t.name+" example identity",H.textPin(t.full_imported_example),t.example_identity);
 }
 const suppliers=new Map(reads.map(r=>[r.module,r]));
 eq("17 whole suppliers",suppliers.size,17);
 for(const r of reads)eq(r.module+" whole source identity",H.textPin(r.raw),id(r.source));
 eq("27 complete defining contracts",a.direct_defining_contracts.contracts.length,27);
 for(const c of a.direct_defining_contracts.contracts){const r=suppliers.get(c.module);
  eq(c.qualified_name+" exact source",id(r.source),id(c.source));
  eq(c.qualified_name+" complete defining bytes",r.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq(c.qualified_name+" declaration hash",H.textPin(c.full_declaration),c.declaration_identity);
  eq(c.qualified_name+" full header hash",H.textPin(c.full_header),c.header_identity);
 }
 const nodes=a.complete_source_closure.modules,by=new Map(nodes.map(n=>[n.module,n])),known=new Map(graph.modules.map(n=>[n.module,n])),pos=new Map(a.complete_source_closure.topological_order.map((m,i)=>[m,i]));
 eq("72 closure modules",nodes.length,72);
 eq("54 qualified plus17 pending and own",a.complete_source_closure.counts,{modules:72,qualified_providers:54,pending_parent_sources:17,own_uncompiled:1,prior_object_bytes:37465576});
 for(const api of [a,x.parent]){const node=by.get(api.subject.module);eq(api.subject.module+" subject closure identity",id(node.source),id(api.subject.source));eq(api.subject.module+" source import lines",node.imports,Array.from(api.whole_source_utf8.matchAll(/^import (.+)$/gm),m=>m[1]));eq(api.subject.module+" no native object",node.object,null);}
 eq("actual-tail parent peer",by.get(x.parent.subject.module).qualification.distinct_peer,x.parentPeer);
 for(const n of nodes){const p=known.get(n.module);if(p){eq(n.module+" current closure source",id(n.source),id(p.source));eq(n.module+" current imports",n.imports,p.imports);eq(n.module+" original object retained",n.object??null,p.object??null);}
 for(const imp of n.imports)if(imp.startsWith("P196."))eq(n.module+" forward dependency "+imp,by.has(imp)&&pos.get(imp)<pos.get(n.module),true);}
 for(const field of ["adoption33","current955"])eq("current "+field,a.current_authority[field],x[field]);
 for(const q of x.placements)eq("CP617 "+q.path,cp.checks.find(c=>c.path===q.path)?.sha,q.pin.git_blob);
 const donor=x.donor;eq("17 documented donor edits",x.reuse.operations_total,17);
 for(const r of x.reuse.adaptations){let t=r.before_utf8;
  eq(r.current_name+" exact donor span",donor.slice(r.donor_span[0],r.donor_span[1]),t);
  eq(r.current_name+" donor identity",H.textPin(t),r.before_identity);
  for(const op of r.sequential_operations){eq(r.current_name+" edit "+op.label,t.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);t=t.slice(0,op.offset_utf16)+op.after+t.slice(op.offset_utf16+op.before.length);}
  eq(r.current_name+" exact adapted declaration",t,r.after_utf8);
  eq(r.current_name+" current complete declaration",t,a.own_declarations.find(z=>z.name===r.current_name).full_declaration);
  eq(r.current_name+" adapted identity",H.textPin(t),r.after_identity);
 }
 for(const f of x.addition.files){eq("new-file empty baseline "+f.path,f.before_utf8,"");eq("complete added bytes "+f.path,f.after_utf8,f.path.endsWith("ImportedPublicTypes.lean")?d:s);}
 return{schema:"P196_ROOT_ACTUAL_FIRST_LOSS_REVIEW_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}