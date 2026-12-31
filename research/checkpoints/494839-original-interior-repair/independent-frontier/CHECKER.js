function reviewInteriorRepairs(M,H){
 const rows=[];const ck=(name,pass)=>rows.push({name,pass:!!pass});const same=(a,b)=>H.equal(a,b);const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 for(const s of M.subjects){
  const tag=s.tag,a=s.api,old=s.old_api,inv=s.inverse,cur=s.source,before=inv.before_text;
  ck(tag+".old_identity",same(H.textPin(before),pin(s.before_pin)));ck(tag+".new_identity",same(H.textPin(cur),pin(s.after_pin)));
  ck(tag+".single_edit",inv.edits.length===1);const e=inv.edits[0];
  ck(tag+".unique_old_site",before.split(e.before).length===2);ck(tag+".unique_new_site",cur.split(e.after).length===2);
  ck(tag+".forward_inverse",before.replace(e.before,e.after)===cur);ck(tag+".reverse_inverse",cur.replace(e.after,e.before)===before);
  ck(tag+".exact_beta_fix",e.before==="    rw [Nat.add_zero, hend, hstate] at h"&&e.after==="    simp only [Nat.add_zero, hend, hstate] at h");
  ck(tag+".whole_inverse_after",inv.after_text===cur);ck(tag+".api_source",a.subject.source_text===cur&&same(pin(a.subject.source),pin(s.after_pin)));
  ck(tag+".old_api_source",old.subject.source_text===before&&same(pin(old.subject.source),pin(s.before_pin)));
  ck(tag+".public_types_literal",same(a.public_types.map(x=>({qualified_name:x.qualified_name,full_header:x.full_header,full_type:x.full_type})),old.public_types.map(x=>({qualified_name:x.qualified_name,full_header:x.full_header,full_type:x.full_type}))));ck(tag+".ordered_audits_literal",same(a.ordered_audits,old.ordered_audits));
  ck(tag+".driver_literal",same(a.imported_type_driver,old.imported_type_driver));
  ck(tag+".driver_hash",same(H.textPin(a.imported_type_driver.source_text),pin(a.imported_type_driver.source)));
  ck(tag+".imports_literal",same(before.match(/^import .+$/gm),cur.match(/^import .+$/gm)));
  ck(tag+".options_literal",same(before.match(/^set_option .+$/gm),cur.match(/^set_option .+$/gm)));
  ck(tag+".source_labels_literal",same(before.match(/^#print axioms .+$/gm),cur.match(/^#print axioms .+$/gm)));
  ck(tag+".public_count",a.public_types.length===s.public_count);ck(tag+".audit_count",a.ordered_audits.length===s.audit_count);
  ck(tag+".no_admission",!/(^|\\s)(sorry|admit|axiom)(\\s|$)/m.test(cur));ck(tag+".no_native_decide",!cur.includes("native_decide"));
  for(const d of a.own_declarations){
   const od=old.own_declarations.find(x=>x.qualified_name===d.qualified_name);
   ck(tag+"."+d.name+".header",d.full_header===od.full_header);
   ck(tag+"."+d.name+".full_type",d.full_type===od.full_type);
   ck(tag+"."+d.name+".binders",same(d.binders,od.binders)&&d.return_type===od.return_type);
   ck(tag+"."+d.name+".source_literal",cur.includes(d.full_declaration)&&d.full_declaration.startsWith(d.full_header));
   ck(tag+"."+d.name+".header_identity",same(H.textPin(d.full_header),pin(d.header_identity)));
   ck(tag+"."+d.name+".body_change",d.name===s.changed?od.full_declaration.replace(e.before,e.after)===d.full_declaration:od.full_declaration===d.full_declaration);
  }
  const c=s.closure,by=new Map(c.modules.map(n=>[n.module,n]));let projectEdges=0,sdk=0;
  ck(tag+".whole_closure_count",by.size===s.closure_count);
  for(const [i,n] of c.modules.entries()){
   ck(tag+"."+n.module+".source_hash",same(H.textPin(n.source_text),pin(n.source)));
   const imports=[...n.source_text.matchAll(/^import (.+)$/gm)].map(x=>x[1]);ck(tag+"."+n.module+".imports",same(imports,n.imports));
   for(const im of imports){if(im.startsWith("P196.")){projectEdges++;ck(tag+"."+n.module+".topology_"+im,c.modules.findIndex(x=>x.module===im)>=0&&c.modules.findIndex(x=>x.module===im)<i);}else sdk++;}
   if(n.object){const p=M.cache.restored_rows.find(p=>p.module===n.module);ck(tag+"."+n.module+".accepted_source",!!p&&same(pin(p.source),pin(n.source)));ck(tag+"."+n.module+".accepted_object",!!p&&same(pin(p.object),pin(n.object)));}
   else ck(tag+"."+n.module+".pending_not_admitted",/SOURCE|PENDING/.test(n.current_status));
  }
  ck(tag+".project_edges",projectEdges===s.edge_count);ck(tag+".sdk_edges",sdk===1);
  ck(tag+".same_actual15",c.modules.filter(n=>n.object).length===15);
  for(const d of a.direct_defining_contracts){const n=by.get(d.module);ck(tag+"."+d.qualified_name+".contract_source",!!n&&same(pin(d.source),pin(n.source)));ck(tag+"."+d.qualified_name+".contract_body",!!n&&n.source_text.includes(d.full_declaration));ck(tag+"."+d.qualified_name+".contract_header",d.full_declaration.startsWith(d.full_header));ck(tag+"."+d.qualified_name+".contract_type",typeof d.full_type==="string"&&d.full_type.length>0);}
  ck(tag+".closure_cache",same(c.current_cache,M.cache_pin));ck(tag+".closure_adoption",same(c.current_adoption,M.adoption_pin));
  ck(tag+".api_cache",same(a.current_provider_authority.cache,M.cache_pin));ck(tag+".api_adoption",same(a.current_provider_authority.adoption,M.adoption_pin));
 }
 ck("original_run",M.batch.run_id===52995894788&&M.batch.attempt===1);
 const failed=M.batch.results.find(x=>x.index===0),uninvoked=M.batch.uninvoked.find(x=>x.index===1);
 ck("original18_failed",failed.status==="REJECTED"&&same(pin(failed.source),pin(M.subjects[0].before_pin)));
 ck("original9_uninvoked",uninvoked.status==="EXPLICIT_UNINVOKED"&&uninvoked.compiler_invocations===0&&same(pin(uninvoked.source),pin(M.subjects[1].before_pin)));
 ck("source_receipt_exit1",M.receipt.status==="REJECTED"&&M.receipt.exit_code===1&&M.receipt.original_invocations===1);
 ck("source_receipt_pin",same(pin(M.receipt.source),pin(M.subjects[0].before_pin)));
 ck("source_stdout_pin",M.receipt.stdout.bytes===M.stdout_pin.bytes&&M.receipt.stdout.sha256===M.stdout_pin.sha256);
 ck("measured_beta_redex",M.stdout.includes("tactic 'rewrite' failed")&&M.stdout.includes("((fun j => actualState L q (i + 1 + j)) (L / 2 - (i + 1)))"));
 ck("nine_pending_repaired18",same(pin(M.subjects[1].api.current_pending_parent.source),pin(M.subjects[0].after_pin)));
 ck("new_sources_unaccepted",M.subjects.every(s=>!M.cache.restored_rows.some(x=>x.source.git_blob===s.after_pin.git_blob)));
 for(const x of M.map_readbacks)ck("map."+x.path,same(H.textPin(x.raw),pin(x.expected)));
 ck("map_count",M.map_readbacks.length===16);
 return {schema:"P196_INDEPENDENT_INTERIOR_REPAIR_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,execution:{source:0,driver:0,provider:0,endpoint:0}};
}
