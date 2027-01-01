function checkGuard29(input,H){
 const rows=[]; const eq=(a,b)=>H.equal(a,b);
 const ck=(name,a,b=true)=>rows.push({name,pass:eq(a,b)});
 const at=(o,p)=>p.reduce((v,k)=>v[k],o);
 const pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const m=input.manifest, a=input.authority, ts=m.build_order, ty=input.types, texts=input.texts, docs=input.documents;
 ck("fixed counts",m.counts,input.expected_counts);
 ck("exact selection",Object.fromEntries(Object.entries(input.selection).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k))));
 ck("disabled authority",a.status,"DISABLED_REVIEW_REQUIRED");ck("execution disabled",a.execution_authorized,false);
 ck("fourteen sources",ts.length,14);ck("source bytes",ts.reduce((s,t)=>s+t.source.bytes,0),200137);
 ck("driver bytes",ts.reduce((s,t)=>s+t.public_type_audit.source.bytes,0),72788);
 ck("all82 types",ty.rows.length,82);ck("all65 audits",ts.reduce((s,t)=>s+t.audits.length,0),65);
 for(const t of ts){
  const api=docs[t.author_api.git_blob], peer=docs[t.independent_peer.git_blob], b=t.source_authority_binding;
  ck(t.module+":source API",pin3(at(api,b.api_source_path)),t.source);
  ck(t.module+":source peer",pin3(at(peer,b.peer_source_path)),t.source);
  ck(t.module+":source status",peer.status,b.peer_status);
  if(b.prior_whole_peer){const h=b.prior_whole_peer,p=docs[h.document.git_blob];
   ck(t.module+":old body peer",pin3(at(p,h.source_path)),pin3(at(peer,b.delta_prior_source_path)));
   ck(t.module+":old driver peer",pin3(at(p,h.driver_path)),t.public_type_audit.source);ck(t.module+":old peer status",p.status,h.status);}
  const db=t.driver_authority, da=docs[db.api.git_blob], dp=docs[db.independent_peer.git_blob];
  ck(t.module+":driver API",pin3(at(da,db.api_driver_path)),t.public_type_audit.source);
  ck(t.module+":driver peer",pin3(at(dp,db.peer_driver_path)),t.public_type_audit.source);
  ck(t.module+":driver status",dp.status,db.peer_status);
  if(db.api_driver_text_path)ck(t.module+":whole driver",at(da,db.api_driver_text_path),texts[t.public_type_audit.source.git_blob]);
  const decls=at(api,t.type_authority.declarations_path).filter(d=>t.type_authority.public_predicate==="NOT_PRIVATE"?!d.private:d.visibility==="public");
  const rs=ty.rows.filter(r=>r.source_index===t.index);
  ck(t.module+":public count",decls.length,t.public_type_count);ck(t.module+":type count",rs.length,t.public_type_count);
  for(let j=0;j<rs.length;j++){
   const r=rs[j],d=decls[j],q=at(da,r.type_contract_path),name=r.qualified_name;
   ck(name+":declaration path",at(api,r.source_declaration_path),d);
   ck(name+":declaration text",d[r.source_declaration_text_key],r.complete_source_declaration);
   ck(name+":declaration name",d[r.source_declaration_name_key],r.source_declaration_name);
   ck(name+":full header",q[r.type_header_key],r.complete_source_header);
   ck(name+":full type",q.full_type||q.complete_type,r.complete_source_type);
   ck(name+":qualified name",q.qualified_name||q.name,name);
   ck(name+":header span",texts[t.source.git_blob].slice(r.source_header_start_utf16,r.source_header_end_utf16),r.complete_source_header);
   ck(name+":example span",texts[t.public_type_audit.source.git_blob].slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
   ck(name+":header identity",H.textPin(r.complete_source_header),r.source_header_identity);
   ck(name+":example identity",H.textPin(r.complete_imported_example),r.imported_example_identity);
   const ex=q.imported_example||q.complete_imported_example||q.full_example||q.full_imported_example||
    "example :\n  ("+(q.full_type||q.complete_type).replaceAll("\n","\n   ")+") :=\n  @"+name;
   ck(name+":literal example",ex,r.complete_imported_example);
  }
 }
 const old=input.parent_controller,cur=input.controller;
 function body(text,name){const start=text.search(new RegExp("^def "+name+"\\(","m"));if(start<0)return null;const tail=text.slice(start+1),next=tail.search(/^(?:def |class |if __name__)/m);return text.slice(start,next<0?text.length:start+1+next);}
 for(const name of input.literal_functions)ck("literal function "+name,body(old,name),body(cur,name));
 let x=old;for(const r of input.controller_regions){ck("forward region "+r.offset,x.slice(r.offset,r.offset+r.before.length),r.before);x=x.slice(0,r.offset)+r.after+x.slice(r.offset+r.before.length);}ck("complete forward",x,cur);
 for(const r of [...input.controller_regions].reverse()){ck("reverse region "+r.offset,x.slice(r.offset,r.offset+r.after.length),r.after);x=x.slice(0,r.offset)+r.before+x.slice(r.offset+r.after.length);}ck("complete reverse",x,old);
 const ps=input.graph.providers,selected=input.graph.selected;
 ck("47 providers",ps.length,47);ck("34252224 object bytes",ps.reduce((s,p)=>s+p.object.bytes,0),34252224);
 ck("22 native and affine",ps.filter(p=>p.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,22);
 ck("25 original named scopes",ps.filter(p=>p.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
 const seen=new Set(["Std","Lean"]);for(const p of [...ps,...selected]){ck("topology "+p.module,!seen.has(p.module)&&p.imports.every(n=>seen.has(n)));seen.add(p.module);}
 const all=new Map([...ps,...selected].map(p=>[p.module,p])),reach=new Set();
 function visit(n){if(["Std","Lean"].includes(n)||reach.has(n))return;const p=all.get(n);if(!p){ck("missing "+n,false);return;}reach.add(n);p.imports.forEach(visit);}
 selected.forEach(p=>visit(p.module));ck("necessary61",reach.size,61);ck("no extras",[...all.keys()].filter(n=>!reach.has(n)),[]);
 ck("940 excluded",input.context.count,940);ck("sorted exact union",input.context.excluded_source_ids,[...input.prior_context.excluded_source_ids,...input.context.entered_guard28.map(r=>r.source.git_blob)].sort());
 ck("only actual28 entries",input.context.entered_guard28,input.adoption.consumed);ck("four actual uninvoked",input.context.guard28_uninvoked,input.adoption.uninvoked);
 ck("no source reentry",ts.every(t=>!input.context.excluded_source_ids.includes(t.source.git_blob)));
 ck("old38 helper literal",cur.includes(input.old38_helper));ck("saved42 helper literal",cur.includes(input.saved42_helper));ck("affine helper literal",cur.includes(input.affine_helper));
 ck("actual28 before affine before runtime",cur.indexOf("adopted28=restore_adopted_guard28")<cur.indexOf("affine=restore_saved_affine")&&cur.indexOf("affine=restore_saved_affine")<cur.indexOf("lean=install_runtime(m)",cur.indexOf("def main()")));
 ck("runtime activation filename",cur.includes('"original-guard29-ACTIVATE.json"'));
 ck("workflow activation filename",input.workflow.includes('"original-guard29-ACTIVATE.json"'));
 return {schema:"P196_GUARD29_BOUNDED_AUTHOR_STATIC_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,source_provider_type_execution:0,original_endpoint_requests:0};
}
