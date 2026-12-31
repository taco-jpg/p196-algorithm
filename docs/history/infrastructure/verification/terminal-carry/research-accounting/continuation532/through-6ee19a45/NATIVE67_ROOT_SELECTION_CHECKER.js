function checkSelection67(s,old,D,R,C,sources,repairs,peers,adoption,H){
 const checks=[],findings=[],ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push(name);},eq=(n,a,b)=>ck(n,H.equal(a,b));
 eq("counts",s.counts,{selected:53,audits:319,source_bytes:987971,unchanged_uninvoked:49,measured_repairs:4,accepted:1093,consumed:786});eq("adoption",s.original66_adoption,adoption);ck("preparation only",s.execution_authorized===false);
 const accepted=new Set(R.map(x=>x.module)),consumed=new Set(C.consumed_source_ids),seen=new Set(),ids=[],ui=[],ri=[];let audits=0,bytes=0;
 for(const sub of s.subjects){
  const i=sub.index,o=old.subjects[sub.original66_index],d=D[sub.original66_index],raw=sources[sub.source.git_blob];ck("index "+i,i===ids.length);ids.push(sub.source.git_blob);
  eq("module "+i,sub.module,o.module);eq("original "+i,sub.original66_source,o.source);eq("source "+i,H.textPin(raw),sub.source);
  eq("imports unchanged "+i,sub.imports,o.imports);eq("imports literal "+i,[...raw.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),sub.imports);
  eq("audits unchanged "+i,sub.audits,o.audits);eq("audits literal "+i,[...raw.matchAll(/^#print axioms .+$/gm)].map(x=>x[0]),sub.literal_ordered_audits);eq("options "+i,[...raw.matchAll(/^set_option .+$/gm)].map(x=>x[0]),sub.options);
  ck("fresh unconsumed "+i,!consumed.has(sub.source.git_blob)&&!accepted.has(sub.module));
  for(const imp of sub.imports)ck("topological "+i+" "+imp,!imp.startsWith("P196.")||accepted.has(imp)||seen.has(imp));
  if(sub.partition==="unchanged_original66_uninvoked"){ui.push(sub.original66_index);eq("exact old source "+i,sub.source,o.source);ck("original no entry "+i,d.status==="EXPLICIT_UNINVOKED"&&d.original_invocations===0);}
  else {ri.push(sub.original66_index);ck("measured rejected "+i,sub.partition==="measured_original66_repair"&&d.status==="REJECTED"&&d.original_invocations===1);eq("exact repaired source "+i,sub.source,repairs[sub.original66_index]);eq("closed peer "+i,sub.source_review_authority.independent_peer.git_blob,peers[sub.original66_index]);eq("current authority "+i,sub.source_review_authority.source,sub.source);eq("current adoption "+i,sub.source_review_authority.canonical_adoption,adoption);}
  seen.add(sub.module);audits+=sub.audits.length;bytes+=sub.source.bytes;
 }
 ck("53 unique",ids.length===53&&new Set(ids).size===53&&seen.size===53);eq("319 audits",audits,319);eq("987971 bytes",bytes,987971);eq("all49",ui,D.filter(x=>x.status==="EXPLICIT_UNINVOKED").map(x=>x.index));eq("four repairs",ri,[1,24,38,55]);
 eq("complete ordered edges",s.ordered_import_edges,s.subjects.flatMap(x=>x.imports.map(to=>({from:x.module,to,kind:to.startsWith("P196.")?"project":"sdk"}))));
 return {schema:"P196_ROOT_NATIVE67_SELECTION_REVIEW_V1",status:findings.length?"FINDINGS":"CLOSED_SELECTION_ONLY",check_count:checks.length,findings,checks,counts:s.counts,controller_transport_activation_review:"SEPARATE_PENDING",lean_invocations:0};
}
