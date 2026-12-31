function checkCatalogue(I,R,L,S64,S65,textPin){
 const checks=[];const ck=(name,ok,details)=>checks.push({name,ok:!!ok,...(!ok?{details}: {})});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const reg=new Map(R.map(x=>[x.module,x])),old=new Map(S64.subjects.map(x=>[x.module,x])),sel=new Map(S65.subjects.map(x=>[x.module,x])),used=new Set(L.consumed_source_ids);
 ck("canonical.registry.count",R.length===1084);ck("canonical.consumed.count",used.size===773);ck("native65.count",S65.subjects.length===62);
 ck("native65.new_math.zero",S65.counts.new_mathematical===0);ck("native65.audits",S65.counts.audits===425);ck("catalogue.count",I.subjects.length===12);
 ck("catalogue.unique.modules",new Set(I.subjects.map(x=>x.module)).size===12);ck("catalogue.unique.sources",new Set(I.subjects.map(x=>x.source.git_blob)).size===12);
 const missingOrder=new Map(I.subjects.map((x,j)=>[x.module,j]));
 for(const [j,s] of I.subjects.entries()){
  const q=I.whole_sources.find(x=>x.module===s.module),raw=q.full_source,p=textPin(raw),author=q.embedded_author_subject,peer=q.embedded_peer_subject;
  ck(s.module+".full_source_pin",eq(p,s.source));ck(s.module+".author_pin",eq(author.source,s.source));
  ck(s.module+".not_accepted",!reg.has(s.module));ck(s.module+".not_selected64",!old.has(s.module));ck(s.module+".not_selected65",!sel.has(s.module));ck(s.module+".not_consumed",!used.has(s.source.git_blob));
  ck(s.module+".literal_imports",eq([...raw.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]),s.imports));
  ck(s.module+".author_imports",eq(author.imports||q.embedded_api_source_metadata.imports,s.imports));ck(s.module+".options",eq(raw.match(/^set_option .+$/gm)||[],s.options));
  ck(s.module+".literal_audits",eq(raw.match(/^#print axioms .+$/gm)||[],s.literal_ordered_audits));
  ck(s.module+".audit_counts",s.audits.length===s.literal_ordered_audits.length);
  const ns=raw.match(/^namespace (\S+)/m)?.[1];
  ck(s.module+".public_expected_audits",eq(s.audits,s.literal_ordered_audits.map(x=>ns+"."+x.slice("#print axioms ".length))));
  for(const a of s.literal_ordered_audits){const name=a.slice("#print axioms ".length);ck(s.module+".audit_public."+name,!new RegExp("^private (?:theorem|def|lemma|abbrev) "+name+"(?:\\s|[:(])","m").test(raw));}
  for(const d of s.imports)if(missingOrder.has(d))ck(s.module+".parent_order."+d,missingOrder.get(d)<j);
  ck(s.module+".source_review_status",s.group==="NextSixth"?s.independent_peer.status==="PENDING_NOT_ASSERTED":s.independent_peer.status==="CLOSED_SOURCE_REVIEW_UNCOMPILED");
  if(peer)ck(s.module+".closed_peer_source",eq(peer.source,s.source));
 }
 ck("catalogue.audits.total",I.subjects.reduce((s,x)=>s+x.audits.length,0)===98);
 ck("catalogue.bytes.total",I.subjects.reduce((s,x)=>s+x.source.bytes,0)===168444);
 ck("next_sixth.pending_not_promoted",I.next_sixth_gap.author_status==="SOURCE_COMPLETE_UNCOMPILED_PENDING_INDEPENDENT_PEER");
 const g=I.current_graph,nm=new Map(g.nodes.map(x=>[x.module,x])),order=new Map(g.topological_modules.map((x,j)=>[x,j]));
 ck("graph.nodes",g.nodes.length===621);ck("graph.order.unique",order.size===621);ck("graph.no_missing",g.missing.length===0);ck("graph.no_cycles",g.cycles.length===0);
 ck("graph.status_counts",eq(g.status_counts,{DEFERRED_FOLLOWUP_UNINVOKED:17,ACCEPTED1084_RESTORE_ONLY:558,NATIVE65_SELECTED_UNINVOKED:46}));
 let edges=0;
 for(const n of g.nodes){const cur=reg.get(n.module)||sel.get(n.module)||n;ck(n.module+".current_source",eq(cur.source,n.source));ck(n.module+".current_imports",eq(cur.imports,n.imports));
  for(const d of n.imports)if(d.startsWith("P196.")){edges++;ck(n.module+".resolved."+d,nm.has(d));ck(n.module+".ordered."+d,order.get(d)<order.get(n.module));}
 }
 ck("graph.project_edges",edges===1295);ck("current_source_rebindings",I.source_rebindings.length===4);
 for(const x of I.source_rebindings){const cur=sel.get(x.module);ck(x.module+".fresh_rebinding",cur&&eq(cur.source,x.current)&&used.has(x.historical.git_blob)&&!used.has(x.current.git_blob));}
 ck("execution.zero",Object.values(I.execution).every(x=>x===0));
 return {schema:"P196_R13_DEFERRED_PARENT_CATALOGUE_CHECKS_V1",scope:"Byte, module, import, audit, status and authority comparisons only; no source or theorem evaluation.",checks,summary:{checks:checks.length,failures:checks.filter(x=>!x.ok).length},review_gap:{pair:"NextSixth",status:"PENDING_NOT_ASSERTED",not_a_new_mathematical_finding:true}};
}
