function verifyConditional17(input,H){
 const p=input.plan,a=input.api,b=input.bundle,peers=input.peers.peers,old=input.registry1093,current=input.registry1103,sel=input.selection,ledger=input.ledger800,batch=input.batch,ad=input.adoption,ov=input.overlay;
 const checks=[];const c=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,x,y)=>c(name,H.equal(x,y));
 const nm=new Map(p.complete_graph.nodes.map(x=>[x.module,x])),am=new Map(current.map(x=>[x.module,x])),om=new Map(old.map(x=>[x.module,x])),sm=new Map(p.subjects.map(x=>[x.module,x])),ss=new Map(sel.subjects.map(x=>[x.module,x])),bm=new Map(b.sources.map(x=>[x.module,x])),rm=new Map([...batch.results,...batch.blocked].map(x=>[x.module,x]));
 eq("sizes",[p.subjects.length,b.sources.length,p.complete_graph.nodes.length,current.length,ledger.consumed_source_ids.length],[17,17,607,1103,800]);
 c("all17_unique",sm.size===17);c("all607_unique",nm.size===607);
 for(const r of old)eq("old_registry_literal."+r.module,r,am.get(r.module));
 for(const id of input.ledger786.consumed_source_ids)c("old_consumed_retained."+id,ledger.consumed_source_ids.includes(id));
 eq("old_consumed_relative_order",ledger.consumed_source_ids.filter(x=>input.ledger786.consumed_source_ids.includes(x)),input.ledger786.consumed_source_ids);
 for(const n of p.complete_graph.nodes){const historical=a.current_boundary.nodes.find(x=>x.module===n.module);eq("node_source."+n.module,n.source,historical?.source);eq("node_imports."+n.module,n.imports,historical?.imports);if(am.has(n.module)){eq("accepted_source."+n.module,n.source,am.get(n.module).source);eq("accepted_imports."+n.module,n.imports,am.get(n.module).imports);}else c("unresolved_or_subject."+n.module,sm.has(n.module)||ss.has(n.module));}
 for(const s of p.subjects){const raw=bm.get(s.module)?.full_source,pref=s.module+".";
  c(pref+"full_source",typeof raw==="string");if(typeof raw!=="string")continue;
  eq(pref+"source_hash",H.textPin(raw),s.source);eq(pref+"imports",(raw.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),s.imports);eq(pref+"options",raw.match(/^set_option .+$/gm)||[],s.options);eq(pref+"audit_commands",raw.match(/^#print axioms \S+$/gm)||[],s.literal_ordered_audits);
  const ns=raw.match(/^namespace (\S+)$/m)?.[1];eq(pref+"audit_names",s.literal_ordered_audits.map(x=>ns+"."+x.slice(14)),s.audits);
  c(pref+"audits_public",s.literal_ordered_audits.every(x=>!new RegExp("^private (?:theorem|def|abbrev|lemma) "+x.slice(14)+"\\b","m").test(raw)));
  const peer=peers.find(x=>x.pin.git_blob===s.source_review_authority.independent_peer.git_blob),ps=peer?.document.subjects.find(x=>x.module===s.module);
  c(pref+"peer_closed",peer?.document.status.startsWith("CLOSED"));eq(pref+"peer_source",ps?.source,s.source);c(pref+"author_api_bound",!!s.source_review_authority.complete_api?.git_blob);c(pref+"not_consumed",!ledger.consumed_source_ids.includes(s.source.git_blob));c(pref+"not_selected67",!ss.has(s.module));c(pref+"not_already_accepted",!am.has(s.module));
  for(const dep of s.imports)c(pref+"direct_import."+dep,nm.has(dep)||p.complete_graph.sdk_modules.includes(dep));
 }
 const positions=new Map(p.complete_graph.topological_modules.map((m,i)=>[m,i])),subjectPos=new Map(p.subjects.map((s,i)=>[s.module,i]));
 for(const e of p.complete_graph.project_edges){c("edge_exists."+e.from+"->"+e.to,nm.get(e.from)?.imports.includes(e.to));c("topological."+e.from+"->"+e.to,positions.get(e.to)<positions.get(e.from));}
 for(const s of p.subjects)for(const d of s.imports)if(sm.has(d))c("fresh_order."+s.module+"->"+d,subjectPos.get(d)<subjectPos.get(s.module));
 function walk(m,set=new Set()){if(set.has(m)||!nm.has(m))return set;set.add(m);nm.get(m).imports.forEach(x=>walk(x,set));return set;}
 for(const r of p.root_requirements){const closure=walk(r.module);c(r.module+".closure_count",closure.size===r.closure_count);eq(r.module+".provider_order",p.complete_graph.topological_modules.filter(m=>closure.has(m)&&am.has(m)),r.current_provider_modules);eq(r.module+".fresh_order",p.subjects.filter(s=>closure.has(s.module)).map(s=>({index:s.index,module:s.module,source:s.source})),r.fresh_outside_source_order);}
 eq("counts_source_bytes",p.subjects.reduce((x,s)=>x+s.source.bytes,0),585568);eq("counts_audits",p.subjects.reduce((x,s)=>x+s.audits.length,0),140);eq("counts_roles",[p.subjects.filter(x=>x.role==="PURE").length,p.subjects.filter(x=>x.role==="ACTUAL").length],[9,8]);
 eq("accepted_restore_order",p.complete_graph.topological_modules.filter(m=>am.has(m)),p.accepted_restore_order);eq("accepted_count",p.accepted_restore_order.length,567);
 eq("same32_indices",p.same32_original67_subjects.map(x=>x.native67_index),[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,24,25,27,29,32,33,34,41,42,43,44]);
 for(const x of p.same32_original67_subjects){eq("selected_source."+x.native67_index,x.source,ss.get(x.module)?.source);eq("reported_source."+x.native67_index,x.source,rm.get(x.module)?.source);}
 for(const x of ad.accepted_results){const row=am.get(x.module);eq("adopted_source."+x.index,row?.source,x.source);eq("adopted_object."+x.index,row?.object,x.object);}
 eq("overlay_new_accepted_count",ov.exact_new_accepted_rows_in_cone.length,9);for(const x of ov.exact_new_accepted_rows_in_cone)eq("overlay_exact_provider."+x.module,x,am.get(x.module));
 eq("overlay_rejected_indices",ov.remaining_original67.filter(x=>x.status==="CONSUMED_REJECTED_OLD_ID_HOLD").map(x=>x.native67_index),[9,32]);eq("overlay_remaining_uninvoked",ov.remaining_original67.filter(x=>x.status==="ORIGINAL67_EXPLICIT_UNINVOKED").length,21);
 for(const x of ov.remaining_original67)if(x.status==="CONSUMED_REJECTED_OLD_ID_HOLD")c("required_rejected_consumed."+x.native67_index,ledger.consumed_source_ids.includes(x.source.git_blob));
 c("not_selected_or_activated",p.execution.selection===0&&p.execution.activation===0);c("scope_note_bound",!!p.specification_scope_note.git_blob);
 return{schema:"P196_CONDITIONAL17_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{lean:0,source:0,provider:0,certificate:0,controller:0,native:0}};
}
