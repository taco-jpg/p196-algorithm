function checkSixthValuesCurrentOverlay(a,o,b,selection,rootPeers,textPin,extract,registry,ledger,adoption,priorLedger) {
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pe=(x,y)=>!!x&&!!y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
 const N=new Map(a.current_boundary.nodes.map(n=>[n.module,n])),W=new Map(a.whole_sources.map(w=>[w.module,w]));
 const S=new Map(selection.subjects.map(s=>[s.module,s])),R=new Map(b.results.map(r=>[r.source.git_blob,r])),U=new Set(b.uninvoked);
 ck("overlay34_selected",o.selected_dependency_rows.length===34);
 let cnt={PASS:0,REJECTED:0,UNINVOKED:0};
 for(const d of o.selected_dependency_rows){
  const n=N.get(d.module),s=S.get(d.module),r=R.get(d.source.git_blob),u=U.has(d.source.git_blob),q="original66."+d.index;
  ck(q+".source",pe(n?.source,d.source)&&pe(s?.source,d.source));
  ck(q+".module",!!s&&s.module===d.module&&(!r||r.module===d.module));
  ck(q+".index",n?.selection_index===d.index&&s?.index===d.index);
  ck(q+".one_disposition",!!r!==u);
  const st=r?r.status:u?"UNINVOKED":"UNKNOWN";cnt[st]=(cnt[st]||0)+1;
  ck(q+".reported_status",st===d.reported_status);
  ck(q+".full_batch_row",r?eq(r,d.batch_row):d.batch_row===null);
  ck(q+".status_label",d.current_status===(st==="PASS"?"ACCEPTED1093_RESTORE_ONLY":st==="REJECTED"?"ORIGINAL66_CONSUMED_REJECTED_NO_REENTRY":"ORIGINAL66_EXPLICIT_UNINVOKED"));
 }
 ck("overlay2pass2rejected30uninvoked",eq(cnt,{PASS:2,REJECTED:2,UNINVOKED:30}));
 ck("overlay2_fresh_substitutions",o.source_substitutions.length===2);
 for(const s of o.source_substitutions){
  const n=N.get(s.module),w=W.get(s.module),q="replacement."+s.original66_index;
  ck(q+".old_wholebody",!!w&&w.full_source===s.full_before&&pe(w.source,s.historical_source));
  ck(q+".before_identity",pe(textPin(s.full_before),s.historical_source));
  ck(q+".after_identity",pe(textPin(s.full_after),s.current_source));
  ck(q+".changed_identity",s.historical_source.git_blob!==s.current_source.git_blob);
  const im=raw=>[...raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck(q+".imports_literal",eq(im(s.full_before),im(s.full_after))&&eq(im(s.full_after),s.imports)&&eq(s.imports,n?.imports));
  const aud=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]);
  ck(q+".ordered_audits",eq(aud(s.full_before),aud(s.full_after))&&eq(aud(s.full_after),s.ordered_audits));
  const bd=extract(s.full_before),ad=extract(s.full_after);
  ck(q+".declaration_count",bd.length===ad.length&&bd.length===(s.original66_index===1?14:20));
  for(let i=0;i<ad.length;i++)ck(q+".header."+ad[i].name,bd[i].name===ad[i].name&&bd[i].full_type===ad[i].full_type);
  const r=R.get(s.historical_source.git_blob);
  ck(q+".consumed_rejected",r?.status==="REJECTED"&&r?.original_invocations===1&&r?.accepted_provider_invocations===0);
  ck(q+".fresh_absent_batch",!R.has(s.current_source.git_blob)&&!U.has(s.current_source.git_blob));
  const rp=rootPeers[s.original66_index];
  ck(q+".root_peer_closed",rp?.status.startsWith("CLOSED"));
  ck(q+".root_peer_source",s.original66_index===1?pe(rp.source,s.current_source):rp.sources.some(p=>pe(p,s.current_source)));
  ck(q+".root_peer_author",pe(rp.author_index,s.author_index));
  ck(q+".root_review_pin",pe(rp.review,s.independent_review));
 }
 const rej=[...R.values()].filter(r=>r.status==="REJECTED"&&N.has(r.module)&&N.get(r.module).source.git_blob===r.source.git_blob);
 ck("overlay.all_rejected_replaced",rej.length===2&&rej.every(r=>o.source_substitutions.some(s=>s.module===r.module&&pe(s.historical_source,r.source))));
 ck("overlay.no_false_extra_repair",[24,55].every(i=>!o.source_substitutions.some(s=>s.original66_index===i)));
 ck("overlay.current601",Object.values(o.current_graph_counts).reduce((n,v)=>n+v,0)===601);
 ck("overlay.no_own_source_change",eq(o.unchanged.own_source_pins,a.subjects.map(s=>s.source)));
 ck("overlay.Root_adoption_only",o.original66.canonical_adoption?.git_blob==="cf2cd7c9d1bffc4c896dc1715ee157dcc52589d0"&&o.original66.source_or_provider_reentry_allowed===false);
 const CR=new Map(registry.map(r=>[r.module,r])),CL=new Set(ledger.consumed_source_ids);
 ck("canonical.registry_count",registry.length===1093);
 ck("canonical.ledger_count",ledger.count===786&&CL.size===786);
 ck("canonical.Root_status",adoption.status==="CLOSED_NATIVE_VERIFIED_ORIGINAL_RESULTS_ADOPTED");
 ck("canonical.Root_counts",adoption.counts.pass===9&&adoption.counts.rejected===4&&adoption.counts.uninvoked===49&&adoption.counts.native_audits===106);
 ck("canonical.registry_pin",pe(o.canonical_baseline.registry,adoption.canonical_registry));
 ck("canonical.ledger_pin",pe(o.canonical_baseline.consumption,adoption.canonical_consumption));
 ck("canonical.all_old_consumed_retained",priorLedger.consumed_source_ids.every(s=>CL.has(s)));
 const appended=[...CL].filter(s=>!priorLedger.consumed_source_ids.includes(s));
 ck("canonical.only13_original_consumed",appended.length===13&&appended.every(s=>R.has(s)));
 let accepted=0;
 for(const n of a.current_boundary.nodes){
   const row=CR.get(n.module),oldaccepted=n.status==="ACCEPTED1084_RESTORE_ONLY",pass=R.get(n.source.git_blob)?.status==="PASS";
   if(oldaccepted||pass){
     accepted++;const q="canonical.accepted."+n.module;
     ck(q+".source",pe(row?.source,n.source));
     ck(q+".imports",eq(row?.imports,n.imports));
     if(oldaccepted)ck(q+".old_object",row?.object.bytes===n.accepted_object.bytes&&row?.object.sha256===n.accepted_object.sha256);
     else{
       const orig=R.get(n.source.git_blob),ar=adoption.accepted_results.find(r=>r.module===n.module);
       ck(q+".Root_adopted_row",!!ar&&pe(ar.source,n.source));
       ck(q+".original_object",row?.object.bytes===orig.candidate_object.bytes&&row?.object.sha256===orig.candidate_object.sha256);
     }
   }
 }
 ck("canonical556_accepted_closure",accepted===556&&o.current_graph_counts.ACCEPTED1093_RESTORE_ONLY===556);
 for(const s of o.source_substitutions){ck("canonical.rejected_consumed."+s.original66_index,CL.has(s.historical_source.git_blob));ck("canonical.fresh_unconsumed."+s.original66_index,!CL.has(s.current_source.git_blob));}
 for(const s of a.subjects)ck("canonical.own_unconsumed."+s.module,!CL.has(s.source.git_blob));
 ck("overlay.execution_zero",Object.values(o.execution).every(v=>v===0));
 return {schema:"P196_SIXTH_VALUES_ACTUAL_CURRENT_OVERLAY_CHECKS_V1",count:checks.length,checks,failed:checks.filter(c=>!c.ok),scope:"Exact source/receipt-BATCH/current-repair integration only; no theorem execution or admission."};
}
