function qualifyPaddingNormalized173(d,H){
 const eq=H.equal,pin=H.textPin,checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass});
 const P=d.providers.data,old=d.priorProviders.data,C=d.current.data,A=d.adoption.data,R=d.ratification.data,B=d.checkpointReadback.data;
 for(const[k,w]of Object.entries(d))if(w?.raw&&w.pin)ck("whole document "+k,eq(pin(w.raw),w.pin));
 ck("exact adopted173 count",P.providers.length===173&&P.counts.providers===173&&R.counts.providers===173);
 ck("first171 complete scopes literal",eq(P.providers.slice(0,171),old.providers)&&eq(P.retained_actual171,d.priorProviders.pin));
 ck("exact current1099 authority",C.count===1099&&eq(C.native28_adoption,d.adoption.pin)&&eq(P.adoption,d.adoption.pin)&&eq(P.current1099,d.current.pin)&&eq(R.providers,d.providers.pin)&&eq(R.current,d.current.pin)&&eq(R.adoption,d.adoption.pin));
 ck("exact union of consumed identities",eq(C.excluded_source_ids,[...new Set([...d.priorCurrent.data.excluded_source_ids,...A.consumed.map(x=>x.source.git_blob)])].sort()));
 ck("exact measured partition",A.source_and_type_admissions.length===2&&A.consumed.length===6&&A.rejected_sources.length===4&&A.uninvoked.length===0&&A.unresolved_sources.length===0&&A.no_source_entry.length===0);
 ck("object bytes90506944",P.providers.reduce((s,r)=>s+r.object.bytes,0)===90506944&&P.counts.total_object_bytes===90506944&&R.counts.object_bytes===90506944);
 ck("exact actual28 execution",R.execution.actual_observer_invocations===1&&R.execution.complete_observer_results===1&&R.execution.actual_adopter_invocations===1&&R.execution.complete_adopter_results===1&&R.execution.distinct_adopter_results===1&&R.execution.original_log_requests===1&&R.execution.prior_provider_or_type_replays===0);
 ck("physical CP731 exact",B.commit==="eb9e5afabf21a172434a7712630f7e57249f6eaa"&&B.status==="ALL_PATHS_MATCH"&&B.paths===13&&B.mismatches===0&&B.checks.length===13&&B.checks.every(x=>x.matched));
 for(const[k,w]of [["PROVIDERS173.json",d.providers],["CURRENT1099.json",d.current],["ADOPTION.json",d.adoption],["ROOT_RATIFICATION.json",d.ratification]])ck("physical authority "+k,B.checks.some(x=>x.path.endsWith("/"+k)&&x.sha===w.pin.git_blob&&x.matched));
 const subjects=[];
 for(const pre of ["padding","normalized"]){
  const a=d[pre+"API"],q=d[pre+"Qualification"],peer=d[pre+"Peer"],rows=[];
  ck(pre+" exact closed peer",peer.data.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&peer.data.findings.length===0&&eq(peer.data.subject.source,a.data.subject.source)&&eq(peer.data.subject.driver,a.data.subject.driver)&&eq(peer.data.subject.API,a.pin));
  ck(pre+" own fresh uncompiled",!C.excluded_source_ids.includes(a.data.subject.source.git_blob)&&!P.providers.some(x=>x.module===a.data.subject.module));
  for(let j=0;j<q.data.qualified_parent_rows.length;j++){
   const r=q.data.qualified_parent_rows[j],i=P.providers.findIndex(x=>x.module===r.module),v=P.providers[i];
   ck(pre+" complete qualified scope "+r.module,i>=0&&eq(v,r.complete_original_scope));
   ck(pre+" exact source/object "+r.module,i>=0&&eq(v.source,r.source)&&eq(v.object,r.object));
   ck(pre+" retained historical locator "+r.module,eq(r.authority,d.priorProviders.pin)&&eq(old.providers[r.path[1]],v));
   rows.push({module:r.module,source:r.source,object:r.object,current_authority:d.providers.pin,current_path:["providers",i],retained_full_scope:{document:q.pin,path:["qualified_parent_rows",j,"complete_original_scope"]}});
  }
  ck(pre+" complete ancestor count",rows.length===(pre==="padding"?14:17));
  subjects.push({module:a.data.subject.module,source:a.data.subject.source,driver:a.data.subject.driver,API:a.pin,peer:peer.pin,closure:a.data.dependency_closure.document,qualified_parent_rows:rows,pending_parents:pre==="padding"?[]:[{module:d.paddingAPI.data.subject.module,source:d.paddingAPI.data.subject.source,driver:d.paddingAPI.data.subject.driver,API:d.paddingAPI.pin,peer:d.paddingPeer.pin,object:null,native_status:"SOURCE_ONLY_UNCOMPILED"}]});
 }
 const parent=d.normalizedAPI.data.parents[0];
 ck("Normalized current pending parent exact",eq(parent.source,d.paddingAPI.data.subject.source)&&eq(parent.driver,d.paddingAPI.data.subject.driver)&&eq(parent.API,d.paddingAPI.pin)&&parent.object===null&&parent.source_peer===null);
 ck("historical Padding failure retained",C.excluded_source_ids.includes("9a7409aa62fba779b23b69220bc9e69917a811c8")&&A.rejected_sources.some(x=>x.source.git_blob==="9a7409aa62fba779b23b69220bc9e69917a811c8"));
 const findings=checks.filter(x=>!x.pass);
 return{schema:"P196_PADDING_NORMALIZED_ACTUAL173_JOIN_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED",comparisons:checks.length,findings,checks,subjects};
}