function checkGuard26ObserverDelivery(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const A=I.api.doc,X=I.index.doc,F=I.handoff.doc,M=I.map.doc,N=I.append.doc,P=I.plan.doc;
 const subjects={source:I.source.pin,plan:I.plan.pin,schema:I.schema.pin,whole_inverse:I.inverse.pin};
 for(const [k,p]of Object.entries(subjects)){eq("API exact "+k,A.subject[k],pin(p));eq("Handoff exact "+k,F.subject[k],pin(p));}
 eq("Index source",X.source,pin(I.source.pin));eq("Index plan",X.plan,pin(I.plan.pin));eq("Index schema",X.input_schema,pin(I.schema.pin));eq("Index inverse",X.whole_inverse,pin(I.inverse.pin));
 eq("API exact frozen triple",A.frozen,P.frozen);eq("Index exact frozen triple",X.frozen,P.frozen);
 eq("API exact current counts",A.counts,P.counts);eq("API exact manifest",A.control_manifest,P.manifest);eq("API exact selection",A.control_selection,P.selection);
 eq("API exact parent source",A.parent.source,P.parent_observer);eq("API exact parent plan",A.parent.plan,P.parent_plan);
 eq("API parent peer",A.parent.closed_peer.git_blob,P.guard25_consumption_snapshot.observer_peer.git_blob);
 eq("Index exact API",X.api,pin(I.api.pin));eq("Handoff exact API",F.api,pin(I.api.pin));eq("Handoff exact index",F.index,pin(I.index.pin));eq("Handoff exact map",F.map,pin(I.map.pin));
 eq("Append exact base map",N.main_map,pin(I.map.pin));
 for(const [k,p]of [["fixture",I.fixture.pin],["runner",I.runner.pin],["results",I.results.pin]])eq("API exact synthetic "+k,A.verification[k],pin(p));
 eq("Index verification unchanged",X.verification,A.verification);eq("Handoff verification unchanged",F.verification,A.verification);
 eq("Exactly eight supplied cases",A.verification.synthetic_cases,8);eq("Exactly eight supplied passes",A.verification.synthetic_passes,8);
 eq("Exact current exported function",A.exported_function,"observeOriginalGuard26(planRaw,input,readMember)");
 eq("No actual author evidence or endpoint actions",A.execution,{actual_evidence_reads:0,original_endpoint_requests:0,compiler_or_provider_invocations:0,ref_mutations:0});
 const rows=[...M.files,...N.files],seen=new Set(),by=new Map(I.readback.map(x=>[x.sha,x]));
 eq("Exactly eighteen author delivery paths",rows.length,18);
 for(const r of rows){
  ok("Safe unique scoped path "+r.path,r.path.startsWith("research/checkpoints/494839-original-guard26-result-observer/")&&!r.path.includes("..")&&!seen.has(r.path)&&!r.path.endsWith("ACTIVATE.json"));seen.add(r.path);
  const w=by.get(r.git_blob);eq("Whole readback identity "+r.path,w&&pin(w.pin),pin(r));ok("Readback complete "+r.path,w&&w.readback===true&&!w.error);
 }
 eq("Published source leaf",pin(rows.find(r=>r.path.endsWith("/observe_original_guard26.js"))),pin(I.source.pin));
 eq("Published expected plan leaf",pin(rows.find(r=>r.path.endsWith("/EXPECTED_PLAN.json"))),pin(I.plan.pin));
 eq("Published schema leaf",pin(rows.find(r=>r.path.endsWith("/INPUT_SCHEMA.json"))),pin(I.schema.pin));
 eq("Published inverse leaf",pin(rows.find(r=>r.path.endsWith("/WHOLE_SOURCE_INVERSE.json"))),pin(I.inverse.pin));
 eq("Author handoff historical peer matches preserved first review",F.peer.review,I.initial_peer.git_blob);
 eq("Current peer preserves historical subject",I.current_peer.doc.subject,I.initial_peer.doc.subject);
 eq("Current peer preserves historical checks",I.current_peer.doc.checks,I.initial_peer.doc.checks);
 return {schema:"P196_GUARD26_OBSERVER_DISTINCT_DELIVERY_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),paths:rows.length,execution:{observer:0,actual_evidence:0,source:0,controller:0,endpoint:0,ref:0}};
}
