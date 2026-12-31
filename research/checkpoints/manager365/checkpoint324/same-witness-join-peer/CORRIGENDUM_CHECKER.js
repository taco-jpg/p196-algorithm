
function check411Corrigendum(O,S,Ctext,Ptext,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)}),yes=(name,x)=>checks.push({name,pass:!!x});
 const C=JSON.parse(Ctext),P=JSON.parse(Ptext),A=JSON.parse(S.API),OldA=JSON.parse(O.API),V=JSON.parse(S.INVERSE),OldV=JSON.parse(O.INVERSE);
 eq("corrigendum whole complete receipt",H.ident(Ctext),P.complete);
 eq("corrigendum original author complete",C.original_author_complete,H.ident(O.AUTHOR_COMPLETE));
 eq("corrigendum original author receipt",C.original_author_receipt,H.ident(O.AUTHOR_RECEIPT));
 eq("corrigendum source remains literal",C.source,H.ident(O.SOURCE));
 eq("receipt source remains literal",P.source,H.ident(S.SOURCE));
 eq("selected SOURCE unchanged",S.SOURCE,O.SOURCE);
 eq("corrigendum nine records",C.records.length,9);
 eq("receipt nine records",P.members.length,9);
 for(const r of C.records){
  eq("corrigendum whole member "+r.path,H.ident(r.body),r.identity);
  const m=P.members.filter(x=>x.path===r.path);eq("receipt unique member "+r.path,m.length,1);
  if(m.length===1)eq("receipt exact member "+r.path,{bytes:m[0].bytes,sha256:m[0].sha256,git_blob:m[0].git_blob},r.identity);
 }
 for(const [key,name,path]of [["PUBLIC","public","audit/PUBLIC_FULL_4_29_2.lean.txt"],["FULL","full","audit/FULL_329_2601_180.lean.txt"],["API","api","API.json"],["INVERSE","inverse","INVERSE.json"]]){
  eq("selected "+key+" metadata",C.selected[name],H.ident(S[key]));
  eq("selected "+key+" exact member",C.records.find(r=>r.path===path).body,S[key]);
 }
 for(const k of Object.keys(OldA).filter(k=>!["schema","public_audit","full_audit"].includes(k)))eq("API unchanged "+k,A[k],OldA[k]);
 eq("API corrected schema",A.schema,"p196.manager365.same-witness-exit-join.api.v2");
 eq("API only appended correction field",Object.keys(A).filter(k=>!(k in OldA)),["audit_correction"]);
 for(const k of Object.keys(OldV).filter(k=>!["schema","audit_after"].includes(k)))eq("inverse unchanged "+k,V[k],OldV[k]);
 eq("inverse only appended correction field",Object.keys(V).filter(k=>!(k in OldV)),["audit_scope_correction"]);
 const correction=V.audit_scope_correction;
 eq("correction exact canonical open",correction.line,"open Direct196Nongrowth.TwoEntryTenEightExcludedExitJoin\n");
 eq("correction original public",correction.original_public,H.ident(O.PUBLIC));
 eq("correction original full",correction.original_full,H.ident(O.FULL));
 eq("correction selected public",correction.corrected_public,H.ident(S.PUBLIC));
 eq("correction selected full",correction.corrected_full,H.ident(S.FULL));
 eq("correction preserves finding",correction.finding,"6ebdbbba14bee3f980e87e19f646e1f1343759e0");
 eq("correction preserves initial 853/854",correction.original_peer_core,{passed:853,total:854});
 eq("unchanged public/full counts",C.counts,{public:[4,29,2],full:[329,2601,180],checks:130,passed:130,members:9});
 eq("current author native status",C.execution,{native:false,lean_elaboration:false,axiom_output:false,ref_mutation:false});
 eq("receipt native status",P.execution,{native:false,lean_elaboration:false,executed_axiom_query:false,provider_replay:false,ref_mutation:false});
 yes("corrected status remains uncompiled",C.status.includes("UNCOMPILED")&&P.status.includes("UNCOMPILED"));
 return{schema:"p196.review392.join411.corrected-custody-checks.v1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,native:false};
}

