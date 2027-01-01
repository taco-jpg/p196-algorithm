function checkFirstContactDelivery(I,H){
  const checks=[];
  const eq=(name,a,b)=>checks.push({name,pass:H.canonical(a)===H.canonical(b)});
  const ok=(name,x)=>checks.push({name,pass:!!x});
  const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  for(const [name,w] of Object.entries(I.files)){
    eq(name+" whole UTF-8 identity",H.textPin(w.raw),pin(w.pin));
    ok(name+" full readback",w.readback===true);
  }
  const A=JSON.parse(I.files.api.raw), X=JSON.parse(I.files.index.raw);
  const M=JSON.parse(I.files.map.raw), P=JSON.parse(I.files.append.raw);
  const Handoff=JSON.parse(I.files.handoff.raw), C=JSON.parse(I.files.closure.raw);
  const AC=JSON.parse(I.files.author_checks.raw);
  eq("INDEX exact subject",X.subject,A.subject);
  eq("INDEX exact counts",X.counts,A.counts);
  for(const [field,key] of [["source","source"],["driver","driver"],["API","api"],["INDEX","index"],["MAP","map"],["whole_addition_inverse","inverse"],["source_closure","closure"]]){
    eq("HANDOFF "+field+" pin",pin(Handoff[field]),pin(I.files[key].pin));
  }
  eq("APPEND exact base map",pin(P.after),pin(I.files.map.pin));
  eq("Standalone closure complete API view",A.complete_source_closure,{...C,reference:{file:pin(I.files.closure.pin),...C.reference}});
  eq("HANDOFF qualification counts",Handoff.qualification_counts,C.counts);
  eq("Author check record pin",pin(X.checks.reference),pin(I.files.author_checks.pin));
  eq("Author check comparisons",X.checks.comparisons,AC.comparisons);
  eq("Author check zero failures",X.checks.failures,0);
  eq("Author actual failure count",AC.failures,0);
  eq("INDEX parent peer",X.parent_peer,A.current_authority.first_peer);
  eq("HANDOFF public type count",Handoff.public_types,3);
  eq("HANDOFF ordered audit count",Handoff.ordered_audits,3);
  eq("HANDOFF private literal count",Handoff.private_literal_adapters,7);
  eq("HANDOFF defining contract count",Handoff.direct_contracts,42);
  const rows=[...M.entries,...P.entries], root="research/checkpoints/494839-original-first-contact/";
  eq("Mapped path count",rows.length,12);
  eq("Mapped path uniqueness",new Set(rows.map(r=>r.path)).size,12);
  eq("Readback path count",I.readbacks.length,12);
  eq("Readback path uniqueness",new Set(I.readbacks.map(r=>r.path)).size,12);
  const got=Object.fromEntries(I.readbacks.map(r=>[r.path,r]));
  for(const r of rows){
    ok(r.path+" scope",r.path.startsWith(root)&&!r.path.includes("..")&&!r.path.includes("\\")&&!r.path.includes("ACTIVATE"));
    eq(r.path+" mode and type",[r.mode,r.type],["100644","blob"]);
    const rb=got[r.path];
    ok(r.path+" complete readback",rb?.readback===true);
    eq(r.path+" exact physical pin",rb?pin(rb.pin):null,{git_blob:r.sha,bytes:r.bytes,sha256:r.sha256});
  }
  for(const [leaf,key] of [["SOURCE.lean.txt","source"],["IMPORTED_PUBLIC_TYPES.lean.txt","driver"],["API.json","api"],["SOURCE_CLOSURE.json","closure"],["ADDITION_INVERSE.json","inverse"],["INDEX.json","index"],["HANDOFF.json","handoff"]]){
    const r=rows.find(r=>r.path===root+leaf);
    eq(leaf+" exact mapped subject",r?{git_blob:r.sha,bytes:r.bytes,sha256:r.sha256}:null,pin(I.files[key].pin));
  }
  eq("HANDOFF zero execution",Handoff.execution,{source:0,driver:0,providers:0,native:0,original_endpoints:0,refs:0});
  eq("MAP no ref actions",M.ref_actions,0);
  eq("APPEND no ref actions",P.ref_actions,0);
  return {schema:"P196_FIRST_CONTACT_FINAL_DELIVERY_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(c=>!c.pass),execution:{source:0,driver:0,providers:0,native:0,original_endpoints:0,refs:0}};
}
