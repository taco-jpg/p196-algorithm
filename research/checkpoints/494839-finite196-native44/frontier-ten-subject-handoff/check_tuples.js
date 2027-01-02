function checkNative44TupleInventory(I,H){
 const R=I.subjects,checks=[],ck=(name,x)=>checks.push({name,ok:!!x}),eq=(name,a,b)=>ck(name,H.equal(a,b)),records=[];
 for(let i=0;i<R.length;i++){
  const r=R[i],w=I.records[i],A=JSON.parse(w.API.raw),P=JSON.parse(w.peer.raw);
  for(const k of ["source","driver","API","peer"]){eq(i+" tuple "+k,r[k],w[k].pin);eq(i+" whole "+k+" hash",H.textPin(w[k].raw),w[k].pin);}
  eq(i+" API source",A.subject.source,r.source);eq(i+" API driver",A.subject.driver,r.driver);
  eq(i+" peer source",P.subject.source,r.source);eq(i+" peer driver",P.subject.driver,r.driver);eq(i+" peer API",P.subject.API,r.API);eq(i+" literal peer status",P.status,r.peer_status);ck(i+" peer findings empty",P.findings.length===0);
  eq(i+" complete source field",A.full_source_utf8??A.subject.full_source_utf8,w.source.raw);
  eq(i+" closure pointer",A.dependency_closure.document??A.dependency_closure,r.closure);eq(i+" public type count",A.public_types.length,r.public_type_count);
  const sa=Array.from(w.source.raw.matchAll(/^#print axioms (.+)$/gm),x=>x[1].trim()),da=Array.from(w.driver.raw.matchAll(/^#print axioms (.+)$/gm),x=>x[1].trim()),names=A.public_types.map(t=>t.qualified_name);
  eq(i+" ordered raw source audits",sa,r.ordered_source_audits_raw);eq(i+" ordered raw driver audits",da,r.ordered_driver_audits_raw);
  eq(i+" complete driver qualified audit names",da,names);eq(i+" canonical source audit names",r.ordered_source_audits,names);eq(i+" canonical driver audit names",r.ordered_driver_audits,names);
  ck(i+" source audit resolution",sa.length===names.length&&sa.every((x,k)=>x===names[k]||r.module+"."+x===names[k]));
  if(sa.some((x,k)=>x!==names[k]))ck(i+" namespace-local source audits",w.source.raw.includes("namespace "+r.module)&&w.source.raw.lastIndexOf("end "+r.module)>w.source.raw.lastIndexOf("#print axioms"));
  ck(i+" type audit counts",sa.length===r.public_type_count&&da.length===r.public_type_count);
  ck(i+" selected parents precede child",r.selected_direct_dependencies.every(j=>j<i));
  records.push({index:i,source:w.source.pin,driver:w.driver.pin,API:w.API.pin,peer:w.peer.pin,closure:r.closure,public_type_count:r.public_type_count,source_audit_count:sa.length,driver_audit_count:da.length});
 }
 ck("ten subjects",R.length===10);ck("33 types",R.reduce((n,r)=>n+r.public_type_count,0)===33);ck("33 source audits",R.reduce((n,r)=>n+r.source_audit_count,0)===33);ck("33 driver audits",R.reduce((n,r)=>n+r.driver_audit_count,0)===33);
 ck("source bytes 87839",R.reduce((n,r)=>n+r.source.bytes,0)===87839);ck("driver bytes 19981",R.reduce((n,r)=>n+r.driver.bytes,0)===19981);
 return{schema:"P196_NATIVE44_TUPLE_INVENTORY_CHECKS_V2",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),records,scope:"Read-only tuple, complete-source, raw and qualified audit names, and peer identity joins. This is not a native controller or compiler invocation."};
}
