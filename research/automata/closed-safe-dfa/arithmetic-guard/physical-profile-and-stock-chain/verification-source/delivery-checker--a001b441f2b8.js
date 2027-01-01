function verifyGuard26Delivery(I,H){
 const ck=[],check=(n,p)=>ck.push({name:n,pass:!!p}),eq=(a,b)=>H.canonical(a)===H.canonical(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pin=(s,p)=>eq(H.textPin(s),p3(p)),a=I.api,inter=I.inter;
 check("API exact primary controls",eq(a.subject,inter.primary));check("API exact interface",eq(a.interface,I.interfacePin));check("API exact parent",eq(a.parent,inter.parent));check("API exact whole inverses",eq(a.whole_inverses,inter.whole_inverses));check("API exact components",eq(a.components,inter.components));check("API exact intake",eq(a.intake,inter.intake));check("API exact scope",eq(a.counts,I.manifest.counts));check("API exact result contracts",eq(a.result_contract,inter.actual_result_contract));check("API exact five freeze fields",eq(a.root_freeze_fields,inter.root_freeze_fields));
 check("index links current API",eq(I.index.api,I.apiPin));check("handoff links current API",eq(I.handoff.api,I.apiPin));check("handoff exact primary controls",eq(I.handoff.primary,inter.primary));check("handoff exact map",eq(I.handoff.map,I.mapPin));
 check("author map60 append2",I.map.files.length===60&&I.append.files.length===2&&I.rows.length===62);
 check("append exact base map",eq(I.append.parent_map,I.mapPin));check("62 unique paths",new Set(I.rows.map(r=>r.path)).size===62);check("no activation file",I.rows.every(r=>!r.path.endsWith("/ACTIVATE.json")));
 for(const r of I.rows)check("delivery "+r.path,pin(I.raws[r.git_blob],r));
 const functions=s=>{const ms=[...s.matchAll(/^(?:def|class) (\w+)/gm)],out={};for(let i=0;i<ms.length;i++){const n=ms[i][1],end=i+1<ms.length?ms[i+1].index:s.length;out[n]=s.slice(ms[i].index,end).trimEnd()+"\n";}return out;},old=functions(I.parentController),now=functions(I.controller);
 check("27 whole function contracts",a.whole_function_contracts.length===27);
 for(const r of a.whole_function_contracts){check(r.name+" current function hash",pin(now[r.name],r.current));if(r.previous)check(r.name+" previous function hash",pin(old[r.name],r.previous));check(r.name+" inheritance flag",r.literal_inherited===(!!old[r.name]&&old[r.name]===now[r.name]));}
 const af=I.authorChecks;check("author1105 zero findings retained",af.comparisons===1105&&af.findings===0&&af.failures.length===0);
 return{schema:"P196_GUARD26_DISTINCT_FINAL_DELIVERY_JOIN_V1",comparisons:ck.length,findings:ck.filter(x=>!x.pass),checks:ck};
}
