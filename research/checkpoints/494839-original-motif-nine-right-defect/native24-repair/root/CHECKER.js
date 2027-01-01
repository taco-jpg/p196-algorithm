function reviewNineRepair(B,H){
 const checks=[], ck=(name,v)=>checks.push({name,matched:!!v}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 const A=B.api.data,M=B.metadata.data,V=B.inverse.data,S=B.source.raw;
 eq("source whole pin",H.textPin(S),B.source.pin);eq("API source",A.subject.source,B.source.pin);eq("API whole source",A.whole_source_utf8,S);
 eq("source inverse before pin",H.textPin(V.before.whole_source_utf8),V.before.source);eq("source inverse after pin",H.textPin(V.after.whole_source_utf8),V.after.source);eq("source inverse current bytes",V.after.whole_source_utf8,S);
 let f=V.before.whole_source_utf8;
 for(const [i,e]of V.regions.entries()){const needle=e.before||e.anchor;ck("unique forward region "+i,f.split(needle).length===2);f=e.before?f.replace(e.before,e.after):f.replace(e.anchor,e.after+e.anchor);}
 eq("whole forward exact",f,S);let r=S;
 for(const [i,e]of [...V.regions].reverse().entries()){ck("unique reverse region "+i,r.split(e.after).length===2);r=r.replace(e.after,e.before);}
 eq("whole reverse exact",r,V.before.whole_source_utf8);
 eq("metadata nine full pairs",M.pairs.length,9);
 const before={},after={};for(const p of M.pairs){eq(p.name+" before complete pin",H.textPin(p.before.full_utf8),p.before.pin);eq(p.name+" after complete pin",H.textPin(p.after.full_utf8),p.after.pin);before[p.name]=JSON.parse(p.before.full_utf8);after[p.name]=JSON.parse(p.after.full_utf8);}
 eq("exact metadata API",after.API,A);eq("metadata current API pin",M.pairs.find(p=>p.name==="API").after.pin,B.api.pin);eq("closed prior peer API",M.pairs.find(p=>p.name==="API").before.pin,B.priorPeer.data.API);
 eq("prior peer source",B.priorPeer.data.source,V.before.source);eq("prior peer findings",B.priorPeer.data.findings,[]);
 eq("source headers unchanged",A.public_types.map(x=>x.full_source_header),before.API.public_types.map(x=>x.full_source_header));
 eq("public full types unchanged",A.public_types.map(x=>x.full_public_type),before.API.public_types.map(x=>x.full_public_type));
 eq("public imported examples unchanged",A.public_types.map(x=>x.full_imported_example),before.API.public_types.map(x=>x.full_imported_example));
 eq("public names unchanged",A.public_type_order,before.API.public_type_order);eq("ordered audits unchanged",A.ordered_audits,before.API.ordered_audits);eq("source audit order unchanged",A.source_ordered_audits,before.API.source_ordered_audits);
 eq("full driver literal",A.complete_public_type_driver,before.API.complete_public_type_driver);eq("driver pin literal",A.subject.driver,before.API.subject.driver);eq("driver whole pin",H.textPin(A.complete_public_type_driver),A.subject.driver);
 eq("two public types",A.counts.public_types,2);eq("two audits",A.counts.ordered_audits,2);eq("no structures",A.counts.structure_fields,0);eq("original current snapshot literal",A.current_authority,before.API.current_authority);
 const oldC=before.closure,newC=after.closure;eq("closure graph literal",newC.edges,oldC.edges);eq("closure standard graph literal",newC.standard_edges,oldC.standard_edges);eq("closure topo literal",newC.topological_order,oldC.topological_order);
 const oldQ=oldC.nodes.filter(n=>n.module!==A.subject.module),newQ=newC.nodes.filter(n=>n.module!==A.subject.module);eq("all qualified supplier rows literal",newQ,oldQ);
 const own=newC.nodes.find(n=>n.module===A.subject.module);eq("own closure current source",own.source,A.subject.source);eq("own closure current bytes",own.full_source_utf8,S);eq("original imports unchanged",own.imports,oldC.nodes.find(n=>n.module===A.subject.module).imports);
 for(const t of A.public_types){ck("public header present "+t.qualified_name,S.includes(t.full_source_header));ck("complete imported example present "+t.qualified_name,A.complete_public_type_driver.includes(t.full_imported_example));eq("public source pin "+t.qualified_name,t.source,A.subject.source);eq("public driver pin "+t.qualified_name,t.driver,A.subject.driver);}
 eq("current uncompiled credit",A.native_history.current_source_native_credit,0);eq("exact measured diagnostic",A.native_history.diagnostic,B.diagnostic.pin);
 eq("source history distinction",A.native_history.source_entered,B.kind==="nine_right");eq("old source history pin",A.native_history.historical_source,V.before.source);
 eq("replayed author complete result",B.replayed,B.authorChecks.data);eq("author no findings",B.replayed.findings,[]);
 const finalWithoutStatic={...A};delete finalWithoutStatic.static_checks;eq("static input exact API",B.authorInputs.data.API,finalWithoutStatic);
 const independent="private theorem empty_path_end {s t : State} {ys : List Nat}\n    (hp : PairPath s [] ys t) : t = s := by\n  cases hp\n  rfl\n\n";
 ck("independent nil eliminator exact",S.includes(independent));ck("old projected suffix elimination removed",!S.includes("    cases hpath\n")&&!S.includes("    cases hs\n"));
 const header=(raw)=>{const ms=[...raw.matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)/gm)];return ms.map((m,i)=>({name:m[1],head:raw.slice(m.index,raw.indexOf(":=",m.index)).trim()}));};
 const oh=header(V.before.whole_source_utf8),nh=header(S);for(const x of oh)eq("old declaration header "+x.name,nh.find(y=>y.name===x.name)?.head,x.head);
 eq("new private helpers",nh.filter(x=>!oh.some(y=>y.name===x.name)).map(x=>x.name),B.kind==="nine_right"?["empty_path_end"]:["empty_path_end","singleton_path_low"]);
 ck("no proof escape syntax",!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(S.replace(/\/\-[\s\S]*?\-\//g,"")));
 return{schema:"P196_NATIVE24_NINE_REPAIR_ROOT_CHECKS_V1",kind:B.kind,status:checks.every(x=>x.matched)?"CLOSED_SOURCE_REVIEW_PENDING_NATIVE":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.matched),checks,native_invocations:0};
}