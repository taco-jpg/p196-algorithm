function review(I,H){
 const out=[],ck=(name,p)=>out.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=I.source,p=I.plan,t=p.targets[0],data=I.data,by=new Map(data.records.map(r=>[JSON.stringify(r.word),r]));
 for(const[k,v]of Object.entries(I.files))ck("whole pin "+k,same(H.pin(v.body),v.pin));
 const defs=t.contracts.filter(c=>c.kind==="definition"),th=t.contracts[2];
 ck("source whole theorem",s.includes("theorem eight_of_five_back\n    "+th.header+" := by"));
 ck("full whole application",I.full.includes("example "+th.header+" :=\n  "+th.name+" "+th.arguments));
 ck("exact eight definition",same(JSON.parse(defs[0].body),data.retained)&&data.retained.length===8);
 ck("full eight literal body",I.full.includes("EightJHeads =\n  "+defs[0].body+" := rfl"));
 ck("full filter literal body",I.full.includes("filteredPredecessors w =\n  "+defs[1].body+" := rfl"));
 ck("literal original filter",defs[1].body===I.old.targets[0].contracts.find(c=>c.name.endsWith("filteredPredecessors")).body);
 const selected=data.H_parent.edges.filter(w=>w[6]===17),live=new Set(data.retained.map(JSON.stringify)),dead=new Set(data.roots.map(r=>JSON.stringify(r.word)));
 ck("complete20 partition12plus8",selected.length===20&&dead.size===12&&live.size===8&&selected.every(w=>live.has(JSON.stringify(w))!==dead.has(JSON.stringify(w))));
 ck("40 filtered41 raw parent",data.H_parent.edges.length===40&&data.H_parent.all.length===41);
 ck("complete132 rows",data.records.length===132&&by.size===132);
 for(const r of data.records){const children=r.filtered.map(w=>by.get(JSON.stringify(w)));ck("closed strict frozen rank "+r.index,children.every(c=>c&&c.rank<r.rank)&&same(r.filtered,r.edges)&&r.rank===(children.length?1+Math.max(...children.map(c=>c.rank)):0));}
 ck("root ranks at most4",data.roots.every(r=>by.get(JSON.stringify(r.word))?.rank===r.rank&&r.rank<=4)&&Math.max(...data.roots.map(r=>r.rank))===4);
 ck("tail gate before live gate",s.includes("if g.getD 6 0=17 then\n        if g ∈ EightJHeads then true else"));
 ck("exact new five nested edges",s.includes("(filteredPredecessors d).all (fun _ => false)))))"));
 ck("same complete parent H",s.includes("(filteredPredecessors [5,7,10,17,13,7,11]).all"));
 ck("same tail assumption",th.header.includes("(tail : g.getD 6 0=17)")&&s.includes("rw [if_pos tail,if_neg live] at first"));
 ck("five membership assumptions",["ha : a ∈ filteredPredecessors g","hb : b ∈ filteredPredecessors a","hc : c ∈ filteredPredecessors b","hd : d ∈ filteredPredecessors c","he : e ∈ filteredPredecessors d"].every(x=>th.header.includes(x)));
 ck("same five membership use",s.includes("(List.all_eq_true.mp fourth) d hd")&&s.includes("(List.all_eq_true.mp fifth) e he"));
 ck("no actual claim",!s.includes("Canonical")&&!s.includes("orbit 196"));
 ck("single kernel certificate",(s.match(/decide \+kernel/g)||[]).length===1);
 ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(s));
 for(const[n,r]of Object.entries(I.old.providers))ck("literal provider "+n,same(p.providers[n],r));
 const seen=new Set(p.standard_roots);let topo=true,edges=0;for(const n of p.topological_order){if(!p.graph[n].every(x=>seen.has(x)))topo=false;seen.add(n);edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;}
 const reach=new Set();function walk(n){if(!p.graph[n]||reach.has(n))return;reach.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("17reachable23edges",topo&&p.provider_count===16&&p.pending_provider_count===0&&p.node_count===17&&reach.size===17&&edges===23);
 ck("literal imports",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports));
 ck("audit counts",t.full_theorem_count===1&&t.predicate_bodies===2&&t.full_literal_declarations===3);
 ck("3/0/6/3 events",(s.match(/^#print axioms /gm)||[]).length===3&&(I.full.match(/^#print axioms /gm)||[]).length===3&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===6&&same(p.ordered_native_events,[3,0,6,3]));
 ck("source-only",t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED");
 return{schema:"P196_G42_EIGHT_J_FINITE_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FINDING",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,inverse_calls:0,pruning_calls:0,provider_replays:0};
}