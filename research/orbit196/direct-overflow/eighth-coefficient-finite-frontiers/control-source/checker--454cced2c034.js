function review(I,H){
 const out=[],ck=(name,p)=>out.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,""),p=I.plan,t=p.targets[0],s=I.source,d=I.slice,defs=t.contracts.slice(0,2),th=t.contracts[2];
 for(const[k,v]of Object.entries(I.files))ck("whole identity "+k,same(H.pin(v.body),v.pin));
 ck("three exact endpoints",(s.match(/^def /gm)||[]).length===2&&(s.match(/^theorem /gm)||[]).length===1&&t.contracts.length===3);
 ck("complete source theorem",s.includes("theorem four_of_three_back\n    "+th.header+" := by"));
 ck("complete typed full application",I.full.includes("example "+th.header+" :=\n  "+th.name+" "+th.arguments));
 ck("whole four-head body",same(JSON.parse(defs[0].body),d.live)&&norm(I.full).includes(norm("example : FourParentHeads ="+defs[0].body+" := rfl")));
 ck("whole filtered body",norm(I.full).includes(norm("example (w : List Nat) : filteredPredecessors w =("+defs[1].body+") := rfl")));
 ck("literal original filter",defs[1].body===I.originalPlan.targets[0].contracts[1].body);
 ck("whole parent raw row",same(d.parent_raw,I.originalH));
 ck("raw27 filtered26 oneblocked",d.parent_raw.all.length===27&&d.parent_raw.edges.length===26&&d.parent_raw.blocked.length===1);
 ck("exact original blocked alternative",same(d.parent_raw.blocked,[[2,13,14,18,8,8,17]]));
 const live=new Set(d.live.map(w=>JSON.stringify(w))),roots=new Set(d.roots.map(r=>JSON.stringify(r.word??r.row?.word??r)));
 ck("four live22 dead exact partition",live.size===4&&roots.size===22&&d.parent_raw.edges.every(w=>live.has(JSON.stringify(w))!==roots.has(JSON.stringify(w))));
 const by=new Map(d.records.map(r=>[JSON.stringify(r.row.word),r]));
 ck("58 complete unique records",d.records.length===58&&by.size===58&&d.missing.length===0&&d.cycles.length===0);
 const decode=c=>Array.from({length:7},(_,i)=>Math.floor(c/19**i)%19),code=w=>w.reduce((a,x,i)=>a+x*19**i,0);
 for(const r of d.records){
  let orig;if(r.pin===I.pin4)orig=I.original4[r.local_index];else if(r.pin===I.pin5){const x=I.original5[r.local_index];orig={word:decode(x[0]),all:x[1].map(decode),edges:x[2].map(decode)};}
  ck("original complete row "+r.global_index,orig&&same(orig.word,r.row.word)&&same(orig.all,r.row.all)&&same(orig.edges,r.row.edges)&&r.global_index===r.local_index+(r.pin===I.pin4?14353:15853));
  const edges=new Set(r.row.edges.map(code)),blocked=r.row.all.filter(w=>!edges.has(code(w)));
  ck("same blocked and rank "+r.global_index,same(blocked,r.row.blocked)&&r.row.edges.every(w=>by.has(JSON.stringify(w))&&by.get(JSON.stringify(w)).rank<r.rank));
 }
 ck("rank at most2",d.records.every(r=>r.rank>=0&&r.rank<=2)&&d.max_rank===2);
 ck("retained rows short-circuit",s.includes("if j ∈ FourParentHeads then true else"));
 ck("correct three nested edges",s.includes("(filteredPredecessors b).all (fun _ => false))))"));
 ck("all three premises used",s.includes("(List.all_eq_true.mp first) a ha")&&s.includes("(List.all_eq_true.mp second) b hb")&&s.includes("(List.all_eq_true.mp third) c hc"));
 ck("exact final contradiction",s.includes("exact False.elim (Bool.false_ne_true impossible)"));
 ck("finite only no actual claim",!s.includes("Canonical")&&!s.includes("orbit 196"));
 ck("one kernel obligation",(s.match(/decide \+kernel/g)||[]).length===1);
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/).test(s));
 for(const[n,r]of Object.entries(I.originalPlan.providers))ck("literal original provider "+n,same(p.providers[n],r));
 const seen=new Set(p.standard_roots);let ordered=true,edges=0;for(const n of p.topological_order){if(!p.graph[n].every(x=>seen.has(x)))ordered=false;seen.add(n);edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;}
 const reach=new Set();function walk(n){if(!p.graph[n]||reach.has(n))return;reach.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("16provider17nodes23edges",p.provider_count===16&&p.pending_provider_count===0&&p.node_count===17&&ordered&&reach.size===17&&edges===23);
 ck("full declaration counts",t.full_theorem_count===1&&t.predicate_bodies===2&&t.full_literal_declarations===3);
 ck("3/0/6/3",(s.match(/^#print axioms /gm)||[]).length===3&&(I.full.match(/^#print axioms /gm)||[]).length===3&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===6&&same(p.ordered_native_events,[3,0,6,3]));
 ck("source target remains pending",t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 return{schema:"P196_G47_FOUR_PARENT_FINITE_DISTINCT_REVIEW_V1",status:out.every(x=>x.pass)?"CLOSED_SOURCE_API_ONLY":"FINDING",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,inverse_calls:0,pruning_calls:0,provider_replays:0};
}