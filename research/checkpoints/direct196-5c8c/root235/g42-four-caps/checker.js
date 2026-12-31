function review(I,H){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=I.plan,t=p.targets[0],s=I.source;
 for(const[k,v]of Object.entries(I.files))ck("whole identity "+k,same(H.pin(v.body),v.pin));
 ck("five public endpoints",t.contracts.length===5&&(s.match(/^theorem /gm)||[]).length===3&&(s.match(/^def /gm)||[]).length===2);
 for(const c of t.contracts){
  const short=c.name.split(".").at(-1);
  if(c.kind==="definition"){
   ck("exact definition "+short,s.includes("def "+short+" "+c.header+" :=\n  "+c.body));
   ck("whole rfl body "+short,I.full.includes(c.name+" variant =\n  "+c.body+" := rfl"));
  }else{
   ck("exact theorem "+short,s.includes("theorem "+short+" "+c.header+" := by")||s.includes("theorem "+short+"\n    "+c.header+" := by"));
   ck("whole full application "+short,I.full.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
  }
 }
 ck("all four exact roots",same(I.data.roots,[[14,2,8,9,4,12,17],[14,11,8,9,4,3,17],[14,11,8,18,4,12,17],[14,11,17,18,13,12,17]]));
 ck("existing fifth cap not repeated",!I.data.roots.some(w=>same(w,[14,11,17,18,4,12,17])));
 ck("13 original complete rows",I.data.records.length===13&&I.data.missing.length===0);
 const code=w=>w.reduce((a,x,i)=>a+x*19**i,0),decode=c=>Array.from({length:7},(_,i)=>Math.floor(c/19**i)%19);
 for(const r of I.data.records){
  let old;if(r.origin===4)old=I.original4[r.index-14353];else if(r.origin===5){const x=I.original5[r.index-15853];old={word:decode(x[0]),all:x[1].map(decode),edges:x[2].map(decode)};}
  ck("literal original row "+r.index,old&&same(old.word,r.word)&&same(old.all,r.all)&&same(old.edges,r.edges));
 }
 const replay=I.checkSaved(I.data);ck("exact saved projection replay",replay.exact_recorded_families);
 ck("127 all raw paths",I.data.families.reduce((a,f)=>a+f.blocks.length,0)===127);
 ck("124 empty and3 rejected",I.data.families.reduce((a,f)=>a+f.empty,0)===124&&I.data.families.reduce((a,f)=>a+f.rejected,0)===3&&I.data.families.every(f=>f.open===0));
 for(let i=0;i<4;i++){
  ck("literal recorded family "+i,s.includes(JSON.stringify(I.data.families[i].blocks.map(b=>b.heads))));
  for(let j=0;j<I.data.families[i].blocks.length;j++){
   const b=I.data.families[i].blocks[j];ck("complete leaf "+i+":"+j,b.closed&&(!b.oldest_retained||b.allowed_oldest.length===0));
  }
 }
 const requirements=[
 ["raw inverse complete","(fastPrefixPredecessors (familyHead variant)).all"],
 ["all three inverse edges","(fastPrefixPredecessors b).all (fun c =>"],
 ["decidable original Mem unfolded","decide (¬ (lookupC Agent124.FwdW3.fset"],
 ["exact allowed singleton","propagate hs [9]=[]"],
 ["rejection and projection alternatives","¬ Mem Agent124.FwdW3.fset (c.take 3) ∨"],
 ["fourteen width statement","(head : wordPrefix q 7=familyHead variant) : 14≤n"],
 ["width9 uses pair3/5","show n-1-3=5 by omega"],
 ["odd center13 excluded","have center := ad.2.2.2.2 6 (by omega) (by omega)"],
 ["actual numeric bound","DecimalWidthGrowth.numeric196_width_bounds t"],
 ["same actual width","canonical_unique can canE"],
 ["derived clock21","have clock : 21≤t := by omega"],
 ["oldest actual clock","(((t-1)-1)-1) nC c canC (by omega)"],
 ["whole oldest prefix join","change ¬ Mem Agent124.FwdW3.fset (wordPrefix (columnSum c nC) 3)"],
 ["SAME physical trace","have trace : PhysicalTrace nC (columnSum c nC)"],
 ["first exact actual map","adC,nB,columnSum b nB,stepC.1,stepC.2,rfl"],
 ["second exact actual map","adB,nA,columnSum a nA,stepB.1,stepB.2,rfl"],
 ["third exact actual map","adA,n,columnSum d n,stepA.1,stepA.2,rfl"],
 ["actual permitted9","simpa only [List.mem_singleton] using nine"],
 ["generic accepted trace called","exact physical_trace_empty_impossible nC"],
 ["same singleton passed","trace [9] permitted emptyActual"]];
 for(const[n,x]of requirements)ck(n,s.includes(x));
 ck("three original predecessor calls",(s.match(/reuseG42ConditionalPrevious\[previous_with_fast_head\]/g)||[]).length===3);
 ck("actual endpoint no caller bounds",t.contracts[4].arguments==="variant t n d can head"&&t.contracts[4].header.endsWith("columnSum d n 7≠9"));
 ck("private finite checks kernel",(s.match(/decide \+kernel/g)||[]).length===3);
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/).test(s));
 for(const[n,r]of Object.entries(I.donor.providers))ck("literal qualified "+n,same(p.providers[n],r));
 ck("89 qualified0pending",Object.keys(p.providers).length===89&&Object.keys(p.pending_providers).length===0&&p.provider_count===89&&p.pending_provider_count===0);
 ck("provider partition83plus6",p.original_provider_count===83&&p.accepted_followon_provider_count===6);
 const seen=new Set(p.standard_roots);let topo=true,edges=0;for(const n of p.topological_order){if(!p.graph[n].every(x=>seen.has(x)))topo=false;seen.add(n);edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;}
 const reach=new Set();function walk(n){if(!p.graph[n]||reach.has(n))return;reach.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("90reachable155edges",topo&&p.node_count===90&&reach.size===90&&edges===155&&p.project_import_edges===155);
 ck("exact imports",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports));
 ck("full declaration counts",t.full_theorem_count===3&&t.predicate_bodies===2&&t.full_literal_declarations===5);
 ck("5/0/10/5 events",(s.match(/^#print axioms /gm)||[]).length===5&&(I.full.match(/^#print axioms /gm)||[]).length===5&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===10&&same(p.ordered_native_events,[5,0,10,5]));
 ck("target only source",t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED"&&p.status==="SOURCE_ONLY_UNCOMPILED_ALL_PROVIDERS_QUALIFIED");
 return{schema:"P196_G42_FOUR_CONDITIONAL_NINE_AUTHOR_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FINDING",checks:checks.length,failed:checks.filter(x=>!x.pass),comparisons:checks,native_calls:0,inverse_calls:0,pruning_calls:0,provider_replays:0};
}