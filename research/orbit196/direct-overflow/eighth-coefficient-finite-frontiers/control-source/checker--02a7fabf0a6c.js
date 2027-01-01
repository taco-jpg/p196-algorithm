function review(I,H){
 const out=[],ck=(n,x)=>out.push({name:n,pass:!!x}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=I.plan,t=p.targets[0],s=I.source,th=t.contracts[1];
 for(const[k,v]of Object.entries(I.files))ck("pin "+k,same(H.pin(v.body),v.pin));
 ck("source whole type",s.includes("theorem actual_g42_three_grandparents\n    "+th.header+" := by"));
 ck("full whole application",I.full.includes("example "+th.header+" :=\n  "+th.name+" "+th.arguments));
 ck("whole three-head rfl",I.full.includes("ThreeJHeads =\n  "+t.contracts[0].body+" := rfl"));
 const old=I.history.targets[0].contracts[0],split=old.header.indexOf(" :\n"),b=old.header.slice(0,split),c=old.header.slice(split+3).trimStart();
 ck("unchanged caller",th.header.startsWith(b+" :\n")&&th.arguments===old.arguments);
 ck("whole original result first conjunct",th.header.includes("    ("+c+") ∧\n    19≤n ∧ 31≤t ∧\n    wordPrefix (columnSum j J) 7 ∈ ThreeJHeads"));
 ck("original returned intact",s.includes("have unpacked := original")&&s.includes("exact ⟨original,strongerRoom,strongerClock,three⟩"));
 ck("same base once",(s.match(/COneAOneG42PairedHistory.actual_g42_paired_history/g)||[]).length===1);
 ck("new width clock endpoint",th.header.includes("19≤n ∧ 31≤t ∧"));
 ck("same J eighth alternatives",s.includes("have j8Cases : columnSum j J 8=1 ∨ columnSum j J 8=5"));
 ck("six widths exhaustive",s.includes("n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18"));
 for (const [tag,body] of [["width13","rw [show n-1-4=8 by omega,g4] at symmetric"],["width14","rw [show n-1-5=8 by omega,g5] at symmetric"],["width15","rw [show J-1-6=7 by omega,j6,j7] at symmetric"],["width16","rw [show n-1-7=8 by omega,g7] at symmetric"],["width17","rw [show J-1-7=8 by omega,j7] at symmetric"],["width18","have center := adJ.2.2.2.2 8 (by omega) (by omega)"]]) ck(tag,s.includes(body));
 ck("original numeric bound",s.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&s.includes("SevenColumnKernel.PalindromeBridge.canonical_unique canG canU")&&s.includes("have strongerClock : 31≤t := by omega"));
 ck("same given J raw map",s.includes("reuseG42ThreeOriginal[prefix_congr] (nextColumns (columnSum j J) J)\n      (columnSum h H) H 7"));
 ck("same H prefix",s.includes("rw [projectedJ,headH] at rawJ"));
 ck("actual J clock2",(s.includes("(t-2) J j canJ (by omega)")));
 const names=[["a","A"],["b","B"],["c","C"],["e","E"],["f","F"]];let time="(t-2)",row="j",width="J",can="canJ";
 for(const[v,n]of names){ck("same older link "+n,s.includes("reuseG42ThreeParent[previous_filtered] "+time+" "+width+" "+row+"\n      (by omega) (by omega) "+can));time="("+time+"-1)";row=v;width=n;can="can"+n;}
 ck("exact five older calls",(s.match(/reuseG42ThreeParent\[previous_filtered\]/g)||[]).length===5);
 ck("same finite chain",s.includes("memberJ j6 memberA memberB memberC memberE memberF"));
 const eight=JSON.parse(I.finite.targets[0].contracts[0].body),three=JSON.parse(t.contracts[0].body);
 ck("exact three survivors",same(three,eight.filter((_,i)=>[0,2,6].includes(i))));
 for(const[v,i,h]of[[0,1,"h1"],[1,3,"h3"],[2,4,"h4"],[3,7,"h7"]]){ck("conditional head "+v,same(I.roots[v],eight[i]));ck("same actual conditional cap "+v,s.includes("⟨"+v+",by decide⟩ (t-2) J j canJ (by exact "+h+")"));}
 ck("old whole cap exact root",same(eight[5],[14,11,17,18,4,12,17]));
 ck("old cap same actual J",s.includes("BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\n          (t-2) J j canJ h5"));
 ck("four exclusions use J7",(s.match(/False.elim \(excluded j7\)/g)||[]).length===4);
 ck("retained three branches",s.includes("Or.inl h0")&&s.includes("Or.inr (Or.inl h2)")&&s.includes("Or.inr (Or.inr h6)"));
 ck("no enumeration",!s.includes("decide +kernel")&&!s.includes("#eval"));
 ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(s));
 for(const[n,r]of Object.entries(I.qualified.providers))ck("literal qualified "+n,same(p.providers[n],r));
 const strip=x=>{const y=JSON.parse(JSON.stringify(x));delete y.source_review;return y;};
 for(const r of I.pendingRows)ck("literal pending "+r.module,same(strip(p.pending_providers[r.module]),strip(r)));
 ck("89qualified5pending",Object.keys(p.providers).length===89&&Object.keys(p.pending_providers).length===5&&p.provider_count===89&&p.pending_provider_count===5);
 ck("83plus6 partition",p.original_provider_count===83&&p.accepted_followon_provider_count===6);
 const all={...p.providers,...p.pending_providers,[t.module]:t};ck("literal import graph",Object.entries(all).every(([n,r])=>same(p.graph[n],r.imports)));
 const seen=new Set(p.standard_roots);let topo=true,edges=0;for(const n of p.topological_order){if(!p.graph[n].every(x=>seen.has(x)))topo=false;seen.add(n);edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;}
 const reached=new Set();function walk(n){if(!p.graph[n]||reached.has(n))return;reached.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("95reachable167edges",topo&&p.node_count===95&&reached.size===95&&edges===167&&p.project_import_edges===167);
 ck("exact target imports",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports));
 ck("full declaration counts",t.full_theorem_count===1&&t.predicate_bodies===1&&t.full_literal_declarations===2);
 ck("2/0/4/2 events",(s.match(/^#print axioms /gm)||[]).length===2&&(I.full.match(/^#print axioms /gm)||[]).length===2&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===4&&same(p.ordered_native_events,[2,0,4,2]));
 ck("pending custody snapshot unchanged",Object.values(p.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null)&&t.object===null);
 ck("actual e8c observation qualified",p.native_observation.run==="53031160724"&&p.native_observation.source===p.pending_providers["P196.Direct196Overflow.COneAOneG42G47EighthLower"].source.git_blob&&p.native_observation.custody.includes("Do not reenter"));
 const correction=I.correction;let forward=I.old_source,backward=s;
 for(const row of correction.substitutions){forward=forward.replace(row.before,row.after);backward=backward.replace(row.after,row.before);}
 ck("tail correction forward",forward===s);
 ck("tail correction inverse",backward===I.old_source);
 ck("both empty tails normalized",(s.match(/List\.not_mem_nil,or_false/g)||[]).length===2);
 const planInverse=JSON.parse(JSON.stringify(p));planInverse.targets[0].source=JSON.parse(I.old_plan).targets[0].source;
 ck("tail correction whole plan inverse",JSON.stringify(planInverse,null,2)+"\n"===I.old_plan);
 ck("tail correction audits unchanged",same(p.targets[0].audit,correction.old.full)&&same(p.targets[0].imported_audit,correction.old.imported));
 return{schema:"P196_G42_ACTUAL_THREE_GRANDPARENTS_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FINDING",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,inverse_calls:0,pruning_calls:0,provider_replays:0};
}