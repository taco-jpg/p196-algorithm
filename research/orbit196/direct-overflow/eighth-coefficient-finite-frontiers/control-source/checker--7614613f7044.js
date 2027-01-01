return function review(I){
 const checks=[],ck=(name,value)=>checks.push({name,pass:!!value}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=I.plan,t=p.targets[0],old=I.history.targets[0].contracts[0],th=t.contracts[1],cut=old.header.indexOf(" :\n"),s=I.source;
 ck("caller literal",th.header.startsWith(old.header.slice(0,cut)+" :\n")&&th.arguments===old.arguments);
 ck("whole prior result first",th.header.includes("("+old.header.slice(cut+3).trimStart()+") ∧\n    19≤n ∧ 31≤t"));
 ck("original proof returned",s.includes("exact ⟨original,strongerRoom,strongerClock,three⟩"));
 ck("one prior application",s.split("actual_g42_paired_history").length===2);
 ck("literal full type",I.full.includes("example "+th.header+" :=\n  "+th.name+" "+th.arguments));
 ck("literal public definition",I.full.includes("ThreeJHeads =\n  "+t.contracts[0].body+" := rfl"));
 const eight=JSON.parse(I.finite.targets[0].contracts[0].body),three=JSON.parse(t.contracts[0].body);
 ck("exact survivors",same(three,[eight[0],eight[2],eight[6]]));
 for(const [i,j]of [[0,1],[1,3],[2,4],[3,7]]){ck("conditional root:"+i,same(I.roots[i],eight[j]));ck("same actual cap:"+i,s.includes("⟨"+i+",by decide⟩ (t-2) J j canJ (by exact h"+j+")"));}
 ck("whole-head fifth cap",same(eight[5],[14,11,17,18,4,12,17])&&s.includes("(t-2) J j canJ h5"));
 ck("same J7 four contradictions",s.split("False.elim (excluded j7)").length===5);
 const tests=[["13","show n-1-4=8 by omega,g4"],["14","show n-1-5=8 by omega,g5"],["15","show J-1-6=7 by omega,j6,j7"],["16","show n-1-7=8 by omega,g7"],["17","show J-1-7=8 by omega,j7"],["18","adJ.2.2.2.2 8 (by omega) (by omega)"]];
 for(const[k,v]of tests)ck("own-width geometric case:"+k,s.includes(v));
 ck("derived clock",s.includes("canonical_unique canG canU")&&s.includes("have strongerClock : 31≤t := by omega"));
 ck("actual J filtering",s.includes("(t-2) J j canJ (by omega)")&&s.includes("rw [projectedJ,headH] at rawJ"));
 ck("five actual predecessors",s.split("reuseG42ThreeParent[previous_filtered]").length===6&&s.includes("memberJ j6 memberA memberB memberC memberE memberF"));
 ck("both list tails normalized",s.split("List.not_mem_nil,or_false").length===3);
 ck("no proof escapes",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(s));
 ck("no new inverse/pruning evaluation",!s.includes("#eval")&&!s.includes("decide +kernel"));
 ck("definition and theorem counts",t.full_theorem_count===1&&t.predicate_bodies===1&&same(p.ordered_native_events,[2,0,4,2]));
 ck("qualified rows preserved",same(p.providers,I.qualified.providers));
 ck("95reachable167edges",p.node_count===95&&p.reachable_node_count===95&&p.project_import_edges===167);
 return {schema:"P196_G42_THREE_ROOT_PEER_RESULT_V1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_calls:0,provider_replays:0,inverse_calls:0};
};
