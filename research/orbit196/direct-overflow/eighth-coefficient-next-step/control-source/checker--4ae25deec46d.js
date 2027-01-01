function review(I,H) {
 const out=[]; const ck=(name,pass)=>out.push({name,pass:!!pass});
 const t=I.plan.targets[0],c=t.contracts[0],old=I.parent.targets[0].contracts[0];
 for(const[role,raw,pin]of[["source",I.source,t.source],["full",I.full,t.audit],["imported",I.imported,t.imported_audit]]) ck(role+" identity",JSON.stringify(H.pin(raw))===JSON.stringify(pin));
 ck("one public theorem",(I.source.match(/^theorem /gm)||[]).length===1);
 ck("two private scalar lemmas",(I.source.match(/^private theorem /gm)||[]).length===2);
 ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(I.source));
 ck("literal child snippet",I.source.includes(I.privateSnippet));
 ck("literal public type",I.source.includes("theorem two_growth_next_step\n    "+c.header+" := by"));
 ck("full typed application",I.full.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
 ck("same31 arguments",c.arguments===old.arguments);
 const mark=" :\n    (r (i+1)=9",at=old.header.indexOf(mark);
 ck("only stronger room in premises",c.header.startsWith(old.header.slice(0,at).replace("(room : i+2<L)","(room : i+4<L)")+" :\n"));
 ck("entire earlier result retained",c.header.includes("("+old.header.slice(at+3).trim()+") ∧"));
 ck("one earlier theorem call",(I.source.match(/have earlier := two_growth_earlier_cut /g)||[]).length===1);
 ck("earlier proof retained",I.source.includes("have keepEarlier := earlier")&&I.source.includes("exact ⟨keepEarlier,keepCases"));
 for(const field of ["j (i+3)=1","h (i+3)=11","g (i+3)=2","carry h (L+1-(i+4))=0","carry g (L+1-(i+3))=0","j (i+3)=5","h (i+3)=15","g (i+3)=11","carry h (L+1-(i+4))=1","carry g (L+1-(i+3))=1","carry j (i+4)=0","carry h (i+4)=1","1≤r (i+4)","r (i+4)≤4 ∨ r (i+4)=9","r (i+4)=3 ∨ r (i+4)=4 ∨ r (i+4)=9","((r (i+4)=1 ∨ r (i+4)=2) → j (i+3)=5)"])ck("new field "+field,c.header.includes(field));
 const required=[
 ["J own width","folded_carry_transition j L (i+3)"],
 ["H own width","folded_carry_transition h (L+1) (i+4)"],
 ["G own width","folded_carry_transition g (L+1) (i+4)"],
 ["R/P own width","one_zero_cut_advance (L+2) (i+4) r p d"],
 ["original growing owner","let supplier := `P196.Direct196Overflow.EighthBoundaryLift"],
 ["J ordinary transport","rw [show i+2+1=i+3 by omega,jNine,jLowTwo] at step"],
 ["H ordinary transport","rw [show i+2+1=i+3 by omega,hSeven,hLowTwo] at step"],
 ["G ordinary transport","rw [show i+2+1=i+3 by omega,gSixteen] at gLowStep"],
 ["correct child positional arguments","(j (i+3)) (carry j (L-(i+4)))\n    (carry h (L+1-(i+4))) (carry g (L+1-(i+3)))\n    (h (i+3)) (g (i+3))"],
 ["first scalar physical inputs","jReverseThree.symm emittedJThree hReverseThree.symm\n    emittedHThree gThreeCases emittedGThree"],
 ["complete cases retained","have keepCases := nextCases"],
 ["J low4","have jLowFour : carry j (i+4)=0"],
 ["H low4","have hLowFour : carry h (i+4)=1"],
 ["R next lower","have rNextPositive : 1≤r (i+4) := by"],
 ["old next control","adR adP zeroR zeroP mapR mapP lastCut"],
 ["explicit small branch","intro jOne"],
 ["same J positivity","have hNextPositive : 1≤h (i+4) := by omega"],
 ["essential G recurrence","(gReverse : k=(z+l)/10)"],
 ["second scalar physical inputs","hReverseFour.symm emittedHFour gReverseFour rFour"]];
 for(const[name,s]of required)ck(name,I.source.includes(s));
 ck("G alternatives after physical reverse",I.source.indexOf("have gReverseThree :=")<I.source.indexOf("have gThreeCases :"));
 ck("no reserved cases binder",!I.source.includes("have cases :="));
 for(const[n,row]of Object.entries(I.plan.providers))ck("literal qualified "+n,JSON.stringify(row)===JSON.stringify(I.parent.providers[n]));
 for(const[n,row]of Object.entries(I.parent.pending_providers))ck("literal pending "+n,JSON.stringify(row)===JSON.stringify(I.plan.pending_providers[n]));
 const earlier=I.plan.pending_providers[I.parent.targets[0].module];
 ck("exact pending earlier source",JSON.stringify(earlier.source)===JSON.stringify(I.parent.targets[0].source));
 ck("earlier distinct Root peer",earlier.peer_packet==="7c234d25b7afdc09012fab612eb231c367155af6");
 const seen=new Set(I.plan.standard_roots);let edges=0;
 for(const n of I.plan.topological_order){ck("topological "+n,I.plan.graph[n].every(x=>seen.has(x)));edges+=I.plan.graph[n].filter(x=>x.startsWith("P196.")).length;seen.add(n);}
 const reached=new Set();function walk(n){if(!I.plan.graph[n]||reached.has(n))return;reached.add(n);I.plan.graph[n].forEach(walk);}walk(t.module);
 ck("9nodes9edges all reachable",I.plan.node_count===9&&I.plan.topological_order.length===9&&edges===9&&I.plan.project_import_edges===9&&reached.size===9);
 ck("4qualified4pending",I.plan.provider_count===4&&Object.keys(I.plan.providers).length===4&&I.plan.pending_provider_count===4&&Object.keys(I.plan.pending_providers).length===4);
 ck("literal imports",JSON.stringify([...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(t.imports));
 ck("events1/0/2/1",(I.source.match(/^#print axioms /gm)||[]).length===1&&(I.full.match(/^#print axioms /gm)||[]).length===1&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===2&&JSON.stringify(I.plan.ordered_native_events)==="[1,0,2,1]");
 ck("source only",I.plan.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 return {schema:"P196_NEXT_STEP_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,inverse_calls:0,scalar_enumerations:0};
}