function review(I,H){
 const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass}),p=I.plan,t=p.targets[0],th=t.contracts.find(c=>c.kind==="theorem"),heads=t.contracts.find(c=>c.kind==="definition");
 for(const[role,raw,pin]of[["source",I.source,t.source],["full",I.full,t.audit],["imported",I.imported,t.imported_audit]])ck(role+" exact identity",JSON.stringify(H.pin(raw))===JSON.stringify(pin));
 ck("one public theorem",(I.source.match(/^theorem /gm)||[]).length===1);ck("one public head definition",(I.source.match(/^def /gm)||[]).length===1);ck("two private lemmas",(I.source.match(/^private theorem /gm)||[]).length===2);
 ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(I.source));
 ck("complete source contract",I.source.includes("theorem actual_g17_seven_parents\n    "+th.header+" := by"));
 ck("complete full application",I.full.includes("example "+th.header+" :=\n  "+th.name+" "+th.arguments));
 ck("unconditional actual caller",th.arguments==="t n d can head"&&!th.header.includes("room :")&&!th.header.includes("clock :"));
 ck("full exact7 head equality",I.full.includes(heads.name+" = "+heads.body+" := rfl"));
 ck("source exact7 head body",I.source.includes("def SevenParentHeads : List (List Nat) :=\n  "+heads.body));
 ck("exact eight minus D",JSON.stringify(JSON.parse(heads.body))===JSON.stringify(I.slice.retained_after_accepted_d)&&I.slice.retained_after_accepted_d.length===7);
 ck("D exact sixth finite alternative",JSON.stringify(I.slice.live_heads[5])==="[9,16,12,4,12,4,16]");
 const oldHeader=I.actualTemplate.targets[0].contracts[0].header.replace("[1,7,7,8,14,14,9]","[10,6,10,7,7,7,11]").replaceAll("FiveParentHeads","SevenParentHeads");
 ck("entire old actual shape retained",th.header===oldHeader);
 ck("literal new room proof snippet",I.source.includes(I.room));
 ck("literal previous helper modulo macro",I.helper===I.oldHelper.replaceAll("reuseG46Original[","reuseG17Original["));
 ck("five canonical fields",(th.header.match(/Canonical \(orbit 196 \(t-/g)||[]).length===5);
 ck("five width equations",(th.header.match(/nextWidth \(columnSum/g)||[]).length===5);
 ck("five full maps",(th.header.match(/∀ i,i</g)||[]).length===5);
 const req=[
 ["actual numeric bounds","DecimalWidthGrowth.numeric196_width_bounds t"],
 ["original lower width","have lowerWidth : t+11≤4*n := by omega"],
 ["original upper width","have upperWidth : 2*n≤t+7 := by omega"],
 ["n3 uses only in-width middle","change d 1+d 1=6 at middle"],
 ["canonical digit bound","have digitZero : d 0≤9 := can.2.1 0 (by omega)"],
 ["canonical value retained","simpa only [hn] using can.2.2.2"],
 ["three-digit value expansion","change ((0+d 0*1)+d 1*10)+d 2*100=orbit 196 t at valueEq"],
 ["only original clock0/1","have early : t=0 ∨ t=1 := by omega"],
 ["accepted first step reused","rw [atOne,Lychrel196.first_steps.1] at valueEq"],
 ["odd center excluded","have center := ad.2.2.2.2 6 (by omega) (by omega)"],
 ["derived room clock reused","obtain ⟨room,clock⟩ := actual_room_clock t n d can head"],
 ["SAME first actual predecessor","previous_filtered t n d (by omega) (by omega) can"],
 ["SAME fifth actual predecessor","previous_filtered (t-4) E e (by omega) (by omega) canE"],
 ["correct four-step finite endpoint","have eight := eight_of_four_back"],
 ["all five members same chain","memberA memberB memberC memberE memberF"],
 ["D applied to SAME canonical a","(t-1) A a canA excluded"],
 ["retained H first9","have firstA : columnSum a A 0=9"],
 ["H end carry bit","have endBit := carry_bounded (columnSum a A) A adA.2.2.1 A"],
 ["H growth proved despite leading9","by_cases zeroA : carry (columnSum a A) A=0"],
 ["H flat equation same map","rw [mapA 0 (by omega),current0,firstA] at emitted0"],
 ["H flat contradiction exact decimal form","change 10=9+(9+carry (columnSum a A) (A-1))%10 at emitted0"],
 ["H own reflected bit","have farBit := carry_bounded (columnSum a A) A adA.2.2.1 (A-1)"],
 ["H exact growing width","have exactA : A+1=n"],
 ["all canonical maps returned","canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,\n    mapA,mapB,mapC,mapE,mapF,live,oneA,exactA"]];
 for(const[name,text]of req)ck(name,I.source.includes(text));
 ck("accepted D called exactly once",(I.source.match(/BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible/g)||[]).length===1);
 ck("no original orbit recalculation",!I.source.includes("orbit196_two")&&!I.source.includes("by decide\n\nprivate theorem orbit"));
 for(const[n,row]of Object.entries(I.oldD.providers))ck("literal old qualified "+n,JSON.stringify(row)===JSON.stringify(p.providers[n]));
 ck("literal accepted clock2",JSON.stringify(p.providers[I.clock.module])===JSON.stringify(I.clock));
 for(const n of ["P196.Direct196Overflow.BHighCarryShortBlock","P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"])ck("literal owner qualified "+n,JSON.stringify(p.providers[n])===JSON.stringify(I.qualified.providers[n]));
 ck("literal fresh D qualified row",JSON.stringify(p.providers[I.d.module])===JSON.stringify(I.d));
 ck("accepted D source exact",p.providers[I.d.module].source.git_blob==="d6ffaa829d3183f222733477c9484956cdc45aa3");
 ck("D copy-only authority",p.providers[I.d.module].authority.provider_replay_allowed===false&&p.providers[I.d.module].status==="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY");
 ck("exact pending finite8",JSON.stringify(p.pending_providers[I.finite.targets[0].module].source)===JSON.stringify(I.finite.targets[0].source));
 ck("88 qualified one pending",Object.keys(p.providers).length===88&&p.provider_count===88&&Object.keys(p.pending_providers).length===1&&p.pending_provider_count===1);
 ck("all88 source/object pins",Object.values(p.providers).every(r=>r.source&&r.object&&/^[0-9a-f]{40}$/.test(r.source.git_blob)&&/^[0-9a-f]{40}$/.test(r.object.git_blob)));
 const seen=new Set(p.standard_roots);let edges=0;for(const n of p.topological_order){ck("topological "+n,p.graph[n].every(x=>seen.has(x)));edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;seen.add(n);}
 const reached=new Set();function walk(n){if(!p.graph[n]||reached.has(n))return;reached.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("90reachable157edges",p.node_count===90&&p.topological_order.length===90&&reached.size===90&&edges===157&&p.project_import_edges===157);
 ck("literal imports",JSON.stringify([...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(t.imports));
 ck("2/0/4/2 query scope",(I.source.match(/^#print axioms /gm)||[]).length===2&&(I.full.match(/^#print axioms /gm)||[]).length===2&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===4&&JSON.stringify(p.ordered_native_events)==="[2,0,4,2]");
 ck("one definition body metadata",t.predicate_bodies===1&&t.full_theorem_count===1&&t.full_literal_declarations===2);
 const inv=JSON.parse(JSON.stringify(p));inv.targets[0].predicate_bodies=0;inv.accepted_followon_provider_count=1;
 ck("two metadata corrections inverse",JSON.stringify(inv)===JSON.stringify(I.beforeCount));
 ck("qualified provider partition",p.original_provider_count===83&&p.accepted_followon_provider_count===5&&p.provider_count===88&&p.original_provider_count+p.accepted_followon_provider_count===p.provider_count);
 const secondInverse=JSON.parse(JSON.stringify(p));secondInverse.accepted_followon_provider_count=1;
 ck("sole followon count correction",JSON.stringify(secondInverse)===JSON.stringify(I.beforeFollowon));
 ck("uncompiled target",p.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 return{schema:"P196_G17_SEVEN_ACTUAL_PARENTS_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,inverse_calls:0,pruning_calls:0,orbit_regenerations:0,provider_replays:0};
}