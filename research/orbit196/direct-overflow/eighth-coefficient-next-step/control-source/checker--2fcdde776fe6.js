function review(I,H){
 const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass});
 const p=I.plan,t=p.targets[0],c=t.contracts[0];
 for(const[role,raw,pin]of[["source",I.source,t.source],["full",I.full,t.audit],["imported",I.imported,t.imported_audit]])ck(role+" exact identity",JSON.stringify(H.pin(raw))===JSON.stringify(pin));
 ck("public source contract",I.source.includes("theorem actual_g46_eighth_bound\n    "+c.header+" := by"));
 ck("full typed application",I.full.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
 ck("imported exact endpoint",I.imported.includes("#check "+c.name)&&I.imported.includes("#print axioms "+c.name));
 ck("only actual canonical/head premises",c.arguments==="t n d can head"&&!c.header.includes("clock :")&&!c.header.includes("room :"));
 ck("exact unconditional G7 bound",c.header.endsWith("columnSum d n 7≤4"));
 ck("one public theorem",(I.source.match(/^theorem /gm)||[]).length===1);
 ck("six private theorems",(I.source.match(/^private theorem /gm)||[]).length===6);
 ck("one private filter",(I.source.match(/^private def /gm)||[]).length===1);
 ck("two finite kernel checks",(I.source.match(/decide \+kernel/g)||[]).length===2);
 ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(I.source));
 ck("complete raw parent equality",I.source.includes("fastPrefixPredecessors [10,15,1,16,16,16,2] =\n      [[5,7,10,17,17,17,10]]"));
 ck("original full filter",I.source.includes("(fastPrefixPredecessors w).filter fun v =>\n    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset\n      (SevenColumn.Certificate.wordCode (v.take 3))).isSome"));
 ck("all filtered J alternatives tested",I.source.includes("(filteredPredecessors [5,7,10,17,17,17,10]).all (fun w =>"));
 ck("ports exactly14 and1or10",I.source.includes("decide (w.getD 0 0=14 ∧ (w.getD 6 0=1 ∨ w.getD 6 0=10))) = true"));
 ck("saved G row exact",JSON.stringify(I.rows.g.word)==="[10,15,1,16,16,16,2]"&&JSON.stringify(I.rows.g.all)==="[[5,7,10,17,17,17,10]]");
 ck("all27 saved H raw alternatives",I.rows.h.all.length===27&&I.rows.h.edges.length===26&&I.rows.h.blocked.length===1);
 ck("exact blocked original triple",JSON.stringify(I.rows.h.blocked)==="[[2,13,14,18,8,8,15]]");
 ck("all26 saved filtered ports",I.rows.h.edges.every(w=>w[0]===14&&(w[6]===1||w[6]===10)));
 ck("saved rows retain all branches",I.rows.h.all.every(w=>[...I.rows.h.edges,...I.rows.h.blocked].some(v=>JSON.stringify(v)===JSON.stringify(w))));
 ck("no pruning mask premise",!c.header.includes("mask")&&!I.source.includes("removed_states")&&!I.source.includes("old_word_live"));
 ck("old previous_filtered literal modulo macro",I.helper===I.oldHelper.replaceAll("reuseFiveParentOriginal[","reuseG46Original["));
 const req=[
 ["width13 derived","have room := room_of_head n (columnSum d n) three adG head"],
 ["clock19 derived","have clock : 19≤t := by omega"],
 ["small widths3through12","n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12"],
 ["first SAME predecessor","previous_filtered t n d (by omega) (by omega) can"],
 ["second SAME predecessor","previous_filtered (t-1) A a (by omega) (by omega) canA"],
 ["raw unique parent used","(List.mem_filter.mp memberA).1"],
 ["H nongrowth","outer_small_no_overflow (columnSum a A) A adA (by omega)"],
 ["H width equality","have exactA : A=n"],
 ["J growing","OverflowNormalizationNine.outer_large_overflow\n    (columnSum b B) B adB (by omega)"],
 ["J width equality","have exactB : B+1=A"],
 ["growing emission original owner","let supplier := `P196.Direct196Overflow.EighthBoundaryLift"],
 ["same J seventh emission","(columnSum b B) B 7 adB (by decide) (by omega) oneB"],
 ["same H output map","rw [mapB 7 (by omega),show (7:Nat)-1=6 by decide] at emittedB"],
 ["bounded remainder","have lowDigitB := Nat.mod_lt"],
 ["bounded own J far carry","have farBitB := carry_bounded (columnSum b B) B adB.2.2.1 (B-7)"],
 ["H cap11","have capA : columnSum a A 7≤11"],
 ["H ordinary6 prefix","simp only [DecimalDigits.carry,firstA,a1,a2,a3,a4,a5]"],
 ["H ordinary7","have low7A : carry (columnSum a A) 7=1"],
 ["actual G coefficient6","have g6 : columnSum d n 6=2"],
 ["H far7 from same G emission6","rw [mapA 6 (by omega),a6,low6A,g6,"],
 ["H reflected7","have far7A : carry (columnSum a A) (A-7)=1"],
 ["exact H reflected transition7","rw [far7A,show A-1-7=A-8 by omega] at reverse7"],
 ["same H emission7","rw [mapA 7 (by omega),low7A,show A-1-7=A-8 by omega] at emitted7"]];
 for(const[name,text]of req)ck(name,I.source.includes(text));
 for(const[n,row]of Object.entries(I.parent.providers))ck("literal old qualified "+n,JSON.stringify(row)===JSON.stringify(p.providers[n]));
 ck("literal accepted24c row",JSON.stringify(p.providers["P196.Direct196Overflow.EighthBoundaryLift"])===JSON.stringify(I.lift));
 ck("exact85 qualified",Object.keys(p.providers).length===85&&p.provider_count===85);
 ck("zero pending",Object.keys(p.pending_providers).length===0&&p.pending_provider_count===0);
 ck("all85 source/object pins present",Object.values(p.providers).every(r=>r.source&&r.object&&/^[0-9a-f]{40}$/.test(r.source.git_blob)&&/^[0-9a-f]{40}$/.test(r.object.git_blob)));
 const seen=new Set(p.standard_roots);let edges=0;
 for(const n of p.topological_order){ck("topological "+n,p.graph[n].every(x=>seen.has(x)));edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;seen.add(n);}
 const reached=new Set();function walk(n){if(!p.graph[n]||reached.has(n))return;reached.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("86reachable149edges",p.node_count===86&&p.topological_order.length===86&&reached.size===86&&edges===149&&p.project_import_edges===149);
 ck("source imports exact",JSON.stringify([...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(t.imports));
 ck("1/0/2/1 actual query scope",(I.source.match(/^#print axioms /gm)||[]).length===1&&(I.full.match(/^#print axioms /gm)||[]).length===1&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===2&&JSON.stringify(p.ordered_native_events)==="[1,0,2,1]");
 ck("no target object acceptance",t.object===null&&p.status==="SOURCE_ONLY_UNCOMPILED");
 return{schema:"P196_G46_EIGHTH_BOUND_DISTINCT_PEER_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,inverse_calls:0,pruning_calls:0,original_table_evaluations:0,native_calls:0};
}