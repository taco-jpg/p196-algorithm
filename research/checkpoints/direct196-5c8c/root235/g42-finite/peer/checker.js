return function peer(i,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=i.source,F=i.full,I=i.imported,P=JSON.parse(i.plan),D=JSON.parse(i.slice),O=JSON.parse(i.oldPlan),T=P.targets[0];
 test("source_pin",eq(H.pin(S),T.source));test("full_pin",eq(H.pin(F),T.audit));test("import_pin",eq(H.pin(I),T.imported_audit));
 test("raw_H_literal",eq(D.H_parent,i.originalH));test("41raw40filtered",D.H_parent.all.length===41&&D.H_parent.edges.length===40&&D.H_parent.blocked.length===1);
 const chosen=D.H_parent.edges.filter(w=>w[6]===17),key=w=>w.join(","),live=new Set(D.retained.map(key)),dead=new Set(D.roots.map(x=>key(x.word)));
 test("tail17_count20",chosen.length===20);test("8retained12dead",live.size===8&&dead.size===12);
 test("partition_exact",chosen.every(w=>live.has(key(w))!==dead.has(key(w)))&&[...live,...dead].every(k=>chosen.some(w=>key(w)===k)));
 test("132unique_rows",D.records.length===132&&new Set(D.records.map(x=>key(x.word))).size===132);
 const rows=new Map(D.records.map(r=>[key(r.word),r])),originals=new Map(i.originalRecords.map(x=>[x.index,x]));
 for(const r of D.records){
  const o=originals.get(r.index);
  test("original_raw_"+r.index,!!o&&r.origin===o.origin&&eq(r.word,o.record.word)&&eq(r.all,o.record.all));
  test("original_filtered_"+r.index,!!o&&eq(r.filtered,o.record.edges)&&eq(r.edges,o.record.edges));
  test("strict_given_rank_"+r.index,r.edges.length===0?r.rank===0:r.edges.every(w=>rows.has(key(w))&&rows.get(key(w)).rank<r.rank));
 }
 test("all12_dead_roots_covered",D.roots.every(r=>rows.has(key(r.word))&&rows.get(key(r.word)).rank===r.rank&&r.rank<=4));
 test("maxrank4",D.max_root_rank===4&&Math.max(...D.roots.map(r=>r.rank))===4);
 test("five_further_edges",S.includes("(filteredPredecessors g).all (fun a =>")&&S.includes("(filteredPredecessors d).all (fun _ => false)))))"));
 test("tail_guard_preserved",S.includes("if g.getD 6 0=17 then")&&T.contracts[2].header.includes("(tail : g.getD 6 0=17)"));
 test("live_short_circuit",S.includes("if g ∈ EightJHeads then true else"));
 test("proof_discharges_both_guards",S.includes("rw [if_pos tail,if_neg live] at first"));
 test("five_quantifier_eliminations",(S.match(/List\.all_eq_true\.mp/g)||[]).length===6);
 test("terminal_false",S.includes("have impossible : false = true := (List.all_eq_true.mp fifth) e he")&&S.includes("False.elim (Bool.false_ne_true impossible)"));
 test("ordinary_finite_kernel",(S.match(/decide \+kernel/g)||[]).length===1);
 test("no_proof_holes",!(/\b(sorry|admit|axiom|native_decide)\b/.test(S)));
 test("public_counts",(S.match(/^def /gm)||[]).length===2&&(S.match(/^theorem /gm)||[]).length===1&&T.predicate_bodies===2&&T.full_theorem_count===1);
 test("events3_0_6_3",eq(P.ordered_native_events,[3,0,6,3])&&(S.match(/^#print axioms /gm)||[]).length===3&&(F.match(/^#print axioms /gm)||[]).length===3&&(I.match(/^#(check|print axioms) /gm)||[]).length===6);
 for(const c of T.contracts){
  const short=c.name.split(".").at(-1);
  if(c.kind==="definition"){
   test("whole_definition_"+short,S.includes("def "+short+" "+c.header+" :=\n  "+c.body));
   test("whole_full_definition_"+short,F.replace(/\s+/g," ").includes(c.body.replace(/\s+/g," ")));
  }else{
   test("whole_source_type_"+short,S.includes("theorem "+short+"\n    "+c.header+" := by"));
   test("whole_full_type_"+short,F.includes("example "+c.header+" :="));
   test("exact_full_application_"+short,F.replace(/\s+/g," ").includes(c.name+" "+c.arguments));
  }
  test("check_"+short,I.includes("#check "+c.name));test("full_axioms_"+short,F.includes("#print axioms "+c.name));
 }
 test("exact8_retained_heads",T.contracts[0].body.replace(/\s/g,"")===JSON.stringify(D.retained));
 test("same_original_filter_definition",T.contracts[1].body===O.targets[0].contracts[1].body);
 test("wordCode_fully_qualified",S.includes("SevenColumn.Certificate.wordCode"));
 for(const[k,v]of Object.entries(O.providers))test("literal_original_provider_"+k,eq(v,P.providers[k]));
 test("16providers0pending",P.provider_count===16&&Object.keys(P.providers).length===16&&P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0);
 const roots=new Set(P.standard_roots),seen=new Set(),active=new Set(),order=[];function visit(k){if(roots.has(k)||seen.has(k))return;if(active.has(k))throw Error("cycle");active.add(k);for(const x of P.graph[k])visit(x);active.delete(k);seen.add(k);order.push(k);}visit(T.module);
 test("17reachable_nodes",seen.size===17&&P.node_count===17&&P.reachable_node_count===17&&Object.keys(P.graph).length===17);
 test("23project_edges",P.project_import_edges===23&&Object.values(P.graph).flat().filter(x=>x.startsWith("P196.")).length===23);
 test("topology_exact",eq(order,P.topological_order));
 test("imports_exact",eq(T.imports,(S.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))&&eq(P.graph[T.module],T.imports));
 test("no_actual_clock_width_claim",!/^theorem actual_/m.test(S)&&!T.contracts[2].header.includes("Canonical"));
 test("source_only",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 const failures=checks.filter(x=>!x.pass);return{status:failures.length?"FAIL":"PASS_DISTINCT_SOURCE_API_REVIEW",checks:checks.length,failed:failures.length,failures,items:checks,source_compilation_performed:false,inverse_evaluations:0,rank_recomputations:0,new_pruning_rounds:0};
};