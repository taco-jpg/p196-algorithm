return (function review(inputs,refs){
  const H=(new Function(inputs.integrity))(),rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
  function check(name,ok,detail=null){rows.push({name,ok:!!ok,detail});}
  for(const[k,p]of Object.entries(refs))check("whole_pin:"+k,eq(H.pin(inputs[k]),p));
  const fp=JSON.parse(inputs.finitePlan),ap=JSON.parse(inputs.actualPlan),pp=JSON.parse(inputs.provisionalPlan),op=JSON.parse(inputs.oldFinitePlan),slice=JSON.parse(inputs.slice);
  const f=fp.targets[0],a=ap.targets[0],root=[10,6,10,7,7,7,11],removed=[9,16,12,4,12,4,16];
  function contractChecks(tag,t,source,full,imp,events){
    check(tag+":source_pin",eq(t.source,H.pin(source)));check(tag+":full_pin",eq(t.audit,H.pin(full)));check(tag+":imported_pin",eq(t.imported_audit,H.pin(imp)));
    const defs=t.contracts.filter(c=>c.kind==="definition"),thms=t.contracts.filter(c=>c.kind==="theorem");
    check(tag+":declaration_counts",defs.length===t.definition_endpoints.length&&thms.length===t.full_theorem_count&&defs.length+thms.length===t.full_literal_declarations);
    check(tag+":definition_body_count",t.predicate_bodies===defs.length,{recorded:t.predicate_bodies,expected:defs.length});
    check(tag+":no_holes",!/\b(?:sorry|admit|native_decide|unsafe)\b|\baxiom\s/.test(source));
    const actualImports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);check(tag+":literal_imports",eq(actualImports,t.imports));
    for(const c of t.contracts){const local=c.name.split(".").at(-1);
      if(c.kind==="definition"){check(tag+":source_definition:"+local,norm(source).includes(norm("def "+local+" "+c.header+" := "+c.body)));check(tag+":full_definition:"+local,norm(full).includes(norm(c.name+(c.arguments?" "+c.arguments:"")+" = "+c.body+" := rfl")));}
      else{check(tag+":source_theorem_type:"+local,norm(source).includes(norm("theorem "+local+" "+c.header+" := by")));check(tag+":full_theorem_type:"+local,norm(full).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));}
    }
    const qs=t.query_names;check(tag+":all_imported_queries",qs.every(n=>imp.includes("#check "+n+"\n")&&imp.includes("#print axioms "+n+"\n")));
    check(tag+":exact_imported_query_count",(imp.match(/^#(?:check|print axioms) /gm)||[]).length===events[2]);
    check(tag+":source_query_count",(source.match(/^#print axioms /gm)||[]).length===events[0]);
    check(tag+":full_example_count",(full.match(/^example(?: | :)/gm)||[]).length===events[3]);
    check(tag+":event_contract",eq(tag==="finite"?fp.ordered_native_events:ap.ordered_native_events,events));
  }
  contractChecks("finite",f,inputs.finiteSource,inputs.finiteFull,inputs.finiteImported,[3,0,6,3]);
  contractChecks("actual",a,inputs.actualSource,inputs.actualFull,inputs.actualImported,[2,0,4,2]);
  const eight=JSON.parse(f.contracts.find(c=>c.kind==="definition"&&c.name.endsWith(".EightParentHeads")).body),seven=JSON.parse(a.contracts.find(c=>c.kind==="definition").body);
  check("finite_exact_eight_saved",eq(eight,slice.live_heads)&&eight.length===8);
  check("actual_exact_seven_saved",eq(seven,slice.retained_after_accepted_d)&&seven.length===7);
  check("remove_only_d_cap",eq(seven,eight.filter(w=>!eq(w,removed)))&&eight.filter(w=>eq(w,removed)).length===1);
  check("root_exact",eq(slice.root_raw.word,root)&&slice.root_raw.all.length===33&&slice.root_raw.edges.length===32&&slice.root_raw.blocked.length===1);
  const r4=JSON.parse(inputs.original06055),r5=JSON.parse(inputs.original63671),origins={4:{base:r4.parent_nodes,rows:r4.added},5:{base:r5.parent_node_count,rows:r5.added}};
  check("root_literal_original06055",eq(slice.root_raw,r4.added[17]));
  check("origin_pins_literal",slice.origins["4"]===refs.original06055.git_blob&&slice.origins["5"]===refs.original63671.git_blob);
  const recs=slice.records,byWord=new Map(recs.map(r=>[r.raw.word.join(","),r]));
  check("complete94_unique_rows",recs.length===94&&byWord.size===94);
  for(const rec of recs){const old=origins[rec.origin];check("literal_saved_record:"+rec.index,!!old&&eq(rec.raw,old.rows[rec.index-old.base]));}
  const live=new Set(eight.map(w=>w.join(","))),dead=slice.root_raw.edges.filter(w=>!live.has(w.join(",")));
  check("24_dead_roots",dead.length===24&&dead.every(w=>byWord.has(w.join(","))));
  check("stored_root_rank_max3",Math.max(...dead.map(w=>byWord.get(w.join(",")).rank))===3&&slice.dead_scope.max_root_rank===3);
  check("four_edges_scope",slice.dead_scope.further_edges_after_H===4&&slice.dead_scope.roots===24&&slice.dead_scope.rows===94);
  check("frozen_rank_labels_decrease",recs.every(r=>Number.isInteger(r.rank)&&r.rank>=0&&r.rank<=3&&r.raw.edges.every(w=>byWord.has(w.join(","))&&byWord.get(w.join(",")).rank<r.rank)));
  check("rank_zero_empty",recs.filter(r=>r.rank===0).every(r=>r.raw.edges.length===0));
  check("no_live_in_dead_scope",eight.every(w=>!byWord.has(w.join(","))));
  const normProof=inputs.oldFiniteSource.replaceAll("COneAOneFiveParentFinite","COneAOneG17ParentFinite").replaceAll("FiveParentHeads","EightParentHeads").replaceAll("[1,7,7,8,14,14,9]","[10,6,10,7,7,7,11]").replaceAll("five_of_four_back","eight_of_four_back");
  const extract=(s,begin,end)=>s.slice(s.indexOf(begin),s.indexOf(end,s.indexOf(begin))).trim();
  check("finite_private_certificate_template",extract(normProof,"private theorem four_back_checked","/--")===extract(inputs.finiteSource,"private theorem four_back_checked","/--"));
  check("finite_public_proof_template",extract(normProof,"theorem eight_of_four_back","\n#print axioms")===extract(inputs.finiteSource,"theorem eight_of_four_back","\n#print axioms"));
  const oldFactory=extract(inputs.oldHistory,"private theorem previous_filtered","\n/--").replaceAll("reuseLiveParentOriginal","reuseG17Original");
  const newFactory=extract(inputs.actualSource,"private theorem previous_filtered","\ntheorem actual_g17");
  check("actual_factory_literal_old115b",oldFactory===newFactory);
  const h=a.contracts.find(c=>c.kind==="theorem").header;
  check("actual_caller_only_can_and_head",h.startsWith("(t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 7=[10,6,10,7,7,7,11]) :\n    14≤n ∧ 21≤t"));
  check("five_same_canonical_rows",(h.match(/Canonical \(orbit 196 \(t-/g)||[]).length===5);
  check("five_same_width_maps",(h.match(/nextWidth /g)||[]).length===5&&(h.match(/∀ i,i</g)||[]).length===5);
  check("five_factory_invocations",(inputs.actualSource.match(/:=\n    previous_filtered /g)||[]).length===5);
  check("finite_api_same_rows",inputs.actualSource.includes("(wordPrefix (columnSum a A) 7) (wordPrefix (columnSum b B) 7)\n    (wordPrefix (columnSum c C) 7) (wordPrefix (columnSum e E) 7)\n    (wordPrefix (columnSum f F) 7) memberA memberB memberC memberE memberF"));
  check("d_cap_called_once_same_a",(inputs.actualSource.match(/actual_nine_sixteen_twelve_four_impossible/g)||[]).length===1&&inputs.actualSource.includes("(t-1) A a canA excluded"));
  check("width3_uses_first_steps_only",inputs.actualSource.includes("Lychrel196.first_steps.1")&&inputs.actualSource.includes("change d 1+d 1=6 at middle")&&inputs.actualSource.includes("have early : t=0 ∨ t=1 := by omega"));
  check("original_numeric_api_present",inputs.foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&inputs.foundation.includes("orbit 196 1 = 887 ∧ orbit 196 2 = 1675"));
  check("original_predecessor_api_present",inputs.previousActual.includes("theorem previous_columns (t L : Nat)")&&inputs.previousActual.includes("private theorem prefix_congr")&&inputs.previousActual.includes("private theorem take_prefix"));
  check("original_prefix_api_room",inputs.actualPrefix.includes("(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L)"));
  check("clock2_api_exact",inputs.clock.includes("(can : Canonical (orbit 196 t) d L) (afterTwo : 2≤t)")&&inputs.clock.includes("4≤L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)"));
  check("same_h_growth_retained",h.endsWith("carry (columnSum a A) A=1 ∧ A+1=n")&&inputs.actualSource.includes("change 10=9+(9+carry (columnSum a A) (A-1))%10 at emitted0"));
  for(const[m,r]of Object.entries(op.providers))check("finite_literal_original_provider:"+m,eq(fp.providers[m],r));
  for(const[m,r]of Object.entries(pp.providers))check("actual_literal_old85:"+m,eq(ap.providers[m],r));
  const high=JSON.parse(inputs.qualifiedHighPlan),drow=JSON.parse(inputs.dQualifiedRow),adoption=JSON.parse(inputs.dAdoption),dmod=drow.module;
  for(const m of ["P196.Direct196Overflow.BHighCarryShortBlock","P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"])check("exact_qualified_promotion:"+m,eq(ap.providers[m],high.providers[m]));
  check("exact_qualified_d_row",eq(ap.providers[dmod],drow));
  const admitted=adoption.admitted.find(x=>x.module===dmod);
  check("d_adoption_source_object_join",!!admitted&&eq(admitted.source,drow.source)&&eq(admitted.object,drow.object)&&eq(admitted.events,[2,0,4,2]));
  check("d_original_receipts_join",!!admitted&&eq(admitted.evidence.completion,drow.authority.completion)&&eq(admitted.evidence.source_consumption,drow.authority.source_consumption)&&eq(admitted.evidence.report,drow.authority.native_report));
  check("d_actual_source_pin",eq(H.pin(inputs.dSource),drow.source));
  check("d_exact_public_contract",drow.contracts.some(c=>c.header==="(t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 7=[9,16,12,4,12,4,16]) : False"));
  check("qualification_not_registry",adoption.canonical_registry_admission===false&&drow.authority.provider_replay_allowed===false);
  const adjustedTargets=JSON.parse(JSON.stringify(pp.targets));adjustedTargets[0].predicate_bodies=1;
  check("three_promotions_only",Object.keys(ap.providers).length===88&&Object.keys(pp.providers).length===85&&Object.keys(ap.pending_providers).length===1&&eq(ap.targets,adjustedTargets)&&eq(ap.graph,pp.graph)&&eq(ap.topological_order,pp.topological_order));
  const countBefore=JSON.parse(inputs.actualPlanBeforeCount),countExpected=JSON.parse(JSON.stringify(countBefore));countExpected.targets[0].predicate_bodies=1;
  const intermediate=JSON.parse(inputs.actualPlanAfterDefinitionCount);
  check("exact_one_field_definition_count_correction",countBefore.targets[0].predicate_bodies===0&&eq(intermediate,countExpected));
  const finalExpected=JSON.parse(JSON.stringify(intermediate));finalExpected.accepted_followon_provider_count=5;
  check("exact_one_field_followon_count_correction",intermediate.accepted_followon_provider_count===1&&eq(ap,finalExpected));
  check("qualified_partition_count",ap.original_provider_count===83&&ap.accepted_followon_provider_count===5&&ap.provider_count===88&&ap.original_provider_count+ap.accepted_followon_provider_count===ap.provider_count);
  for(const [tag,p,t,count,edges]of [["finite",fp,f,17,23],["actual",ap,a,90,157]]){const all={...p.providers,...p.pending_providers,[t.module]:t},standard=new Set(["Lean","Std"]),seen=new Set(),active=new Set();let bad=false;const top=[];
    function visit(m){if(standard.has(m)||seen.has(m))return;if(active.has(m)||!all[m]){bad=true;return;}active.add(m);for(const k of p.graph[m]||[])visit(k);active.delete(m);seen.add(m);top.push(m);}
    visit(t.module);
    check(tag+":all_rows_match_graph",Object.entries(all).every(([m,r])=>eq(r.imports,p.graph[m])));
    check(tag+":exact_graph_counts",Object.keys(all).length===count&&seen.size===count&&!bad&&p.node_count===count&&p.reachable_node_count===count);
    check(tag+":exact_project_edges",Object.values(p.graph).reduce((n,x)=>n+x.filter(y=>!standard.has(y)).length,0)===edges&&p.project_import_edges===edges);
    check(tag+":topological_order",eq(top,p.topological_order));
    check(tag+":target_uncompiled",t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
  }
  const failures=rows.filter(x=>!x.ok);
  return {schema:"p196.g17-finite-actual-distinct-comparison.v1",status:failures.length?"FINDINGS":"PASS_SOURCE_API_AND_SAVED_DATA_COMPARISON",checks:rows.length,failed:failures.length,failures,rows,native_calls:0,provider_replays:0,inverse_calls:0,pruning_calls:0,scalar_enumerations:0,lean_status:"SOURCE_ONLY_UNCOMPILED"};
})(inputs,refs);
