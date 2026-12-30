function auditSavedBindings(result,binding,literals) {
  const checks=[],failures=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=q=>q.join(",");
  function check(id,pass,detail){const r={id,pass:!!pass};if(!pass)r.detail=detail;checks.push(r);if(!pass)failures.push(r);}
  const roots=result.root_context_groups,nodes=result.nodes,edges=result.edges,physical=result.physical_records;
  const nodeMap=new Map(nodes.map(n=>[n.id,n])),recordMap=new Map(physical.map(p=>[p.id,p])),edgeMap=new Map(edges.map(e=>[e.id,e]));
  const bySource=new Map(),incoming=new Map(),byRoot=new Map(roots.map(r=>[r.id,[]]));
  for(const e of edges){const k=e.source_id+"|"+e.eta;check("edge.unique."+e.id,!bySource.has(k),{k});bySource.set(k,e);if(e.target_id!==null){const a=incoming.get(e.target_id)??[];a.push(e);incoming.set(e.target_id,a);}}
  check("graph.counts",nodes.length===3124&&edges.length===6246&&physical.length===6246&&roots.length===133);
  check("root.source_literal_order",eq(literals.srcs53,roots.map(r=>r.prefix)));
  check("binding.initial_original_order",eq(binding.initial.original_order,roots.map(r=>r.id)));
  check("binding.root_context_groups",eq(binding.initial.root_context_groups,roots));
  check("binding.context_table",eq(binding.initial.context_table,result.context_table));
  check("binding.predecessors",eq(binding.predecessor_roots,result.predecessor_roots));
  const physicalKeys=new Set();for(const p of physical){
    const k=p.phase+"|"+key(p.source_prefix)+"|"+p.eta;
    check("physical.key."+p.id,p.key===k&&!physicalKeys.has(k)&&recordMap.get(p.id)===p,{k});physicalKeys.add(k);
    check("physical.saved_flags."+p.id,typeof p.partial_edge.value==="boolean"&&typeof p.target_guard.value==="boolean"&&p.eta>=0&&p.eta<=1&&p.origin.kind==="NEW_PHYSICAL_EVALUATION");
  }
  for(const n of nodes){
    check("node.id_and_layer."+n.id,nodeMap.get(n.id)===n&&result.layers.some(l=>l.phase===n.phase&&l.node_ids.includes(n.id)));
    const localDepth=result.scope.depth_schedule?.[n.phase-53]??result.scope.schedule?.[n.phase-53];
    if(localDepth!==undefined)check("node.saved_depth."+n.id,n.prefix.length===localDepth);
    for(const root of n.root_ids){if(byRoot.has(root))byRoot.get(root).push(n);else check("node.unknown_root."+n.id,false,{root});}
    if(n.phase<73)check("node.both_bits."+n.id,bySource.has(n.id+"|0")&&bySource.has(n.id+"|1"));
    else check("node.terminal_has_no_outgoing."+n.id,!bySource.has(n.id+"|0")&&!bySource.has(n.id+"|1"));
    if(n.phase===53)check("node.root_entry."+n.id,eq(n.prefix,roots[n.id]?.prefix)&&eq(n.root_ids,[n.id])&&n.history===null);
    else{
      const rs=[...new Set((incoming.get(n.id)??[]).flatMap(e=>nodeMap.get(e.source_id).root_ids))].sort((a,b)=>a-b);
      check("node.incoming_all_roots."+n.id,eq(rs,n.root_ids));
    }
    check("node.history_boundary."+n.id,n.phase>=54&&n.phase<=56?typeof n.history?.z==="number"&&typeof n.history?.u==="number":n.history===null);
  }
  for(const l of result.layers)check("layer.complete."+l.phase,eq(l.node_ids,nodes.filter(n=>n.phase===l.phase).map(n=>n.id)));
  for(const e of edges){
    const n=nodeMap.get(e.source_id),p=recordMap.get(e.physical_record_id),t=e.target_id===null?null:nodeMap.get(e.target_id);
    const accepted=e.source_guard.value&&p.partial_edge.value&&p.target_guard.value;
    check("edge.record_identity."+e.id,e.phase===n.phase&&e.eta===p.eta&&p.phase===n.phase&&eq(p.source_prefix,n.prefix));
    check("edge.saved_boolean_implication."+e.id,accepted===e.carried_all_source_roots&&accepted===(t!==null));
    if(t)check("edge.target_join."+e.id,t.phase===n.phase+1&&eq(t.prefix,p.destination)&&n.root_ids.every(id=>t.root_ids.includes(id)));
    const expected=n.phase===53?"SOURCE53":n.phase===54?"UNRESTRICTED54":n.phase===55?"HISTORY55":n.phase===56?"HISTORY56":"AFTER_WINDOW";
    check("edge.guard_context."+e.id,e.source_guard.kind===expected&&(n.phase===54||n.phase>=57?e.source_guard.value===true:true)&&(n.phase>=54&&n.phase<=56?e.source_guard.z===n.history.z&&e.source_guard.u===n.history.u:true));
    if(t&&n.phase===53)check("edge.history_creation."+e.id,eq(t.history,{z:e.source_guard.z,u:e.source_guard.u}));
    if(t&&n.phase>=54&&n.phase<=55)check("edge.history_preservation."+e.id,eq(t.history,n.history));
    if(t&&n.phase===56)check("edge.history_discharge."+e.id,t.history===null);
  }
  const deadIds=result.root_summaries.filter(r=>r.status==="DEAD_BY73").map(r=>r.root),liveIds=result.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH73").map(r=>r.root),deadSet=new Set(deadIds);
  check("root.dead80",deadIds.length===80&&eq(deadIds,binding.initial.dead_root_ids)&&eq(literals.dead53,deadIds.map(i=>roots[i].prefix)));
  check("root.live53",liveIds.length===53&&eq(liveIds,binding.initial.surviving_root_ids)&&eq(literals.surviving53,liveIds.map(i=>roots[i].prefix)));
  for(const r of result.root_summaries){
    const q=roots[r.root],reachable=byRoot.get(r.root),terms=reachable.filter(n=>n.phase===73).map(n=>n.id);
    check("root.summary."+r.root,eq(r.prefix,q.prefix)&&r.predecessor_root_id===q.predecessor_root_id&&r.source_terminal53_node_id===q.source_terminal53_node_id&&r.sixth_coefficient===q.sixth_coefficient&&eq(r.parent_incidence_ids,q.context_ids)&&eq(r.terminal_ids,terms)&&r.last_reachable_phase===Math.max(...reachable.map(n=>n.phase))&&(terms.length===0)===(r.status==="DEAD_BY73"));
  }
  check("binding.early_nodes",eq(binding.early_window.nodes,nodes.filter(n=>n.phase<57)));
  check("binding.early_edges",eq(binding.early_window.edges,edges.filter(e=>e.phase<57).map(e=>({edge_id:e.id,source_id:e.source_id,eta:e.eta,source_guard:e.source_guard,physical_record_id:e.physical_record_id,target_id:e.target_id}))));
  check("binding.early_window_scope",eq(binding.early_window.source_phases,[53,54,55,56])&&binding.early_window.history_forgotten_at===57);
  for(const kind of ["dead","live"])for(const p of binding.initial.parts[kind])check("window.source_part."+p.name,eq(literals[p.name],p.root_ids.map(i=>roots[i].prefix))&&p.root_ids.length<=2&&p.root_ids.every(i=>kind==="dead"?deadSet.has(i):!deadSet.has(i)));
  const grouped=new Map();
  for(const n of nodes.filter(n=>n.phase>=57)){const k=n.phase+"|"+key(n.prefix);const a=grouped.get(k)??[];a.push(n);grouped.set(k,a);}
  check("binding.physical_literal_count",binding.physical_literal_bindings.length===grouped.size,{binding:binding.physical_literal_bindings.length,grouped:grouped.size});
  const seenBindings=new Set();
  for(const b of binding.physical_literal_bindings){
    const k=b.phase+"|"+key(b.prefix),ns=grouped.get(k)??[],rs=[...new Set(ns.flatMap(n=>n.root_ids))].sort((a,b)=>a-b);
    check("binding.literal."+k,!seenBindings.has(k)&&eq(b.node_ids,ns.map(n=>n.id))&&eq(b.root_ids,rs)&&b.dead===rs.some(i=>deadSet.has(i))&&literals[b.part].some(q=>eq(q,b.prefix))&&literals[b.forest].rows.some(q=>eq(q,b.prefix)));
    seenBindings.add(k);
  }
  for(const p of binding.phases){
    const members=binding.physical_literal_bindings.filter(b=>b.phase===p.phase),dead=members.filter(b=>b.dead).map(b=>b.prefix),extra=members.filter(b=>!b.dead).map(b=>b.prefix);
    check("literal.phase."+p.phase,eq(literals["deadAt"+p.phase],dead)&&eq(literals["extraAt"+p.phase],extra)&&eq(literals["fullAt"+p.phase],dead.concat(extra))&&p.dead_rows===dead.length&&p.extra_rows===extra.length);
  }
  const partMap=new Map();for(const b of binding.physical_literal_bindings){const a=partMap.get(b.part)??[];a.push(b);partMap.set(b.part,a);}
  for(const [name,rows] of partMap)check("literal.part."+name,eq(literals[name],rows.map(x=>x.prefix))&&rows.length<=16);
  for(const p of binding.step_parts){
    const rows=partMap.get(p.source_part)??[],ns=rows.flatMap(r=>r.node_ids);
    check("step.part_nodes."+p.theorem,eq(p.node_ids,ns)&&p.destination===(p.source_part.startsWith("dead")?"deadForest":"fullForest")+(p.phase+1));
    const targetSet=new Set(literals[p.destination].rows.map(key));
    for(const r of rows)for(const id of r.node_ids)for(const eta of [0,1]){
      const e=bySource.get(id+"|"+eta),physical=recordMap.get(e.physical_record_id);
      check("step.saved_implication."+p.theorem+"."+id+"."+eta,!physical.partial_edge.value||!physical.target_guard.value||targetSet.has(key(physical.destination)));
    }
  }
  let completeWindowPaths=0;
  for(const r of roots)for(let bits=0;bits<16;bits++){
    let n=nodeMap.get(r.id),rejected=null;const chosen=[];
    for(let j=0;j<4;j++){const eta=(bits>>j)&1,e=bySource.get(n.id+"|"+eta),p=recordMap.get(e.physical_record_id);chosen.push(e.id);if(!(e.source_guard.value&&p.partial_edge.value&&p.target_guard.value)){rejected=e.id;break;}n=nodeMap.get(e.target_id);}
    const destination=deadSet.has(r.id)?literals.deadAt57:literals.fullAt57;
    const ok=rejected!==null||(n.phase===57&&destination.some(q=>eq(q,n.prefix)));
    check("window.saved_implication."+r.id+"."+bits,ok,{chosen,rejected,node:n?.id});
    if(rejected===null)completeWindowPaths++;
  }
  let contextWitnesses=0;
  for(const w of result.witnesses){
    let n=nodeMap.get(w.root),ok=w.edge_ids.length===20;
    for(const id of w.edge_ids){const e=edgeMap.get(id);ok=ok&&e.source_id===n.id&&e.target_id!==null;if(!ok)break;n=nodeMap.get(e.target_id);}
    const r=roots[w.root];ok=ok&&n.phase===73&&n.id===w.terminal_id&&eq(n.prefix,w.terminal_prefix)&&eq(w.parent_incidence_ids,r.context_ids)&&w.predecessor_root_id===r.predecessor_root_id&&w.source_terminal53_node_id===r.source_terminal53_node_id&&w.sixth_coefficient===r.sixth_coefficient;
    check("witness.saved_path."+w.id,ok);contextWitnesses+=w.parent_incidence_ids.length;
  }
  check("binding.full_witnesses",eq(binding.complete_saved_witnesses,result.witnesses)&&result.witnesses.length===53&&contextWitnesses===531);
  check("binding.remaining73",eq(binding.remaining73,nodes.filter(n=>n.phase===73).map(n=>({node_id:n.id,prefix:n.prefix,root_ids:n.root_ids}))));
  check("literal.empty_dead73_singleton_full73",eq(literals.deadAt73,[])&&eq(literals.fullAt73,[[11]]));
  check("binding.no_evaluation",binding.predicates_evaluated===0&&binding.queries_invoked===0&&binding.native_invocations===0);
  return{schema:"p196-depth6-concrete-independent-saved-dag-comparison-v1",counts:{checks:checks.length,failures:failures.length,source_roots:roots.length,dead:deadIds.length,surviving:liveIds.length,nodes:nodes.length,bits:edges.length,literal_rows:grouped.size,window_implications:roots.length*16,accepted_window_paths:completeWindowPaths,step_parts:binding.step_parts.length,saved_paths:result.witnesses.length,parent_witnesses:contextWitnesses},checks,failures,qualification:"Every predicate outcome is reused verbatim from the saved original. This checker evaluates only identities, literal joins, graph relations and saved-Boolean implications; it does not evaluate any physical or guard predicate."};
}
