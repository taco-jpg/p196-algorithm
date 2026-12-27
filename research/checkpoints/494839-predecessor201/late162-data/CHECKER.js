function reviewLate162SavedData(H, original, input, prior, execution, consumed, activation, summary, sourcePeer) {
  let count=0; const failed=[], structural=[], nodeRows=[], edgeRows=[], rootRows=[], witnessRows=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(label,ok,detail=null)=>{count++; if(!ok)failed.push({label,detail}); return !!ok;};
  const nat=n=>Number.isSafeInteger(n)&&n>=0;
  const sortedUnique=a=>Array.isArray(a)&&a.every((v,i)=>nat(v)&&(i===0||a[i-1]<v));
  const row=a=>Array.isArray(a)&&a.every(v=>nat(v)&&v<19);
  const key=a=>a.join(",");
  const expectedCounts={physical_nodes:3728,bit_obligations_attempted:7454,bit_obligations_completed:7454,carried_edges:5631,terminal_nodes:1,surviving_roots:1,dead_roots:161,terminal_context_witnesses:9};
  ck("original.complete",original.status==="COMPLETE");
  ck("original.schema",original.schema==="p196-late-residual162-phase53-through69-result-v1");
  ck("scope.bounds",original.scope.source_phase===53&&original.scope.terminal_phase===69);
  ck("scope.roots_contexts",original.scope.roots===162&&original.scope.linked_contexts===716);
  ck("scope.both_bits",eq(original.scope.inlets,[0,1]));
  ck("scope.limits",eq(original.scope.limits,input.limits));
  ck("counts.exact",eq(original.counts,expectedCounts));
  ck("progress.complete",original.progress.last_complete_phase===69&&original.progress.failure===null&&eq(original.progress.pending_layer,[]));
  ck("execution.complete",execution.status==="COMPLETE"&&execution.adopted_as_complete===true&&execution.original_result_status==="COMPLETE");
  ck("execution.one_call_no_retry",execution.evaluator_calls===1&&execution.retries===0&&execution.retry_permitted===false&&execution.old_query_calls===0&&execution.native_calls===0);
  ck("execution.errors_absent",execution.execution_error===null&&execution.result_hash_error===null&&execution.finalization_failure===null);
  ck("execution.counts_progress",eq(execution.counts,original.counts)&&eq(execution.progress,original.progress));
  ck("execution.call_limit",execution.observed_call_ms===808&&execution.observed_call_ms<=execution.control_limits.wall_ms&&execution.evaluator_ms===807);
  ck("execution.rss_qualification",execution.RSS==="NOT_OBSERVED_NO_HOST_PROCESS");
  ck("activation.once",activation.ready===true&&activation.authorized_evaluator_calls===1&&activation.old_query_calls===0&&activation.native_calls===0);
  ck("activation.attempt",activation.attempt===consumed.attempt&&activation.attempt==="late-residual162-phase53-through69-execution01");
  ck("consumed.one_call",consumed.planned_evaluator_calls===1&&consumed.retries===0);
  ck("consumed.original_history",consumed.original_4238==="CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED");
  for(const f of ["input","evaluator","boundary","preparation"]) {
    ck("receipt.identity."+f,eq(execution[f],consumed[f])&&eq(execution[f],activation[f]));
  }
  ck("receipt.source_peer",eq(execution.review,consumed.review)&&eq(execution.review,activation.independent_review)&&eq(execution.review,sourcePeer));
  ck("summary.result_counts",eq(summary.counts,original.counts)&&eq(summary.result,execution.result));
  ck("input.contexts_exact",eq(original.context_table,input.context_table));
  ck("input.provenance_exact",eq(original.provenance,input.provenance));
  ck("array_sizes",original.nodes.length===3728&&original.edges.length===7454&&original.root_summaries.length===162&&original.witnesses.length===9&&original.layers.length===17);
  ck("prior.complete",prior.status==="COMPLETE"&&prior.scope.source_phase===45&&prior.scope.terminal_phase===53);
  const ctx=original.context_table, byCtxRoot=new Map(), oldWitnessUsed=new Set();
  for(let i=0;i<ctx.length;i++) {
    const c=ctx[i], w=prior.witnesses[c.original_witness_index], n=prior.nodes[c.source_node_id];
    ck("context.id."+i,c.id===i&&c.phase===53&&c.code===1&&nat(c.root)&&c.root<162);
    ck("context.source."+i,c.source_data===original.provenance.source_data.git_blob&&n?.phase===53&&eq(c.prefix,n.prefix));
    ck("context.old_incidence."+i,!!w&&w.context_id===c.original_context_id&&w.root===c.original_root&&w.query_index===c.original_query_index&&w.terminal_id===c.source_node_id&&eq(w.terminal_prefix,c.prefix));
    ck("context.old_member."+i,!!n&&n.context_ids.includes(c.original_context_id));
    ck("context.unique_old_witness."+i,!oldWitnessUsed.has(c.original_witness_index));
    oldWitnessUsed.add(c.original_witness_index);
    if(!byCtxRoot.has(c.root))byCtxRoot.set(c.root,[]);byCtxRoot.get(c.root).push(i);
  }
  ck("contexts.all_prior_terminal_incidents",oldWitnessUsed.size===716&&prior.witnesses.length===716);
  ck("input.all_prior_terminal_nodes",eq(input.roots.map(r=>r.source_node_id).slice().sort((a,b)=>a-b),prior.layers.find(l=>l.phase===53).node_ids.slice().sort((a,b)=>a-b)));
  const nodes=original.nodes, edges=original.edges, layerMembership=new Set(), phaseKeys=new Map();
  const incoming=nodes.map(()=>new Set()), pairIds=nodes.map(()=>[]), terminalIds=[], contextTerminals=ctx.map(()=>[]), contextLast=ctx.map(()=>53);
  const depth=s=>13-Math.floor((s-21)/4);
  for(let li=0;li<original.layers.length;li++) {
    const l=original.layers[li];ck("layer.phase."+li,l.phase===53+li);
    ck("layer.ids."+li,sortedUnique(l.node_ids));
    for(const id of l.node_ids){ck("layer.node."+id,!!nodes[id]&&nodes[id].phase===l.phase&&!layerMembership.has(id));layerMembership.add(id);}
  }
  ck("layers.complete_partition",layerMembership.size===nodes.length);
  for(let i=0;i<nodes.length;i++){
    const n=nodes[i];
    ck("node.identity."+i,n.id===i&&nat(n.phase)&&n.phase>=53&&n.phase<=69);
    ck("node.literal."+i,row(n.prefix)&&n.prefix.length===depth(n.phase));
    ck("node.contexts."+i,sortedUnique(n.context_ids)&&n.context_ids.length>0&&n.context_ids.every(c=>c<ctx.length));
    if(!phaseKeys.has(n.phase))phaseKeys.set(n.phase,new Set());
    ck("node.physical_dedup."+i,!phaseKeys.get(n.phase).has(key(n.prefix)));phaseKeys.get(n.phase).add(key(n.prefix));
    if(n.phase===53){const r=input.roots[i];ck("node.initial."+i,!!r&&r.id===i&&eq(n.prefix,r.prefix)&&eq(n.context_ids,r.context_ids));}
    for(const c of n.context_ids){contextLast[c]=Math.max(contextLast[c],n.phase);if(n.phase===69)contextTerminals[c].push(i);}
    if(n.phase===69)terminalIds.push(i);
    nodeRows.push([i,n.phase,n.prefix,n.context_ids.length]);
  }
  let carried=0, physicalFalse=0, headFalse=0;
  const flagNames=["phase_lt240","source_nonempty","source_bound","target_bound","inward_bound","high_exit_equal","moving_head","destination_equal"];
  for(let i=0;i<edges.length;i++){
    const e=edges[i], n=nodes[e.source_id], accepted=e.partial_edge.value&&e.target_guard.value;
    ck("edge.identity."+i,e.id===i&&!!n&&n.phase===e.phase&&e.phase>=53&&e.phase<69&&(e.eta===0||e.eta===1));
    ck("edge.recorded_flags."+i,eq(Object.keys(e.partial_edge.checks),flagNames)&&flagNames.every(f=>typeof e.partial_edge.checks[f]==="boolean")&&typeof e.partial_edge.value==="boolean"&&e.partial_edge.value===flagNames.every(f=>e.partial_edge.checks[f]));
    ck("edge.recorded_guard_shape."+i,typeof e.target_guard.value==="boolean"&&row(e.target_guard.domain)&&e.target_guard.domain.length>0&&nat(e.target_guard.head));
    ck("edge.stored_outputs_shape."+i,row(e.raw)&&e.raw.length===n.prefix.length&&row(e.destination)&&e.destination.length===depth(e.phase+1));
    ck("edge.source_contexts."+i,eq(e.source_context_ids,n.context_ids));
    ck("edge.complete_label."+i,(e.target_id!==null)===accepted);
    ck("edge.carry_contexts."+i,eq(e.carried_context_ids,accepted?n.context_ids:[]));
    pairIds[e.source_id].push([e.eta,i]);
    if(!e.partial_edge.value)physicalFalse++;
    if(!e.target_guard.value)headFalse++;
    if(accepted){
      carried++; const t=nodes[e.target_id];
      ck("edge.target."+i,!!t&&t.phase===e.phase+1&&eq(t.prefix,e.destination));
      for(const c of e.carried_context_ids)incoming[e.target_id].add(c);
    }else ck("edge.rejected_target."+i,e.target_id===null&&e.carried_context_ids.length===0);
    edgeRows.push([i,e.phase,e.source_id,e.eta,e.target_id,e.partial_edge.value,e.target_guard.value,e.source_context_ids.length,e.carried_context_ids.length]);
  }
  for(const n of nodes){
    ck("node.both_bits."+n.id,n.phase===69?pairIds[n.id].length===0:eq(pairIds[n.id].map(p=>p[0]).sort(),[0,1]));
    if(n.phase>53)ck("node.exact_incoming_union."+n.id,eq([...incoming[n.id]].sort((a,b)=>a-b),n.context_ids));
    nodeRows[n.id].push(pairIds[n.id]);
  }
  ck("edges.complete_counts",carried===5631&&physicalFalse===0&&headFalse===1823&&edges.length===2*(nodes.length-terminalIds.length));
  const live=[],dead=[],lastDead={},expectedTermPairs=new Set();
  for(let i=0;i<input.roots.length;i++){
    const r=input.roots[i],s=original.root_summaries[i],cs=byCtxRoot.get(i)||[];
    const ts=[...new Set(cs.flatMap(c=>contextTerminals[c]))].sort((a,b)=>a-b);
    const last=Math.max(53,...cs.map(c=>contextLast[c]));
    ck("root.input."+i,r.id===i&&eq(r.context_ids,cs)&&sortedUnique(cs)&&cs.length>0);
    ck("root.literal."+i,eq(r.prefix,nodes[i].prefix)&&eq(r.prefix,prior.nodes[r.source_node_id].prefix));
    ck("root.summary."+i,s.root===i&&s.source_node_id===r.source_node_id&&eq(s.prefix,r.prefix)&&eq(s.context_ids,cs)&&eq(s.terminal_ids,ts)&&s.last_reachable_phase===last);
    ck("root.status."+i,s.status===(ts.length?"SURVIVES_THROUGH69":"DEAD_BY69"));
    (ts.length?live:dead).push(i);if(!ts.length)lastDead[last]=(lastDead[last]||0)+1;
    rootRows.push({root:i,original_node:r.source_node_id,prefix:r.prefix,context_ids:cs,terminal_ids:ts,last_reachable_phase:last,status:s.status});
  }
  for(const id of terminalIds)for(const c of nodes[id].context_ids)expectedTermPairs.add(c+"/"+id);
  const seenWitness=new Set();
  for(let wi=0;wi<original.witnesses.length;wi++){
    const w=original.witnesses[wi],c=ctx[w.context_id],pair=w.context_id+"/"+w.terminal_id;
    ck("witness.origin."+wi,!!c&&["root","code","source_node_id","original_context_id","original_root","original_query_index","original_witness_index","source_data"].every(f=>w[f]===c[f]));
    ck("witness.pair."+wi,expectedTermPairs.has(pair)&&!seenWitness.has(pair));seenWitness.add(pair);
    ck("witness.length."+wi,Array.isArray(w.edge_ids)&&w.edge_ids.length===16);
    let node=c.root;const path=[];
    for(let j=0;j<w.edge_ids.length;j++){
      const e=edges[w.edge_ids[j]];
      ck("witness.link."+wi+"/"+j,!!e&&e.source_id===node&&e.phase===53+j&&e.target_id!==null&&e.carried_context_ids.includes(w.context_id));
      path.push([e.id,e.source_id,e.eta,e.target_id]);node=e.target_id;
    }
    ck("witness.terminal."+wi,node===w.terminal_id&&nodes[node].phase===69&&eq(nodes[node].prefix,w.terminal_prefix));
    witnessRows.push({index:wi,context_id:w.context_id,root:w.root,old_root:w.original_root,old_witness:w.original_witness_index,terminal_id:w.terminal_id,path});
  }
  ck("witness.all_terminal_context_pairs",seenWitness.size===expectedTermPairs.size&&seenWitness.size===9);
  ck("projection.late_singleton",eq(live,[118])&&dead.length===161&&eq(input.roots[118].prefix,[12,14,12,6,9]));
  ck("projection.terminal_singleton",eq(terminalIds,[3727])&&eq(nodes[3727].prefix,[12]));
  ck("projection.last_dead",eq(lastDead,summary.last_reachable_dead_counts));
  const oldLiveRoots=[...new Set(nodes[3727].context_ids.map(c=>ctx[c].original_root))].sort((a,b)=>a-b);
  ck("projection.prior_nine",eq(oldLiveRoots,[0,1,3,4,9,11,13,23,24]));
  const oldDead=prior.root_summaries.filter(r=>r.status==="DEAD_BY53").map(r=>r.root);
  const oldSurvived=prior.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH53").map(r=>r.root);
  const furtherDead=oldSurvived.filter(r=>!oldLiveRoots.includes(r));
  ck("projection.old_partition",oldDead.length===49&&oldSurvived.length===38&&furtherDead.length===29&&oldLiveRoots.length===9);
  ck("summary.live_exact",eq(summary.live,original.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH69")));
  ck("summary.layers_exact",eq(summary.layers,original.layers.map(l=>({phase:l.phase,nodes:l.node_ids.length}))));
  const oldRefinement=prior.root_summaries.map(r=>({root:r.root,prefix:r.prefix,old_status:r.status,old_terminal_ids:r.terminal_ids,retained_by_new_terminal:oldLiveRoots.includes(r.root),new_terminal_context_ids:nodes[3727].context_ids.filter(c=>ctx[c].original_root===r.root)}));
  structural.push({source_peer:sourcePeer,physical_predicate_evaluations:0,head_guard_evaluations:0,temporal_searches:0,original_trajectory_replays:0,raw_arithmetic_recomputed:false,recorded_boolean_consistency_only:true});
  return {schema:"p196-late162-independent-saved-data-comparison-v1",status:failed.length?"BLOCKED":"ALL_SAVED_DATA_CHECKS_PASS_NATIVE_PENDING",count,failed,original_counts:original.counts,execution_qualification:{adopted_as_complete:execution.adopted_as_complete,observed_call_ms:execution.observed_call_ms,RSS:execution.RSS,hash_ms:execution.result_hash_ms},structural,node_rows:nodeRows,edge_rows:edgeRows,root_rows:rootRows,witness_rows:witnessRows,late_projection:{live_roots:live,dead_roots:dead,live_prefix:input.roots[118].prefix,terminal_prefix:nodes[3727].prefix,last_dead:lastDead},prior87_projection:{old_dead_roots:oldDead,old_surviving_roots:oldSurvived,further_dead_roots:furtherDead,retained_roots:oldLiveRoots,rows:oldRefinement},limitations:["Recorded physical/guard outcomes are not reevaluated in this audit; exact inherited source ports and forthcoming finite Lean obligations are the arithmetic basis.","No actual cap witness or exclusion beyond the explicitly recorded finite necessary condition is asserted.","Native verification and all source-dependency qualifications remain pending."]};
}