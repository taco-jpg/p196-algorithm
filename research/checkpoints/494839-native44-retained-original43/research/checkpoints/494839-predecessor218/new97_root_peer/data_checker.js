function reviewSaved97(input,cache,old162,parent87,oldInput,parentInput,partition) {
  const checks=[], failures=[];
  const ck=(label,pass,detail)=>{checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)failures.push(label);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  ck("saved_results_complete",old162.status==="COMPLETE"&&parent87.status==="COMPLETE");
  ck("exact_saved_counts",old162.nodes.length===3728&&old162.edges.length===7454&&parent87.nodes.length===2207&&parent87.witnesses.length===3511&&parent87.context_table.length===338);
  ck("cache_count",cache.records.length===7454&&cache.record_count===7454&&cache.source_result==="7398f0e7755e93bb0fb54345e3b930c51f8f0b9f");
  const seen=new Set();let cacheMatches=0;
  for(let i=0;i<old162.edges.length;i++){
    const e=old162.edges[i],n=old162.nodes[e.source_id],r=cache.records[i];
    const key=e.phase+"|"+n.prefix.join(",")+"|"+e.eta;
    const expected={id:i,key,phase:e.phase,source_prefix:n.prefix,eta:e.eta,raw:e.raw,destination:e.destination,partial_edge:e.partial_edge,target_guard:e.target_guard,origin:{result:cache.source_result,edge_id:e.id,source_id:e.source_id}};
    const ok=e.id===i&&n.id===e.source_id&&n.phase===e.phase&&!seen.has(key)&&eq(r,expected);
    if(ok)cacheMatches++;else failures.push("cache_record_"+i);
    seen.add(key);
  }
  ck("all_physical_cache_records_exact",cacheMatches===7454,{matched:cacheMatches,expected:7454,unique:seen.size,old_context_or_feasibility_fields_copied:false});
  const match=partition.match(/def retained53 : List \(List Nat\) := (\[\[.*\]\])/);
  ck("literal_source_present",!!match);
  const retained=match?JSON.parse(match[1]):[];
  ck("literal_roots_exact_order",eq(input.roots.map(r=>r.prefix),retained)&&retained.length===97);
  ck("unchanged_left_rows",eq(input.left_rows,oldInput.left_rows)&&eq(input.left_rows,parentInput.left_rows));
  ck("root_context_counts",input.roots.length===97&&input.context_table.length===1029);
  const ids=new Set(),pairs=new Set(),sourceWitnesses=new Set();
  for(let i=0;i<input.roots.length;i++){
    const r=input.roots[i],n=parent87.nodes[r.source_terminal53_node_id];
    ck("root_"+i+"_parent",r.id===i&&n?.id===r.source_terminal53_node_id&&n.phase===53&&eq(n.prefix,r.prefix)&&eq(n.context_ids,r.source_context_ids));
    ck("root_"+i+"_incidence_count",r.context_ids.length===r.source_context_ids.length&&r.context_ids.length>0);
    for(let j=0;j<r.context_ids.length;j++){
      const id=r.context_ids[j],c=input.context_table[id],w=parent87.witnesses[c?.source_witness_index],binding=parent87.context_table[c?.source_context_id];
      const pair=r.source_terminal53_node_id+"|"+r.source_context_ids[j];
      ck("incidence_"+id,c?.id===id&&c.root===i&&c.source_terminal53_node_id===r.source_terminal53_node_id&&c.source_context_id===r.source_context_ids[j]&&eq(c.source_binding,binding)&&w?.context_id===c.source_context_id&&w?.terminal_id===r.source_terminal53_node_id&&eq(w.terminal_prefix,r.prefix)&&eq(w.source_binding,binding)&&!ids.has(id)&&!pairs.has(pair)&&!sourceWitnesses.has(c.source_witness_index));
      ids.add(id);pairs.add(pair);sourceWitnesses.add(c.source_witness_index);
    }
  }
  ck("all_parent_incidences_exact_once",ids.size===1029&&pairs.size===1029&&sourceWitnesses.size===1029&&input.context_table.every((c,i)=>c.id===i&&ids.has(i)));
  ck("boundary_root0_actual_inlet_not_preset",eq(input.roots[0].prefix,[12,10,4,9,9])&&!Object.hasOwn(input.roots[0],"inlet"));
  return {schema:"p196-root-independent97-saved-data-review-v1",status:failures.length?"FAIL":"PASS",checks,failed:failures,counts:{checks:checks.length,cache_record_equalities:cacheMatches,parent_incidences:ids.size,root_rows:input.roots.length},physical_evaluator_calls:0,original_queries:0};
}
