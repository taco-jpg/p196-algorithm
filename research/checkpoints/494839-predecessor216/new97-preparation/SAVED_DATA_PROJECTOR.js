function prepareLate97SavedInputs(retainedSource, parentRaw, priorRaw, priorInputText, parentInputText) {
  "use strict";
  const checks=[];
  const ck=(v,label,detail)=>{checks.push({label,pass:v===true,detail:detail??null});if(v!==true)throw new Error(label);};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const match=/def retained53\s*:\s*List\s*\(List Nat\)\s*:=\s*(\[[\s\S]*?\])\s*\n\s*theorem/.exec(retainedSource);
  ck(match!==null,"EXACT_RETAINED53_LITERAL_BLOCK");
  const rootsLiteral=JSON.parse(match[1]),parent=JSON.parse(parentRaw),prior=JSON.parse(priorRaw);
  const priorInput=JSON.parse(priorInputText),parentInput=JSON.parse(parentInputText);
  ck(rootsLiteral.length===97 && rootsLiteral.every(q=>q.length===5&&q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"FIXED97_FIVE_PREFIXES");
  ck(new Set(rootsLiteral.map(q=>q.join(","))).size===97,"ROOT_LITERAL_UNIQUENESS");
  ck(parent.status==="COMPLETE" && parent.scope.source_phase===45 && parent.scope.terminal_phase===53 &&
    parent.counts.terminal_nodes===214 && parent.witnesses.length===3511,"EXACT_PARENT_SCOPE");
  ck(prior.status==="COMPLETE" && prior.scope.source_phase===53 && prior.scope.terminal_phase===69 &&
    prior.nodes.length===3728 && prior.edges.length===7454,"EXACT_PRIOR_SCOPE");
  ck(equal(priorInput.left_rows,parentInput.left_rows),"SAME_EXACT_LEFT_ROWS");
  const terminalNodes=parent.nodes.filter(n=>n.phase===53);
  const byPrefix=new Map(terminalNodes.map(n=>[n.prefix.join(","),n]));
  ck(byPrefix.size===214,"UNIQUE_PARENT_TERMINAL_PREFIXES");
  const witnessByPair=new Map();
  parent.witnesses.forEach((w,i)=>{
    const key=w.terminal_id+"|"+w.context_id;
    ck(!witnessByPair.has(key),"UNIQUE_PARENT_WITNESS_PAIR",{index:i,key});
    witnessByPair.set(key,{value:w,index:i});
  });
  const context_table=[],roots=[];
  rootsLiteral.forEach((prefix,id)=>{
    const node=byPrefix.get(prefix.join(","));
    ck(!!node && equal(node.prefix,prefix),"ROOT_EXACT_SAVED_TERMINAL",{root:id});
    ck(node.context_ids.length>0 && new Set(node.context_ids).size===node.context_ids.length,
      "ROOT_PARENT_CONTEXTS_UNIQUE",{root:id,node:node.id});
    const context_ids=[];
    for(const originalContextId of node.context_ids){
      const binding=parent.context_table[originalContextId];
      const found=witnessByPair.get(node.id+"|"+originalContextId);
      ck(!!binding && binding.id===originalContextId && !!found &&
        found.value.root===binding.root && equal(found.value.terminal_prefix,prefix) &&
        found.value.edge_ids.length===8,"EXACT_PARENT_INCIDENCE",{root:id,originalContextId});
      const c={id:context_table.length,root:id,source_terminal53_node_id:node.id,
        source_context_id:originalContextId,source_witness_index:found.index,
        source_binding:binding};
      context_ids.push(c.id);context_table.push(c);
    }
    roots.push({id,source_terminal53_node_id:node.id,prefix:prefix.slice(),context_ids,
      source_context_ids:node.context_ids.slice()});
  });
  const cacheRecords=[],cacheKeys=new Set();
  prior.edges.forEach((edge,index)=>{
    const src=prior.nodes[edge.source_id];
    ck(edge.id===index && !!src && src.id===edge.source_id && src.phase===edge.phase &&
      53<=edge.phase && edge.phase<=68 && (edge.eta===0||edge.eta===1),"OLD_CACHE_SOURCE_IDENTITY",{index});
    const key=edge.phase+"|"+src.prefix.join(",")+"|"+edge.eta;
    ck(!cacheKeys.has(key),"OLD_CACHE_KEY_UNIQUE",{index,key});cacheKeys.add(key);
    ck(Array.isArray(edge.raw)&&Array.isArray(edge.destination) &&
      typeof edge.partial_edge?.value==="boolean" && typeof edge.target_guard?.value==="boolean",
      "OLD_CACHE_COMPLETE_PAYLOAD",{index});
    if(edge.target_id!==null){
      const dst=prior.nodes[edge.target_id];
      ck(!!dst&&dst.phase===edge.phase+1&&equal(dst.prefix,edge.destination),
        "OLD_CACHE_RETAINED_DESTINATION_JOIN",{index});
    }
    cacheRecords.push({id:index,key,phase:edge.phase,source_prefix:src.prefix.slice(),eta:edge.eta,
      raw:edge.raw,destination:edge.destination,partial_edge:edge.partial_edge,
      target_guard:edge.target_guard,
      origin:{result:"7398f0e7755e93bb0fb54345e3b930c51f8f0b9f",edge_id:edge.id,source_id:src.id}});
  });
  const cache={schema:"p196-late97-old162-physical-cache-v1",source_result:"7398f0e7755e93bb0fb54345e3b930c51f8f0b9f",
    records:cacheRecords,record_count:cacheRecords.length,
    qualification:"Exact saved physical and head-guard fields only. No old root status, context propagation, temporal-history guard, witness choice or feasibility label is imported."};
  const input={schema:"p196-late97-phase53-through69-input-v1",source_phase:53,terminal_phase:69,
    roots,context_table,left_rows:priorInput.left_rows,
    limits:{wall_ms:45000,max_nodes:30000,max_bit_obligations:60000,max_physical_records:60000,
      max_group_witnesses:97,max_context_witnesses:context_table.length,max_output_bytes:134217728,
      max_prior_records:7454},
    provenance:{source_result:"2873f4afeeb4c9e64e2f8bcabc68dc577f2a6680",
      source_transport:"799fb5c1a6590afbba7fe778f5eb0827cea95d65",
      retained53_source:"696e623845cd48e605097f8059f4318c9270434a",
      actual_carry_guards:"54a0d2fcde031876937696a7524349d4eb8a1d3b",
      carry_guard_peer:"d547db13a43fd4fec1c5f4361f8b3d188cab391d",
      late_transport:"38c226ac2c25589206660c9cc8fd6ff851f64afc",
      prior_result:"7398f0e7755e93bb0fb54345e3b930c51f8f0b9f",
      prior_transport:"02db4bec32167e96845bc9be11cbb45bbc46b44a"},
    qualification:{entry:"All97 exact retained phase53 literals, with every saved parent terminal/context incidence.",
      history:"At53 derive (z,u) from q53 and its own depth5 inlet. Keep it through source56; apply source histories55/56 before the moving crop to57. Forget history only at57.",
      grouping:"A root group consists of its full immutable parent-context list. All new transitions depend on physical prefix and early history, never on a chosen old parent path.",
      old_queries:"No old query or physical predicate evaluation in this projection.",
      new_query:"NOT_INVOKED",native:"NOT_INVOKED"}};
  return {input,cache,comparison:{schema:"p196-late97-saved-input-cache-comparison-v1",
    checks,counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,
      roots:roots.length,linked_parent_contexts:context_table.length,cache_records:cacheRecords.length},
    invocation_counts:{physical_predicate:0,new_query:0,old_query:0,native:0}}};
}