// Source-only overlay on the exact preceding eta0 saved-record update.
// Inputs are the immutable baseline certificate/graph and applySavedTwoColumn result.
export function applyComplementarySaved(certificate,graph,prior,selector,m6graph) {
  const schedule=[1,1,0,0,0,0,1,0,1,0], widths=[48,49,49,49,49,49,50,50,51];
  if(prior.after.unknown!==835||prior.after.unknown_mask7!==19)
    throw new Error("wrong predecessor overlay");
  const matches=prior.remaining_unknown_records.filter(n=>
    selector.matchesComplementaryEtaOne(JSON.parse(n.state),schedule));
  for(const n of matches) if(!selector.physicalGuard(n.depth,widths))
    throw new Error("missing SAME-row two-column width guard");
  const all=certificate.nodes.flatMap((n,i)=>
    selector.matchesComplementaryEtaOne(JSON.parse(n.state),schedule)?[i]:[]);
  const previous=new Set([
    ...certificate.nodes.flatMap((n,i)=>n.status==="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD"?[i]:[]),
    ...prior.direct_rejections.map(n=>n.index),...prior.backward_rejections.map(n=>n.index)]);
  const rejected=new Set([...previous,...matches.map(n=>n.index)]);
  const backward=[];
  const order=certificate.nodes.map((n,i)=>i).sort((a,b)=>certificate.nodes[b].depth-certificate.nodes[a].depth);
  for(const i of order) {
    const n=certificate.nodes[i],es=certificate.edges[i];
    if(rejected.has(i)||n.status!=="EXPANDED_COMPLETE_SAVED_ROW")continue;
    if(es.length&&es.every(e=>rejected.has(e.to))) {
      rejected.add(i);backward.push({index:i,state:n.state,depth:n.depth,
        kind:"COMPLETE_SAVED_ROW_ALL_TARGETS_CONDITIONALLY_REJECTED",targets:es.map(e=>e.to)});
    }
  }
  const remaining=prior.remaining_unknown_records.filter(n=>!rejected.has(n.index));
  const groups=new Map();
  for(const n of remaining.filter(n=>n.mask===7)) {
    const s=JSON.parse(n.state),key=JSON.stringify(s.slice(2));
    if(!groups.has(key))groups.set(key,{tail:s.slice(2),records:[]});
    groups.get(key).records.push({index:n.index,depth:n.depth,state:n.state,R:s[0],P:s[1]});
  }
  const removeKeys=new Set([...prior.direct_rejections,...matches].map(n=>n.state+"|"+n.mask));
  const graphRemoved=graph.nodes.flatMap((n,i)=>removeKeys.has(n.state+"|"+n.mask)?[i]:[]);
  const removed=new Set(graphRemoved),visited=new Set(),queue=[];
  for(let i=0;i<graph.nodes.length;i++)if(graph.nodes[i].parent===null&&!removed.has(i)){
    visited.add(i);queue.push(i);
  }
  for(let p=0;p<queue.length;p++)for(const e of graph.edges[queue[p]])
    if(!removed.has(e.to)&&!visited.has(e.to)){visited.add(e.to);queue.push(e.to);}
  const unknown=graph.unknown_records.filter(n=>visited.has(n.index));
  const m6matches=m6graph.nodes.flatMap((n,i)=>
    selector.matchesComplementaryEtaOne(JSON.parse(n.state),schedule)?[i]:[]);
  return {
    status:"CONDITIONAL_SOURCE_ONLY_NATIVE_PENDING",
    all_represented_matches:all,
    inherited_rejected_matches:all.filter(i=>previous.has(i)),
    direct_rejections:matches.map(n=>({...n,kind:"CONDITIONAL_TWO_COLUMN_PHYSICAL_CONTRADICTION",
      rule:"Direct196Overflow.AZeroComplementaryTwoColumn.complementary_eta_one_two_columns_impossible",
      first_column:n.depth,second_column:n.depth+1,
      first_rows:"P,L,K,J,I,H,G,F,E",second_rows:"P,L,K",
      same_intermediate_state_array_required:true,widths_lower_bound:widths})),
    backward_rejections:backward,
    physical_scope:{minimum_root_width:47,maximum_inspected_cut:23,
      required:"First column on all SAME P..E rows, second on SAME P/L/K; original Transition/emit equations use exactly the same t states; first D binary only.",
      second_binary_condition:false,not_a_one_column_dead_rule:true},
    before:prior.after,
    after:{unknown:remaining.length,unknown_mask7:remaining.filter(n=>n.mask===7).length,
      rejected_seeds:certificate.roots.filter(i=>rejected.has(i)).length,
      seed_count:certificate.seed_count,
      complete_seed_family_closed:certificate.roots.every(i=>rejected.has(i))},
    graph_overlay:{cumulative_removed_indices:graphRemoved,
      remaining_reachable_nodes:visited.size,unknown:unknown.length,
      unknown_mask7:unknown.filter(n=>n.mask===7).length,
      global_unconditional_state_deletion:false},
    m6_existing_graph:{nodes:m6graph.nodes.length,matches:m6matches},
    remaining_mask7_patterns:[...groups.values()],remaining_unknown_records:remaining,
    original_outgoing_queries:0,native_actions:0
  };
}
