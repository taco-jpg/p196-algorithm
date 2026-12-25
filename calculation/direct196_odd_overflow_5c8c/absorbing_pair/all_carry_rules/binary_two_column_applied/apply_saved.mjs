// Applies one reviewed TWO-column predicate to an immutable saved certificate.
// No transition oracle, trajectory calculation, native action, or network operation.
export function applySavedTwoColumn(certificate, graph, select) {
  const schedule=[1,1,0,0,0,0,1,0,1,0];
  const offsets=[0,1,2,2,2,2,2,3,3,4];
  const minimumRootWidth=47, maximumCut=23;
  const widthsPThroughE=offsets.slice(1).map(x=>minimumRootWidth+x);
  const fail=m=>{throw new Error(m);};
  if(certificate.m!==5||certificate.b!==0||certificate.seed_depth!==12||
     certificate.nodes.length!==certificate.edges.length||
     graph.m!==5||graph.b!==0||graph.nodes.length!==graph.edges.length)
    fail("wrong saved input scope");
  const states=certificate.nodes.map((n,i)=>{
    const s=JSON.parse(n.state);
    if(!Array.isArray(s)||s.length!==10||!Number.isSafeInteger(n.depth)||
       n.depth<0||n.depth>maximumCut) fail("bad node "+i);
    for(const p of s) if(!Array.isArray(p)||p.length!==3||
      p.some(x=>!Number.isSafeInteger(x)||x<0)||p[0]>1||p[1]>1||p[2]>9)
      fail("bad ports "+i);
    return s;
  });
  for(let i=0;i<certificate.nodes.length;i++) for(const e of certificate.edges[i]) {
    if(!Number.isSafeInteger(e.to)||!certificate.nodes[e.to]||
       certificate.nodes[e.to].depth!==certificate.nodes[i].depth+1||
       (certificate.nodes[i].mask|certificate.nodes[e.to].mask)!==certificate.nodes[e.to].mask)
      fail("bad saved edge");
  }
  const inherited=new Set(certificate.nodes.flatMap((n,i)=>
    n.status==="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD"?[i]:[]));
  const direct=[];
  const allMatches=[];
  for(let i=0;i<states.length;i++) if(select.matchesOuterOneOneEtaZero(states[i],schedule)) {
    allMatches.push(i);
    if(inherited.has(i)) continue;
    const n=certificate.nodes[i];
    if(!select.hasTwoPhysicalColumns(n.depth,widthsPThroughE))
      fail("two physical columns not justified");
    direct.push({index:i,state:n.state,mask:n.mask,depth:n.depth,
      parent:n.parent,edge:n.edge,seed_index:n.seed_index,
      kind:"CONDITIONAL_TWO_COLUMN_PHYSICAL_CONTRADICTION",
      rule:"Direct196Overflow.AZeroBinaryTwoColumn.outer_one_one_zero_eta_two_columns_impossible",
      required_columns:2,first_column:n.depth,second_column:n.depth+1,
      same_intermediate_state_array_required:true,
      widths_lower_bound:widthsPThroughE});
  }
  const rejected=new Set([...inherited,...direct.map(r=>r.index)]);
  const backward=[];
  const descending=certificate.nodes.map((n,i)=>i).sort((a,b)=>
    certificate.nodes[b].depth-certificate.nodes[a].depth);
  for(const i of descending) {
    if(rejected.has(i)) continue;
    const n=certificate.nodes[i],es=certificate.edges[i];
    if(n.status!=="EXPANDED_COMPLETE_SAVED_ROW") continue;
    if(es.length&&es.every(e=>rejected.has(e.to))) {
      rejected.add(i);backward.push({index:i,state:n.state,depth:n.depth,
        kind:"COMPLETE_SAVED_ROW_ALL_TARGETS_CONDITIONALLY_REJECTED",
        targets:es.map(e=>e.to),inherits_baseline_guards:true});
    }
  }
  const unknown=certificate.unknown_records.filter(n=>!rejected.has(n.index));
  const grouped=new Map();
  for(const n of unknown.filter(n=>n.mask===7)) {
    const s=states[n.index],key=JSON.stringify(s.slice(2));
    if(!grouped.has(key))grouped.set(key,{tail:s.slice(2),records:[]});
    grouped.get(key).records.push({index:n.index,depth:n.depth,state:n.state,R:s[0],P:s[1]});
  }
  const stateMask=new Set(direct.map(n=>n.state+"|"+n.mask));
  const graphRemoved=graph.nodes.flatMap((n,i)=>
    stateMask.has(n.state+"|"+n.mask)?[i]:[]);
  for(const i of graphRemoved) {
    if(!select.hasTwoPhysicalColumns(graph.nodes[i].first_depth,widthsPThroughE))
      fail("graph occurrence has no two-column guard");
    if(graph.edges[i].length!==0) fail("overlay expected saved unknown leaf");
  }
  const removed=new Set(graphRemoved),reachable=new Set(),queue=[];
  for(let i=0;i<graph.nodes.length;i++) if(graph.nodes[i].parent===null&&!removed.has(i)){
    reachable.add(i);queue.push(i);
  }
  for(let p=0;p<queue.length;p++) for(const e of graph.edges[queue[p]]) {
    if(!removed.has(e.to)&&!reachable.has(e.to)){reachable.add(e.to);queue.push(e.to);}
  }
  const graphUnknown=graph.unknown_records.filter(n=>reachable.has(n.index));
  const rejectedSeeds=certificate.roots.filter(i=>rejected.has(i));
  return {
    status:"CONDITIONAL_SOURCE_ONLY_NATIVE_PENDING",
    physical_scope:{minimum_root_width:minimumRootWidth,maximum_inspected_cut:maximumCut,
      minimum_widths_P_through_E:widthsPThroughE,
      required:"SAME complete admissible rows; original growth schedule; both original Transition/emit chains sharing the identical intermediate state array; first-column binary D; cut+1 below every participating width.",
      not_a_one_column_dead_rule:true},
    all_represented_matches:allMatches,
    inherited_rejected_matches:allMatches.filter(i=>inherited.has(i)),
    direct_rejections:direct,backward_rejections:backward,
    before:{unknown:certificate.unknown_count,unknown_mask7:certificate.unknown_mask7},
    after:{unknown:unknown.length,unknown_mask7:unknown.filter(n=>n.mask===7).length,
      rejected_seeds:rejectedSeeds.length,seed_count:certificate.seed_count,
      complete_seed_family_closed:rejectedSeeds.length===certificate.seed_count},
    graph_overlay:{removed_indices:graphRemoved,
      remaining_reachable_nodes:reachable.size,unknown:graphUnknown.length,
      unknown_mask7:graphUnknown.filter(n=>n.mask===7).length,
      global_unconditional_state_deletion:false},
    remaining_mask7_patterns:[...grouped.values()],
    remaining_unknown_records:unknown,
    original_outgoing_queries:0,native_actions:0
  };
}
