// Saved-data filter only. No transition, inverse, rank, or trajectory query.
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const highHTail=[[1,0,1],[1,1,0],[0,0,0],[0,0,0],[1,0,0],[1,1,4],[1,0,0],[1,1,0],[0,0,0]];
export function matchesHighH(state){
  const s=JSON.parse(state);
  return Array.isArray(s)&&s.length===10&&same(s.slice(1),highHTail);
}
export function applyMerged(graph,previous,remainingGroups){
  if(graph.m!==6||graph.b!==0)throw Error("wrong m6 family");
  const retained=new Set(remainingGroups.flatMap(g=>g.records.map(n=>n.index)));
  const oldAdded=new Set(previous.new_matches.map(n=>n.index));
  const direct=graph.nodes.flatMap((n,index)=>matchesHighH(n.state)?
    [{index,...n,outdegree:graph.edges[index].length}]:[]);
  for(const n of direct){
    if(n.mask!==7||n.first_depth!==20||n.outdegree!==0||!retained.has(n.index)||
       oldAdded.has(n.index)||!graph.unknown_records.some(r=>r.index===n.index))
      throw Error("not an unremoved saved frontier at the declared cut");
  }
  if(!same(direct.map(n=>n.index),[699,709,751,761]))throw Error("unexpected match set");
  if(!same(previous.after,{unknown:214,mask7:14}))throw Error("wrong published baseline");
  const removed=new Set(direct.map(n=>n.index));
  return {status:"CONDITIONAL_SOURCE_APPLICATION_NATIVE_PENDING",before:previous.after,
    after:{unknown:previous.after.unknown-direct.length,mask7:previous.after.mask7-direct.length},
    direct_matches:direct,
    remaining_mask7_groups:remainingGroups.map(g=>({...g,
      records:g.records.filter(n=>!removed.has(n.index))})).filter(g=>g.records.length),
    required_columns:[20,21,22,23],
    required_physical_premises:["same ten complete rows P through D",
      "all nine full successor maps","23 < W(r) for every P..D row",
      "all four final coefficients at20..23 belong to{0,11}",
      "actual starting states match the saved ports and original growth schedule"],
    new_original_queries:0,native_actions:0};
}
export function applyFinite(cert,prior,previous){
  if(cert.m!==6||cert.b!==0)throw Error("wrong finite family");
  const before=new Set(cert.nodes.flatMap((n,i)=>
    n.status==="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD"?[i]:[]));
  for(const batch of[prior.direct_rejections,prior.backward_rejections,
      previous.direct_matches,previous.backward_rejections])
    for(const n of batch)before.add(n.index);
  const after=new Set(before),direct=[];
  for(let index=0;index<cert.nodes.length;index++){
    const n=cert.nodes[index];
    if(!matchesHighH(n.state)||after.has(index))continue;
    if(n.depth!==20||n.mask!==7||n.status!=="UNKNOWN_OUTGOING_BEFORE_REQUIRED_CUT"||
       cert.edges[index].length!==0)throw Error("not an unremoved finite frontier");
    after.add(index);direct.push({index,...n,
      reason:"m6_high_H_four_original_columns",required_columns:[20,21,22,23]});
  }
  if(!same(direct.map(n=>n.index),[1064,1076,1120,1132]))throw Error("unexpected finite matches");
  const backward=[],order=cert.nodes.map((_,i)=>i).sort((a,b)=>
    cert.nodes[b].depth-cert.nodes[a].depth);
  for(const index of order){
    if(after.has(index)||cert.nodes[index].status!=="EXPANDED_COMPLETE_SAVED_ROW")continue;
    const es=cert.edges[index];
    if(es.some(e=>!cert.nodes[e.to]||cert.nodes[e.to].depth!==cert.nodes[index].depth+1))
      throw Error("invalid original edge identity");
    if(es.length>0&&es.every(e=>after.has(e.to))){
      after.add(index);backward.push({index,...cert.nodes[index],targets:es.map(e=>e.to)});
    }
  }
  function count(ids){
    const u=cert.nodes.filter((n,i)=>!ids.has(i)&&n.status==="UNKNOWN_OUTGOING_BEFORE_REQUIRED_CUT");
    const b=cert.nodes.filter((n,i)=>!ids.has(i)&&n.status==="SURVIVES_REQUIRED_PHYSICAL_CUT");
    return {unknown:u.length,unknown_mask7:u.filter(n=>n.mask===7).length,
      boundary:b.length,boundary_mask7:b.filter(n=>n.mask===7).length,
      rejected_seeds:cert.roots.filter(i=>ids.has(i)).length,seed_count:cert.seed_count};
  }
  const result={status:"CONDITIONAL_SOURCE_APPLICATION_NATIVE_PENDING",
    before:count(before),after:count(after),direct_matches:direct,backward_rejections:backward,
    new_original_queries:0,native_actions:0};
  if(!same(result.before,previous.after))throw Error("wrong finite cumulative baseline");
  return result;
}
