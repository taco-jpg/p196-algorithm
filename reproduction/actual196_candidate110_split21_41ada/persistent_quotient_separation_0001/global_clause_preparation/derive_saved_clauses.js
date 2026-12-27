function deriveSavedQuotientSeparationClauses(analysis,data,corpus,explicitPhysicalTuples){
 const pk=p=>JSON.stringify(p),edgeKey=e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center]);
 const children=Array.from({length:corpus.nodes.length},()=>({}));for(let i=1;i<corpus.nodes.length;i++){const n=corpus.nodes[i];children[n.parent][n.symbol]=i;}
 function nodeFor(p){let n=0;for(const q of p){if(children[n][q]===undefined)return null;n=children[n][q];}return n;}
 const paths=[];for(let i=0;i<analysis.relation.parent.length;i++){const p=analysis.relation.parent[i];paths.push(p<0?[]:paths[p].concat(data.edges[analysis.relation.parentEdge[i]]));}
 function concrete(e){const p=paths[e.productIndex],t=data.terminalRows[e.terminalIndex];return{input:{pairs:p.map(x=>x.input),center:t.center},output:{pairs:p.map(x=>x.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter},product_index:e.productIndex,terminal_index:e.terminalIndex,from:e.from,to:e.to};}
 const forcedIndex=new Map(analysis.relation.forced.map((s,i)=>[s,i])),physicalKnown=new Set(explicitPhysicalTuples.map(t=>JSON.stringify(t))),seen=new Map(),clauses=[];
 for(const [slot,bad]of analysis.relation.forbidden){
  if(!forcedIndex.has(slot))continue;let i=forcedIndex.get(slot),chain=[];
  while(analysis.relation.forceParent[i]!==-1){chain.push(concrete(analysis.relation.implications[analysis.relation.forceEdge[i]]));i=analysis.relation.forceParent[i];}chain.reverse();
  const links=[];let current={pairs:[7],center:18};
  for(const e of chain){if(current.center!==e.input.center)throw Error("Forced-chain terminal slot changed across a state equality");links.push({left:current.pairs,right:e.input.pairs,center:current.center});current=e.output;}
  if(current.center!==bad.center)throw Error("Bad endpoint terminal slot mismatch");links.push({left:current.pairs,right:bad.pairs,center:current.center});
  const pairs=new Map();for(const l of links){if(pk(l.left)===pk(l.right))continue;const normalized=[l.left,l.right].sort((a,b)=>pk(a).localeCompare(pk(b))),k=JSON.stringify(normalized);if(!pairs.has(k))pairs.set(k,{...l,left_node:nodeFor(l.left),right_node:nodeFor(l.right)});}
  const list=[...pairs.values()],clauseKey=[...pairs.keys()].sort().join("|");if(seen.has(clauseKey)){seen.get(clauseKey).other_forbidden_slots.push(slot);continue;}
  const row={id:clauses.length,forbidden_slot:slot,bad_word:{pairs:bad.pairs,center:bad.center},physical_chain:chain,all_alias_links:links,necessary_disequality_disjunction:list,all_prefix_nodes_available:list.every(x=>x.left_node!==null&&x.right_node!==null),one_hop:chain.length===1,new_explicit_physical_rows:chain.filter(e=>!physicalKnown.has(edgeKey(e))).map(edgeKey),other_forbidden_slots:[],scope:"Closed, Safe and exact seed acceptance imply at least one listed prefix-state disequality. No individual disequality or intermediate word positivity is asserted unconditionally."};seen.set(clauseKey,row);clauses.push(row);
 }
 const empty=clauses.filter(x=>!x.necessary_disequality_disjunction.length);if(empty.length)throw Error("Concrete seed-to-Bad chain found; immediate independent review required");
 return{schema:"saved-global-quotient-separation-clauses-v1",clauses,counts:{forced_forbidden_slots:analysis.relation.forbidden.filter(([s])=>forcedIndex.has(s)).length,unique_clauses:clauses.length,fully_bound_clauses:clauses.filter(x=>x.all_prefix_nodes_available).length,one_hop_clauses:clauses.filter(x=>x.one_hop).length,fully_bound_one_hop_clauses:clauses.filter(x=>x.one_hop&&x.all_prefix_nodes_available).length,maximum_physical_chain:Math.max(0,...clauses.map(x=>x.physical_chain.length)),candidate_words_promoted_to_positive:0},physical_evaluations:0,old_product_replays:0,Lean_status:"DERIVED_DATA_UNCOMPILED",p196:"UNRESOLVED"};
}
