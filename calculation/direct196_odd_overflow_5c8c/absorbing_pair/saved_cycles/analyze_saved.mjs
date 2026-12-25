export function savedCycleAnalysis(seedCases,cachedEntries) {
 const start=Date.now(),cache=new Map(cachedEntries),rejectMemo=new Map();
 function rejection(key){
  if(rejectMemo.has(key))return rejectMemo.get(key);
  const s=JSON.parse(key),rs=[];
  for(const j of [0,1,6,8]){
   const f=s[j],e=s[j+1];
   if(f[0]===0&&f[1]===1&&f[2]===0&&e[1]===1)rs.push("high:"+j);
   if(f[0]===1&&f[1]===0&&f[2]===9&&e[1]===0)rs.push("low:"+j);
  }
  if(s[2][0]===1&&s[2][1]===1&&s[3][1]===1&&s[1][2]<5)rs.push("three_delay");
  if(s[1][2]===0&&s[2][0]===0&&s[2][1]===1&&s[3][0]===1&&s[3][1]===1&&s[4][0]===0&&s[5][0]===1&&s[7][1]===1&&s[6][0]+s[6][2]<5)rs.push("seven_delay");
  rejectMemo.set(key,rs);return rs;
 }
 const out={schema:"p196.saved_cycles_after_dual_and_delay.v1",status:"PARTIAL_SAVED_RELATION_ONLY",
  complete_cached_rows:cache.size,complete_cached_edges:cachedEntries.reduce((n,x)=>n+x[1].length,0),
  original_recorded_edge_cap:20000,new_outgoing_queries:0,source_lemmas_native_accepted:false,cases:[]};
 for(const seed of seedCases){
  const nodes=[],edges=[],ids=new Map(),rejectedSeeds=[];
  function add(state,mask,parent,edge,seedIndex,depth){
   const key=state+"|"+mask;if(ids.has(key))return ids.get(key);
   const id=nodes.length;ids.set(key,id);nodes.push({state,mask,parent,edge,seed_index:seedIndex,first_depth:depth});edges.push([]);return id;
  }
  seed.states.forEach((s,i)=>{if(rejection(s.state).length)rejectedSeeds.push(i);else add(s.state,s.mask,null,null,i,seed.depth);});
  let rejectedEdgeCount=0;
  for(let i=0;i<nodes.length;i++){
   if(i%1000===0&&Date.now()-start>18000)throw Error("bounded saved-only action did not finish");
   const n=nodes[i],es=cache.get(n.state);if(!es)continue;
   for(let j=0;j<es.length;j++){
    const e=es[j];if(rejection(e.to).length){rejectedEdgeCount++;continue;}
    const mask=n.mask|(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
    const to=add(e.to,mask,i,j,n.seed_index,n.first_depth+1);edges[i].push({to,edge:j});
   }
  }
  const active=nodes.map((n,i)=>n.mask===7?i:-1).filter(i=>i>=0),self=[];
  for(const i of active)for(const e of edges[i])if(e.to===i)self.push({from:i,to:i,edge:e.edge,all_zero:cache.get(nodes[i].state)[e.edge].coefficients.every(x=>x===0)});
  let cycle=null;
  if(self.length)cycle=[self.find(e=>e.all_zero)||self[0]];
  const colour=new Map(),pred=new Map(),finish=[];
  if(!cycle)outer:for(const root of active)if(!colour.has(root)){
   const stack=[[root,0]];colour.set(root,1);
   while(stack.length){
    const p=stack.at(-1),u=p[0];
    if(p[1]===edges[u].length){colour.set(u,2);finish.push(u);stack.pop();continue;}
    const e=edges[u][p[1]++],v=e.to;if(nodes[v].mask!==7)throw Error("mask7 decreased");
    if(!colour.has(v)){pred.set(v,{from:u,to:v,edge:e.edge});colour.set(v,1);stack.push([v,0]);}
    else if(colour.get(v)===1){
     const chain=[];let a=u;while(a!==v){const step=pred.get(a);if(!step)throw Error("missing cycle predecessor");chain.push(step);a=step.from;}
     cycle=chain.reverse().concat([{from:u,to:v,edge:e.edge}]);break outer;
    }
   }
  }
  const materialize=e=>({from_state:nodes[e.from].state,to_state:nodes[e.to].state,from_mask:nodes[e.from].mask,to_mask:nodes[e.to].mask,cached_edge_index:e.edge,coefficients:cache.get(nodes[e.from].state)[e.edge].coefficients});
  let witness=null;
  if(cycle){
   let at=cycle[0].from;const path=[];while(nodes[at].parent!==null){const n=nodes[at];path.push({from:n.parent,to:at,edge:n.edge});at=n.parent;}
   witness={seed_index:nodes[at].seed_index,seed:seed.states[nodes[at].seed_index],
    entry_first_depth:nodes[cycle[0].from].first_depth,path_from_seed:path.reverse().map(materialize),cycle:cycle.map(materialize)};
  }
  const unknown=nodes.map((n,i)=>({...n,index:i})).filter(n=>!cache.has(n.state));
  out.cases.push({m:seed.m,b:seed.b,seed_depth:seed.depth,seed_count:seed.states.length,rejected_seed_indices:rejectedSeeds,
   nodes,edges,reachable_nodes:nodes.length,mask7_nodes:active.length,unknown_nodes:unknown.length,unknown_mask7:unknown.filter(n=>n.mask===7).length,
   unknown_records:unknown,rejected_edge_occurrences:rejectedEdgeCount,observed_mask7_cycle:cycle!==null,
   mask7_self_loops:self.length,mask7_zero_self_loops:self.filter(e=>e.all_zero).length,
   complete_acyclic_inspection:!cycle&&finish.length===active.length,reverse_topological_order:!cycle?finish:[],
   cycle_witness:witness});
 }
 out.rejected_states=[...rejectMemo].filter(([,r])=>r.length).map(([state,reasons])=>({state,reasons}));
 out.elapsed_ms=Date.now()-start;return out;
}
