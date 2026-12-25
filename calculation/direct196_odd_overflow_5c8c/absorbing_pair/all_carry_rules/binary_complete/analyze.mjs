function binaryDoubleOneZeroReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),eq=(s,a,b)=>s[0]===a&&s[1]===b;
 return eq(l,1,0)&&eq(k,1,0)&&eq(j,0,0)&&eq(i,1,0)&&eq(h,0,0)&&h[2]===9&&
 eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0)
 ?["binary_double_one_zero_impossible"]:[];
}
function binaryFurtherReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),eq=(s,a,b)=>s[0]===a&&s[1]===b,out=[];
 const tail=eq(h,0,0)&&h[2]===9&&eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0);
 if(!tail)return out;
 if(eq(l,0,1)&&eq(k,0,1)&&eq(j,1,0)&&eq(i,0,0)&&eq(p,1,0)&&p[2]===9&&r[2]>5)
  out.push("binary_fifteen_R_delay_upper");
 if(eq(l,0,0)&&eq(k,0,1)&&eq(j,1,1)&&eq(i,1,0)&&eq(p,1,1)&&r[2]+p[2]<7)
  out.push("binary_seven_delay_sum_lower");
 return out;
}

function binaryOuterReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),eq=(s,a,b)=>s[0]===a&&s[1]===b;
 const eta=h[1],beta=p[1];
 if(!(eta>=0&&eta<=1&&beta>=0&&beta<=1&&p[0]===0&&p[2]===8+beta&&
   eq(l,1,1)&&eq(k,1,0)&&eq(j,0,0)&&eq(i,1,1)&&h[0]===1&&h[2]===8+eta&&
   eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0)))return [];
 const q=2+eta+9*beta;
 return (r[2]>q||q>r[2]+9)?["binary_outer_R_delay_interval"]:[];
}
function binaryTailReasons(state){
 const [r,p,l,k,j,i,h,g,f,e]=JSON.parse(state),out=[];
 const eq=(s,lo,hi)=>s[0]===lo&&s[1]===hi;
 const terminal=eq(g,1,1)&&eq(f,1,1)&&f[2]===0&&eq(e,0,0);
 if(!terminal)return out;
 if(eq(l,0,1)&&eq(k,1,0)&&eq(j,0,1)&&eq(i,1,0)&&eq(h,0,0)&&h[2]===9&&p[2]<=2)
   out.push("binary_tail_twelve_small_delay");
 const eta=h[1],etaTail=h[0]===1&&eta>=0&&eta<=1&&h[2]===8+eta;
 const sum=r[2]+p[2],twoGrowth=eq(p,1,1);
 const arm0=eq(j,0,0)&&eq(i,1,1),arm1=eq(j,1,0)&&eq(i,0,1);
 if(etaTail&&eq(l,0,0)&&eq(k,0,1)&&twoGrowth&&sum<6+eta){
   if(arm0)out.push("binary_tail_six_eta_delay_sum");
   if(arm1)out.push("binary_tail_complementary_delay_sum");
 }
 if(etaTail&&eq(l,1,1)&&eq(k,1,0)&&arm0&&p[2]<1+eta)
   out.push("binary_tail_outer_one_one_small_delay");
 return out;
}
function intervalReasons(state){
 const [r,p,l,k]=JSON.parse(state),sum=r[2]+p[2],out=[];
 if(p[0]===1&&p[1]===1&&l[0]<=1&&l[1]===0&&k[1]===1&&sum<4)out.push("high_ports_low_middle_delay_lower");
 if(p[0]===0&&p[1]===0&&l[0]===0&&l[1]===0&&k[1]===0&&sum>4)out.push("low_ports_low_middle_delay_upper");
 if(p[0]===0&&p[1]===0&&l[0]<=1&&l[1]===1&&k[1]===0&&sum>14)out.push("low_ports_high_middle_delay_upper");
 if(p[0]===1&&p[1]===0&&l[0]<=1&&l[1]===0&&k[1]===1&&p[2]<=3&&sum>8)out.push("small_delay_sum_upper");
 return out;
}
function rejectReasons(state) {
  const s=JSON.parse(state), centre=[], column=[];
  for(const i of [0,1,6,8]){
    const f=s[i],e=s[i+1];
    if(f[0]===0&&f[1]===1&&f[2]===0&&e[1]===1)centre.push("high_pair_"+i);
    if(f[0]===1&&f[1]===0&&f[2]===9&&e[1]===0)centre.push("low_pair_"+i);
  }
  const [r,p,l,k,j,i,h,g]=s;
  if(l[0]===1&&l[1]===1&&k[1]===1&&p[2]<5)column.push("three_delay");
  const common=p[2]<=4&&l[0]===0&&l[1]===1&&k[0]===1&&k[1]===1&&j[0]===0&&i[0]===1;
  if(common&&g[1]===1&&h[0]+h[2]<5)column.push("general_seven_delay");
  if(common&&(j[1]!==0||i[1]!==0||h[1]!==0))column.push("J_I_H_high");
  if(p[0]===1&&p[1]===1&&l[1]===1&&r[2]+p[2]<9)column.push("two_growth_high");
  if(p[0]===0&&p[1]===0&&l[1]===0&&r[2]+p[2]>9)column.push("two_growth_low");
  if(r[2]>=8&&p[0]===1&&p[1]===0&&p[2]>=1&&p[2]<=3&&l[0]===1&&l[1]===0&&k[1]===1)column.push("four_row_delay_gap");
  column.push(...intervalReasons(state));
  column.push(...binaryTailReasons(state));
  column.push(...binaryOuterReasons(state));
  column.push(...binaryDoubleOneZeroReasons(state));
  column.push(...binaryFurtherReasons(state));
  return {centre,column};
}
function analyzePhysicalCut(seedCases,cachedEntries) {
  const start=Date.now(),cache=new Map(cachedEntries),universe=new Set(cache.keys());
  for(const [,edges]of cachedEntries)for(const e of edges)universe.add(e.to);
  for(const seed of seedCases)for(const n of seed.states)universe.add(n.state);
  const reasons=new Map([...universe].map(s=>[s,rejectReasons(s)])),rank=new Map(),proofs=new Map();
  for(const s of universe){
    const r=reasons.get(s);
    if(r.centre.length){rank.set(s,0);proofs.set(s,{kind:"centre_dead_pair",rank:0,reasons:r.centre});}
    else if(r.column.length){rank.set(s,0);proofs.set(s,{kind:"complete_row_column_contradiction",rank:0,reasons:r.column});}
    else if(cache.has(s)&&cache.get(s).length===0){rank.set(s,0);proofs.set(s,{kind:"complete_actual_column_but_cached_empty",rank:0});}
  }
  let changes=true;
  while(changes){
    if(Date.now()-start>18000)throw Error("bounded saved-only analysis interrupted");
    changes=false;
    for(const [s,edges]of cachedEntries){
      if(edges.length===0||!edges.every(e=>rank.has(e.to)))continue;
      const d=1+Math.max(...edges.map(e=>rank.get(e.to)));
      if(!rank.has(s)||d<rank.get(s)){rank.set(s,d);proofs.set(s,{kind:"all_complete_cached_successors",rank:d,edge_count:edges.length,children:edges.map(e=>({state:e.to,rank:rank.get(e.to)}))});changes=true;}
    }
  }
  const result={schema:"p196.all-carry-rules.physical-cut-backward.v1",new_outgoing_queries:0,original_recorded_edge_cap:20000,
    minimum_actual_root_cut:23,minimum_actual_root_width:47,maximum_inspected_cut:23,scope:"Conditional on same complete actual rows, all ten maps, binary D, original initial and prefix constraints. Not a rejection of arbitrary abstract physical-centre states.",complete_cached_rows:cache.size,complete_cached_edges:cachedEntries.reduce((n,x)=>n+x[1].length,0),
    rejection_semantics:"Rank0 uses an absorbing pair or an impossible actual full-word column at the current cut. Positive rank d requires d more cuts not exceeding 23; every rank0 use separately requires 2*cut<=W0 and cut<every participating width.",
    unknown_rows_closed:false,all_width_exclusion:false,source_lemmas_native_accepted:false,cases:[]};
  for(const seed of seedCases){
    const nodes=[],edges=[],ids=new Map();
    function add(state,mask,depth,parent,edge,seedIndex){
      const key=depth+"|"+mask+"|"+state;if(ids.has(key))return ids.get(key);
      const index=nodes.length;ids.set(key,index);nodes.push({state,mask,depth,parent,edge,seed_index:seedIndex});edges.push([]);return index;
    }
    const roots=seed.states.map((n,i)=>add(n.state,n.mask,seed.depth,null,null,i));
    for(let index=0;index<nodes.length;index++){
      const n=nodes[index],remaining=23-n.depth,cert=rank.get(n.state);
      if(cert!==undefined&&cert<=remaining){n.status="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD";n.reject_rank=cert;continue;}
      if(remaining===0){n.status="SURVIVES_REQUIRED_PHYSICAL_CUT";continue;}
      if(!cache.has(n.state)){n.status="UNKNOWN_OUTGOING_BEFORE_REQUIRED_CUT";continue;}
      n.status="EXPANDED_COMPLETE_SAVED_ROW";
      const es=cache.get(n.state);
      for(let j=0;j<es.length;j++){
        const e=es[j],mask=n.mask|(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
        const to=add(e.to,mask,n.depth+1,index,j,n.seed_index);edges[index].push({to,edge:j});
      }
    }
    const rejectedRoots=roots.filter(i=>nodes[i].status==="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD");
    const unknown=nodes.map((n,index)=>({...n,index})).filter(n=>n.status==="UNKNOWN_OUTGOING_BEFORE_REQUIRED_CUT");
    const boundary=nodes.map((n,index)=>({...n,index})).filter(n=>n.status==="SURVIVES_REQUIRED_PHYSICAL_CUT");
    result.cases.push({m:seed.m,b:seed.b,seed_depth:seed.depth,seed_count:seed.states.length,
      rejected_seed_count:rejectedRoots.length,rejected_seed_indices:rejectedRoots.map(i=>nodes[i].seed_index),
      complete_seed_family_closed:rejectedRoots.length===seed.states.length,nodes,edges,roots,
      unknown_records:unknown,boundary_records:boundary,unknown_count:unknown.length,unknown_mask7:unknown.filter(n=>n.mask===7).length,
      boundary_count:boundary.length,boundary_mask7:boundary.filter(n=>n.mask===7).length});
  }
  const histogram={};for(const d of rank.values())histogram[d]=(histogram[d]||0)+1;
  result.rank_histogram=histogram;result.ranked_states=rank.size;result.universe_states=universe.size;
  result.proofs=[...proofs].map(([state,p])=>({state,...p}));result.elapsed_ms=Date.now()-start;return result;
}
function savedCycleAnalysis(seedCases,cachedEntries) {
 const start=Date.now(),cache=new Map(cachedEntries),rejectMemo=new Map();
 function rejection(key){
  if(rejectMemo.has(key))return rejectMemo.get(key);
  const r=rejectReasons(key),all=r.centre.concat(r.column);rejectMemo.set(key,all);return all;
 }
 const out={schema:"p196.saved_cycles_after_all_carry_rules.v1",status:"PARTIAL_SAVED_RELATION_ONLY",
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
export {rejectReasons,analyzePhysicalCut,savedCycleAnalysis};
