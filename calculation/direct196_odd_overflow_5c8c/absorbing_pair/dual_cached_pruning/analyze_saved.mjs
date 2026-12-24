function analyzeDualSupportedPruning(seeds,cached,finiteRanks){
 const started=Date.now(),known=new Map(cached),ranks=new Map(finiteRanks);
 const trapMemo=new Map(),memo=new Map(),proofs=[];
 function trap(s){if(trapMemo.has(s))return trapMemo.get(s);const a=JSON.parse(s);const b=[0,1,6,8].some(i=>{const f=a[i],e=a[i+1];return (f[0]===0&&f[1]===1&&f[2]===0&&e[1]===1)||(f[0]===1&&f[1]===0&&f[2]===9&&e[1]===0);});trapMemo.set(s,b);return b;}
 function reject(s,n){
  const key=s+"|"+n;if(memo.has(key))return memo.get(key);
  if(Date.now()-started>18000)throw Error("bounded cached analysis stop");
  let p;
  if(trap(s))p={state:s,remaining:n,reason:"absorbing_pair",children:[]};
  else if(ranks.has(s)&&ranks.get(s)<n)p={state:s,remaining:n,reason:"existing_finite_dead_rank",rank:ranks.get(s),children:[]};
  else if(n>0&&known.has(s)){
   const es=known.get(s),children=[];let all=true;
   for(let i=0;i<es.length;i++){if(!reject(es[i].to,n-1)){all=false;break;}children.push({target:es[i].to,remaining:n-1,cached_edge_index:i});}
   if(all)p={state:s,remaining:n,reason:"all_saved_successors_rejected",children};
  }
  if(p){memo.set(key,true);proofs.push(p);return true;}memo.set(key,false);return false;
 }
 const cases=[];
 for(const seed of seeds){
  const remaining=23-seed.depth,accepted=[],unresolved=[];
  for(let i=0;i<seed.states.length;i++){const s=seed.states[i];(reject(s.state,remaining)?accepted:unresolved).push({index:i,...s});}
  const queue=[],seen=new Set(),unknown=[],boundary=[],terminalCounts={absorbing_pair:0,existing_finite_dead_rank:0,backward_rejection:0},visited=[];
  for(const x of unresolved){const rec={state:x.state,mask:x.mask,depth:seed.depth,parent:null,edge:null,seed_index:x.index},k=rec.state+"|"+rec.mask+"|"+rec.depth;if(!seen.has(k)){seen.add(k);queue.push(rec);}}
  for(let q=0;q<queue.length;q++){
   const r=queue[q];visited.push(r);
   if(reject(r.state,23-r.depth))throw Error("Rejected node entered live queue");
   if(r.depth===23){boundary.push(q);continue;}
   const edges=known.get(r.state);if(!edges){unknown.push(q);continue;}
   edges.forEach((e,i)=>{
    const depth=r.depth+1;
    if(reject(e.to,23-depth)){
     if(trap(e.to))terminalCounts.absorbing_pair++;
     else if(ranks.has(e.to)&&ranks.get(e.to)<23-depth)terminalCounts.existing_finite_dead_rank++;
     else terminalCounts.backward_rejection++;return;
    }
    const mask=r.mask|(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0),key=e.to+"|"+mask+"|"+depth;
    if(seen.has(key))return;seen.add(key);queue.push({state:e.to,mask,depth,parent:q,edge:{cached_edge_index:i,coefficients:e.coefficients},seed_index:r.seed_index});
   });
  }
  const hist={};unknown.forEach(i=>{const k=queue[i].depth;hist[k]=(hist[k]||0)+1;});
  cases.push({m:seed.m,b:seed.b,seed_depth:seed.depth,seed_states:seed.states.length,rejected_seed_count:accepted.length,direct_trap_seeds:seed.states.filter(s=>trap(s.state)).length,rejected_seeds:accepted,unresolved_seed_count:unresolved.length,unresolved_seeds:unresolved,fully_covered:unresolved.length===0,known_live_augmented_nodes:visited.length,unknown_endpoint_count:unknown.length,unknown_depth_histogram:hist,depth23_boundary_count:boundary.length,depth23_fullmask_count:boundary.filter(i=>queue[i].mask===7).length,terminal_edge_counts:terminalCounts,unknown_records:unknown.map(i=>({index:i,...queue[i]})),boundary_records:boundary.map(i=>({index:i,...queue[i]})),records:queue});
 }
 return {status:"SOURCE_COMPLETE_DUAL_TRAP_SAVED_EDGE_ANALYSIS_NATIVE_PENDING",required_minimum_root_cut:23,source_only_trap_commits:["f29da1dc847f38add6ea044c42272295416af636","ce3bb972e0924a1ae1b6d9a65d187684296d2ac9"],cases,proofs,complete_outgoing_rows:known.size,original_queries:0,recorded_edges:20000,unknown_rows_closed:false,new_native_acceptance:false,native_acceptance:false,elapsed_ms:Date.now()-started};
}
export { analyzeDualSupportedPruning };
