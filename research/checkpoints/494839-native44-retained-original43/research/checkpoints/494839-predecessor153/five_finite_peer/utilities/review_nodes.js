function reviewNegativeNodes(data,dp,flat,prior) {
 const counts={},C=(k,v,d)=>{if(!v)throw Error(k+":"+JSON.stringify(d));counts[k]=(counts[k]||0)+1;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),stages=new Map(flat.map(l=>[l.phase,l])),masks=new Map(dp.levels.map(l=>[l.phase,l]));
 const priorKeys=new Map(),nodeKeys=new Map();
 for(const l of prior.levels)for(const n of l.nodes){const k=l.phase+"/"+n.old_index+"/"+n.extra;C("prior_unique",!priorKeys.has(k),k);priorKeys.set(k,n);}
 C("prior8898",priorKeys.size===8898);
 C("phases_exact",eq(data.levels.map(l=>l.phase),Array.from({length:24},(_,i)=>i+22)));
 C("final_new_empty",data.levels.at(-1).nodes.length===0&&data.first_empty_new_phase===45&&data.last_needed_phase===45);
 C("final_old_empty",prior.levels.at(-1).phase===45&&prior.levels.at(-1).nodes.length===0);
 C("exact_five_roots",eq(data.seeds.map(s=>s.parameter),dp.roots.filter(s=>s.live_extra_mask===0).map(s=>s.parameter)));
 for(const l of data.levels){
 const old=stages.get(l.phase),m=masks.get(l.phase);
 for(let i=0;i<l.nodes.length;i++){
  const n=l.nodes[i],k=l.phase+"/"+n.old_index+"/"+n.extra;
  C("source_index",Number.isInteger(n.old_index)&&0<=n.old_index&&n.old_index<old.states.length,k);
  C("extra_range",Number.isInteger(n.extra)&&0<=n.extra&&n.extra<=18,k);
  C("complete_row_projection",eq(n.row,old.states[n.old_index].concat([n.extra])),k);
  const bit=1<<n.extra;C("saved_dead_mask",!!(m.visited[n.old_index]&bit)&&!(m.live[n.old_index]&bit),k);
  C("not_prior",!priorKeys.has(k)&&!(m.prior_dead[n.old_index]&bit),k);
  C("unique_node",!nodeKeys.has(k),k);nodeKeys.set(k,{phase:l.phase,index:i,node:n});
 }
 }
 for(const s of data.seeds){
 const original=dp.roots.find(r=>eq(r.parameter,s.parameter));
 C("seed_full_query_record",original&&eq({...original,row:stages.get(22).states[original.old_index]},s),s.parameter);
 C("seed_row_width12",s.row.length===12,s.parameter);
 }
 const expected=data.seeds.flatMap(s=>Array.from({length:19},(_,x)=>({old_index:s.old_index,extra:x,row:s.row.concat([x])})));
 C("initial95_exact",eq(expected,data.levels[0].nodes)&&expected.length===95);
 C("new15848",nodeKeys.size===15848&&data.counts.new_states===15848);
 return{schema:"P196.negative123.nodes-review.v1",status:"PASS_STATIC",checks:counts,total_checks:Object.values(counts).reduce((a,b)=>a+b,0),nodes:nodeKeys.size,prior_nodes:priorKeys.size,seed_parameters:data.seeds.map(s=>s.parameter),level_counts:data.levels.map(l=>({phase:l.phase,nodes:l.nodes.length})),transition_arithmetic:false,subject_invocations:0};
}