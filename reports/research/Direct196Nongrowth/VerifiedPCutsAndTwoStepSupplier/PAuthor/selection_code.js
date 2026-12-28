"use strict";
const key=w=>JSON.stringify(w),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rankMap=new Map(),rowMap=new Map();
for(const n of input.saved_rank_entries){
 const k=key(n.word);
 if(rankMap.has(k)&&!eq(rankMap.get(k),n))throw Error("rank record conflict:"+k);
 rankMap.set(k,n);
}
for(const row of input.saved_rows){
 const k=key(row.target);
 if(rowMap.has(k)&&!eq(rowMap.get(k).predecessors,row.predecessors))throw Error("saved row conflict:"+k);
 rowMap.set(k,row);
}
const selected=new Map();
function copy(w){
 const k=key(w);if(selected.has(k))return;
 const n=rankMap.get(k);if(!n)throw Error("missing saved rank:"+k);
 const row=rowMap.get(k);if(!row||!eq(row.predecessors,n.predecessors))throw Error("saved row/rank mismatch:"+k);
 selected.set(k,{word:n.word,rank:n.rank,predecessors:n.predecessors});
 for(const q of n.predecessors){
  const child=rankMap.get(key(q));if(!child||!(child.rank<n.rank))throw Error("missing/decreasing saved child:"+key(q));
  copy(q);
 }
}
for(const root of input.roots)copy(root);
const rootRanks=input.roots.map(w=>({word:w,rank:rankMap.get(key(w)).rank}));
if(rootRanks.length!==12||Math.max(...rootRanks.map(r=>r.rank))!==3)throw Error("root profile changed");
const overlapKeys=new Set();
const overlaps=input.old_trees.map(t=>{
 const matches=t.nodes.filter(n=>selected.has(key(n.word)));
 for(const n of matches){
  const s=selected.get(key(n.word));
  if(s.rank!==n.rank||!eq(s.predecessors,n.predecessors))throw Error("old row mismatch:"+t.label+key(n.word));
  overlapKeys.add(key(n.word));
 }
 return{label:t.label,source:t.source,matching_nodes:matches.map(n=>({word:n.word,rank:n.rank}))};
});
const candidates=[];
for(let mask=0;mask<(1<<input.old_trees.length);mask++){
 const chosen=input.old_trees.filter((_,i)=>mask&(1<<i)),union=new Map(selected),old=new Map();let valid=true;
 for(const t of chosen)for(const n of t.nodes){
  const k=key(n.word),prior=union.get(k);
  if(prior&&(prior.rank!==n.rank||!eq(prior.predecessors,n.predecessors))){valid=false;break;}
  union.set(k,{word:n.word,rank:n.rank,predecessors:n.predecessors});
  if(!old.has(k))old.set(k,{tree:t.label,module:t.module,namespace:t.namespace,source:t.source});
 }
 if(!valid||[...overlapKeys].some(k=>!old.has(k)))continue;
 candidates.push({labels:chosen.map(t=>t.label),proof_nodes:union.size,import_count:chosen.length,mask,union,old});
}
candidates.sort((a,b)=>a.proof_nodes-b.proof_nodes||a.import_count-b.import_count||a.mask-b.mask);
if(!candidates.length)throw Error("no compatible symbolic-reuse tree");
const c=candidates[0],nodes=[...c.union.values()].map(n=>({...n,in_selected_P_closure:selected.has(key(n.word)),reuse:c.old.get(key(n.word))||null}));
const allOP=input.O_rows.flatMap(row=>row.predecessors.map(q=>[row.target,q]));
const excludedKeys=new Set(input.roots.map(key));
const filtered=allOP.filter(p=>!excludedKeys.has(key(p[1])));
if(!eq(filtered,input.surviving_pairs))throw Error("correlated pair filtering mismatch");
return{
schema:"support388-saved-P-finite-closure-selection-v1",status:"COPIED_SAVED_DATA_NO_NEW_RANKS",
source:input.saved_source,claim:input.claim,
selected_closure_nodes:[...selected.values()],selected_closure_edges:[...selected.values()].reduce((a,n)=>a+n.predecessors.length,0),
root_ranks:rootRanks,excludedP:input.roots,
twentyThreeOTargets:input.O_rows.map(row=>row.target),savedRows:input.O_rows.map(row=>[row.target,row.predecessors]),survivingOPPairs:filtered,
overlaps,chosen_old_trees:input.old_trees.filter((_,i)=>c.mask&(1<<i)).map(t=>({label:t.label,module:t.module,namespace:t.namespace,source:t.source,nodes:t.nodes})),
candidate_summaries:candidates.map(x=>({labels:x.labels,proof_nodes:x.proof_nodes,import_count:x.import_count})),
nodes,
counts:{mathematical_nodes:selected.size,mathematical_edges:[...selected.values()].reduce((a,n)=>a+n.predecessors.length,0),proof_nodes:nodes.length,proof_edges:nodes.reduce((a,n)=>a+n.predecessors.length,0),old_rows:nodes.filter(n=>n.reuse).length,new_rows:nodes.filter(n=>!n.reuse).length,auxiliary_old_nodes:nodes.filter(n=>!n.in_selected_P_closure).length,excluded_roots:12,root_rank_max:3,proof_rank_max:Math.max(...nodes.map(n=>n.rank)),O_targets:input.O_rows.length,original_OP_pairs:allOP.length,surviving_OP_pairs:filtered.length,unique_surviving_P:new Set(filtered.map(p=>key(p[1]))).size},
public_time_bound:54,
accounting:{saved_closure_copy_executions:1,inverse_calls:0,rank_propagations:0,old_proof_replays:0,native_calls:0},
qualification:"This selection copies existing saved ranks and rows. New Lean proof construction and native verification remain separate; auxiliary higher ranks cannot alter the root-specific time54 caller."
};