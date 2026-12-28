
"use strict";
const {U,H}=new Function(input.utility+"return {U,H};")();
const key=w=>JSON.stringify(w),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rankMap=new Map(),rowMap=new Map();
for(const n of input.saved_rank_entries){const k=key(n.word);if(rankMap.has(k)&&!eq(rankMap.get(k),n))throw Error("conflicting saved rank:"+k);rankMap.set(k,n);}
for(const r of input.saved_rows){const k=key(r.target);if(rowMap.has(k)&&!eq(rowMap.get(k).predecessors,r.predecessors))throw Error("conflicting saved row:"+k);rowMap.set(k,r);}
const selected=new Map();
function copy(w){
 const k=key(w);if(selected.has(k))return;
 const n=rankMap.get(k),r=rowMap.get(k);
 if(!n||!r||!eq(n.predecessors,r.predecessors))throw Error("missing exact saved closure:"+k);
 selected.set(k,{word:n.word,rank:n.rank,predecessors:n.predecessors});
 for(const q of n.predecessors){const c=rankMap.get(key(q));if(!c||!(c.rank<n.rank))throw Error("saved strict rank edge:"+key(q));copy(q);}
}
for(const w of input.roots)copy(w);
const rootRanks=input.roots.map(w=>({word:w,rank:rankMap.get(key(w)).rank}));
if(rootRanks.length!==15||Math.max(...rootRanks.map(n=>n.rank))!==2)throw Error("Q root ranks changed");
function literalNodes(src,name){
 const d=U.decl(src,name),out=[];
 const re=/RankTree\.node\s+(?:\d+|\(wordCode\s*\[[^\]]*\]\))\s*(\[[^\]]*\])\s+(\d+)/g;
 for(const m of d.matchAll(re)){
  const w=JSON.parse(m[1]),rank=Number(m[2]),saved=rankMap.get(key(w)),r=rowMap.get(key(w));
  if(saved&&saved.rank!==rank)throw Error("old literal rank differs from saved map:"+key(w));
  if(saved&&r&&!eq(saved.predecessors,r.predecessors))throw Error("old row/rank mismatch:"+key(w));
  out.push({word:w,rank,predecessors:saved?saved.predecessors:(r?r.predecessors:(rank===0?[]:null)),predecessor_data:saved?"SAVED_RANK_ENTRY":r?"SAVED_ROW":rank===0?"LOGICAL_RANK0_EMPTY_FROM_OLD_CHECKED_ROWS":"NOT_IN_BOUNDED_SAVED_MAP"});
 }
 if(!out.length||out.length!==(d.match(/RankTree\.node/g)||[]).length||out.length!==new Set(out.map(n=>key(n.word))).size)throw Error("literal tree parse:"+name);
 return out;
}
const oldTrees=input.old_sources.map(t=>{
 if(H.textPin(t.raw).git_blob!==t.source)throw Error("old source pin:"+t.label);
 return {...t,raw:undefined,nodes:literalNodes(t.raw,t.tree)};
});
const overlapKeys=new Set();
const overlaps=oldTrees.map(t=>{
 const matches=t.nodes.filter(n=>selected.has(key(n.word)));
 for(const n of matches){
  const cur=selected.get(key(n.word));
  if(cur.rank!==n.rank||!eq(cur.predecessors,n.predecessors))throw Error("overlap rank/row mismatch:"+t.label+key(n.word));
  overlapKeys.add(key(n.word));
 }
 return{label:t.label,source:t.source,tree:t.tree,checked:t.checked,nodes:t.nodes.length,matching_nodes:matches.map(n=>({word:n.word,rank:n.rank})),provider_status:t.provider_status};
});
const candidates=[];
for(let mask=0;mask<(1<<oldTrees.length);mask++){
 const chosen=oldTrees.filter((_,i)=>mask&(1<<i)),union=new Map(selected),old=new Map();let valid=true;
 for(const t of chosen)for(const n of t.nodes){
  const k=key(n.word),prior=union.get(k);
  if(prior&&(prior.rank!==n.rank||(prior.predecessors!==null&&n.predecessors!==null&&!eq(prior.predecessors,n.predecessors)))){valid=false;break;}
  if(!prior)union.set(k,{...n});
  if(!old.has(k))old.set(k,{tree:t.label,module:t.module,namespace:t.namespace,tree_name:t.tree,checked_name:t.checked,source:t.source,provider_status:t.provider_status});
 }
 if(!valid||[...overlapKeys].some(k=>!old.has(k)))continue;
 candidates.push({labels:chosen.map(t=>t.label),proof_nodes:union.size,import_count:chosen.length,mask,union,old});
}
candidates.sort((a,b)=>a.proof_nodes-b.proof_nodes||a.import_count-b.import_count||a.mask-b.mask);
if(!candidates.length)throw Error("no compatible old row transport");
const chosen=candidates[0],nodes=[...chosen.union.values()].map(n=>({...n,in_selected_Q_closure:selected.has(key(n.word)),reuse:chosen.old.get(key(n.word))||null}));
const allPQ=input.P_rows.flatMap(row=>row.predecessors.map(q=>[row.target,q]));
const excluded=new Set(input.roots.map(key)),survivors=allPQ.filter(pq=>!excluded.has(key(pq[1])));
if(input.P_rows.length!==43||allPQ.length!==100||survivors.length!==85||new Set(survivors.map(pq=>key(pq[1]))).size!==82)throw Error("saved Q support counts changed");
const phaseCases=[];
for(const row of input.P_rows){
 const kept=survivors.filter(pq=>eq(pq[0],row.target)).map(pq=>pq[1]);
 phaseCases.push({P:row.target,Q:kept,Q_outers:[...new Set(kept.map(w=>w[0]))].sort((a,b)=>a-b),whole_case_eliminated:kept.length===0});
}
return{
 schema:"support388-Q-saved-closure-overlap-selection-v1",status:"COPIED_SAVED_RANKS_NO_INVERSE_OR_RANK_PROPAGATION",
 source:input.saved_source,claim:input.claim,root_ranks:rootRanks,excludedQ:input.roots,
 selected_closure_nodes:[...selected.values()],selected_closure_edges:[...selected.values()].reduce((s,n)=>s+n.predecessors.length,0),
 fortyThreePTargets:input.P_rows.map(r=>r.target),savedRows:input.P_rows.map(r=>[r.target,r.predecessors]),survivingPQPairs:survivors,
 overlaps,chosen_old_trees:oldTrees.filter((_,i)=>chosen.mask&(1<<i)).map(t=>({label:t.label,module:t.module,namespace:t.namespace,source:t.source,tree:t.tree,checked:t.checked,provider_status:t.provider_status,nodes:t.nodes})),
 candidate_summaries:candidates.map(c=>({labels:c.labels,proof_nodes:c.proof_nodes,import_count:c.import_count})),nodes,
 counts:{mathematical_nodes:selected.size,mathematical_edges:[...selected.values()].reduce((s,n)=>s+n.predecessors.length,0),proof_nodes:nodes.length,proof_edges:nodes.every(n=>n.predecessors!==null)?nodes.reduce((s,n)=>s+n.predecessors.length,0):null,old_rows:nodes.filter(n=>n.reuse).length,new_rows:nodes.filter(n=>!n.reuse).length,auxiliary_old_nodes:nodes.filter(n=>!n.in_selected_Q_closure).length,excluded_roots:15,root_rank_max:2,proof_rank_max:Math.max(...nodes.map(n=>n.rank)),P_targets:43,original_PQ_pairs:100,surviving_PQ_pairs:85,unique_surviving_Q:82},
 phase_cases:phaseCases,whole_cases_eliminated:phaseCases.filter(c=>c.whole_case_eliminated).map(c=>c.P),public_time_bound:53,
 accounting:{saved_closure_copy_executions:1,inverse_calls:0,rank_propagations:0,old_proof_replays:0,native_calls:0},
 qualification:"Only supplied finite rank records and rows are copied. Old certificate overlap is bounded to the seven held six-column trees. A reused row requires exact current provider binding before source freeze. Saved prefix support alone does not close any whole original arm."
};
