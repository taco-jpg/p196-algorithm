"use strict";
const key=w=>JSON.stringify(w),rows=new Map(),ranks=new Map(),targets=new Map();
for(const r of input.saved_data.rows){const k=key(r.target);if(rows.has(k)&&key(rows.get(k).predecessors)!==key(r.predecessors))throw Error("row conflict:"+k);rows.set(k,r);}
for(const r of input.saved_data.ranked){const k=key(r.word);if(ranks.has(k)&&key(ranks.get(k))!==key(r))throw Error("rank conflict:"+k);ranks.set(k,r);}
for(const [O,P] of input.retained_OP_pairs){const k=key(P);if(!targets.has(k))targets.set(k,{P,O_contexts:[]});targets.get(k).O_contexts.push(O);}
const allQ=new Map(),finiteQ=new Map(),cases=[];
for(const t of targets.values()){
 const row=rows.get(key(t.P));
 if(!row){cases.push({...t,saved_row:null,Q:null,status:"NO_ROW_IN_THIS_SAVED778_RECORD"});continue;}
 const Q=row.predecessors.map(q=>{
  const r=ranks.get(key(q))||null,entry={word:q,recorded_rank:r,has_saved_row:rows.has(key(q)),source_nonOverflow:row.nonOverflow.some(w=>key(w)===key(q)),source_overflow:row.overflow.some(w=>key(w)===key(q))};
  allQ.set(key(q),entry);if(r)finiteQ.set(key(q),entry);return entry;
 });
 cases.push({...t,saved_row:row,Q,status:"EXACT_SAVED_ROW"});
}
const found=cases.filter(c=>c.Q!==null);
return{schema:"support388-saved-P-Q-inspection-result-v1",status:"READ_ONLY_SAVED_DATA",saved_source:input.saved_data_pin,P_source:input.P_source,cases,
summary:{retained_OP_pairs:input.retained_OP_pairs.length,unique_P:targets.size,known_P_rows:found.length,missing_P_rows:cases.filter(c=>c.Q===null).length,
saved_PQ_pairs:found.reduce((s,c)=>s+c.Q.length,0),contextual_OPQ_entries:found.reduce((s,c)=>s+c.Q.length*c.O_contexts.length,0),unique_Q:allQ.size,finite_Q:finiteQ.size,finite_Q_max_rank:finiteQ.size?Math.max(...[...finiteQ.values()].map(q=>q.recorded_rank.rank)):null,
PQ_finite_occurrences:found.reduce((s,c)=>s+c.Q.filter(q=>q.recorded_rank).length,0),
all_parents_recorded_finite:found.filter(c=>c.Q.length&&c.Q.every(q=>q.recorded_rank)).map(c=>c.P),
empty_saved_rows:found.filter(c=>!c.Q.length).map(c=>c.P)},
finite_Q:[...finiteQ.values()],qualification:"Missing rows or ranks only mean absence from the specified saved dataset. No inverse lookup, new rank, finite-cut theorem, actual witness or realizability claim is made.",
accounting:{saved_data_lookup_executions:1,inverse_calls:0,rank_propagations:0,new_closure_extractions:0,native_calls:0,old_proof_replays:0}};
