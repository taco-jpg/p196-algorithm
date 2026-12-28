"use strict";const I=input;const key=w=>JSON.stringify(w);
const rowGroups=new Map(),rankGroups=new Map();
for(const r of I.saved.rows){const k=key(r.target);if(!rowGroups.has(k))rowGroups.set(k,[]);rowGroups.get(k).push(r);}
for(const r of I.saved.ranked){const k=key(r.word);if(!rankGroups.has(k))rankGroups.set(k,[]);rankGroups.get(k).push(r);}
const cases=I.survivingMNPairs.map(([m,n])=>{
 const rows=rowGroups.get(key(n))||[];
 if(rows.length!==1)throw Error("expected one saved N row "+key(n));
 const row=rows[0];
 return{M:m,N:n,saved_row:row,O:row.predecessors.map(o=>({word:o,recorded_rank_entries:rankGroups.get(key(o))||[],has_saved_row:rowGroups.has(key(o))}))};
});
return{schema:"support388-saved-N-O-row-inspection-v1",status:"READ_ONLY_SAVED_DATA",saved_source:I.saved_pin,cases,case_count:cases.length,total_correlated_O:cases.reduce((s,c)=>s+c.O.length,0),qualification:"Only exact saved row/rank lookups. Absence from the saved rank array is not an infinite-rank or realizability claim.",inverse_executions:0,rank_propagations:0,native_executions:0};