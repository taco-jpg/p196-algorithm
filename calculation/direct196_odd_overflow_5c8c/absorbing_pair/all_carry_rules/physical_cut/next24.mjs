export function inspectSavedNext24(states, entries, rejectReasons) {
 const cache=new Map(entries),offsets=[0,1,2,2,2,2,2,3,3,4];
 function reasonsAt(state,depth){const r=rejectReasons(state);return{column:r.column,pair:r.centre.filter(s=>2*depth<=47+offsets[+s.split("_").at(-1)])};}
 const rows=states.map(a=>{if(!cache.has(a.state))throw Error("source row unknown");return{state:a.state,edges:cache.get(a.state).map((e,index)=>({index,...e,known:cache.has(e.to),out_degree:cache.has(e.to)?cache.get(e.to).length:null,reasons:reasonsAt(e.to,24)}))};});
 const edges=rows.flatMap(x=>x.edges),kept=edges.filter(e=>e.reasons.column.length===0&&e.reasons.pair.length===0&&e.out_degree!==0);
 return {rows,survivors:[...new Map(kept.map(e=>[e.to,e])).values()]};
}
