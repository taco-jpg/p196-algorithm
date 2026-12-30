function detailOneBackMatches(input){
 const r=input.parent,scan=input.scan.datasets.find(d=>d.dataset==="column20"),id=Object.fromEntries(r.columns.map((n,i)=>[n,i])),names=["M","K","J","C","B","F","A","E","D","U","R","Q","S","V"];
 const selected=scan.hits.map(h=>({hit:h,row:r.rows[h.row_index],state:r.states[h.parent_state]})),summary={};
 for(const name of names)summary[name]={current:[...new Set(selected.map(x=>x.row[id[name]]))].sort((a,b)=>a-b),incoming:[...new Set(selected.map(x=>x.state.low[names.indexOf(name)]))].sort(),reflected:[...new Set(selected.map(x=>x.row[id[name+"back"]]))].sort(),nextLower:[...new Set(selected.map(x=>x.row[id[name+"low_after"]]))].sort(),nextReflected:[...new Set(selected.map(x=>x.row[id[name+"back_after"]]))].sort()};
 const groups=[];
 for(const pi of [...new Set(selected.map(x=>x.hit.parent_state))]){const xs=selected.filter(x=>x.hit.parent_state===pi),st=r.states[pi];groups.push({parent_state:pi,count:xs.length,state:st,rows:xs.map(x=>({row_index:x.hit.row_index,values:x.row.slice(1,15),low_after:x.row.slice(15,29),back:x.row.slice(29,43),back_after:x.row.slice(43,57)}))});}
 return{schema:"p196-one-back-nine-ray-exact-inlet-detail-v1",status:"FINITE_SAVED_ROW_FACTS_NOT_NEW_LEAN_THEOREMS",scan:input.scan_pin,parent_manifest:input.parent_pin,names,count:selected.length,summary,groups,old_transition_reruns:0,native:0,global_claim:false};
}
return detailOneBackMatches(input);
