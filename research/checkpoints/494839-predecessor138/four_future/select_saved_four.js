function selectTenZeroTwelveFourSaved(d){
 const rowKey=q=>q.join(",");
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const expect=(v,msg)=>{if(!v)throw new Error(msg);};
 const initial=d.parameters.flatMap((p,i)=>p.V===10&&p.K===0&&p.x===12&&[0,1,2,9].includes(p.y)?[i]:[]);
 expect(initial.length===4,"expected4 seeds");
 expect(initial.every(i=>same(d.parameters[i].row,d.early_stages[0].states[i])),"initial row alignment");
 function chain(stages,first,chainName){
  let selected=[...first].sort((a,b)=>a-b);
  const out=[{phase:stages[0].phase,states:selected.map(i=>stages[0].states[i]),parent_chain:chainName,parent_indices:selected,edges:[],parent_edge_indices:[]}];
  for(let j=1;j<stages.length;j++){
   const prevMap=new Map(selected.map((x,i)=>[x,i]));
   const all=stages[j].edges.map((e,i)=>({e,i})).filter(({e})=>prevMap.has(e[0]));
   for(const {e}of all)expect(e.length===3&&e[0]>=0&&e[0]<stages[j-1].states.length&&(e[1]===0||e[1]===1)&&e[2]>=0&&e[2]<stages[j].states.length,"edge bounds "+chainName+j);
   const next=[...new Set(all.map(({e})=>e[2]))].sort((a,b)=>a-b), nextMap=new Map(next.map((x,i)=>[x,i]));
   out.push({phase:stages[j].phase,states:next.map(i=>stages[j].states[i]),parent_chain:chainName,parent_indices:next,edges:all.map(({e})=>[prevMap.get(e[0]),e[1],nextMap.get(e[2])]),parent_edge_indices:all.map(({i})=>i)});
   selected=next;
  }
  return out;
 }
 const early=chain(d.early_stages,initial,"early_stages");
 const c36=d.common_stages[0],commonBySaved=new Map(c36.original_indices.map((v,i)=>[v,i]));
 const earlyLast=early.at(-1);
 expect(earlyLast.phase===36,"early endpoint");
 const join36=earlyLast.parent_indices.map((i,local)=>{
  const original=d.at36_mapping_to_saved[i],target=commonBySaved.get(original);
  expect(target!==undefined&&same(earlyLast.states[local],c36.states[target]),"36join");
  return{early_local:local,early_parent:i,saved_original:original,common_parent:target};
 });
 const common=chain(d.common_stages,join36.map(x=>x.common_parent),"common_stages");
 const earlyByRow=new Map(earlyLast.states.map((q,i)=>[rowKey(q),i]));
 const remap36=common[0].states.map(q=>earlyByRow.get(rowKey(q)));
 expect(remap36.every(x=>x!==undefined)&&new Set(remap36).size===earlyLast.states.length,"36bijection");
 const tail=common.slice(1).map((s,i)=>i? s:{...s,edges:s.edges.map(e=>[remap36[e[0]],e[1],e[2]])});
 const stages=[...early,...tail],at45=stages.at(-1);
 expect(at45.phase===45,"common endpoint");
 function branch(g,name){
  const byRow=new Map(g[0].states.map((q,i)=>[rowKey(q),i]));
  const source=at45.states.map((q,i)=>({common_local:i,branch_parent:byRow.get(rowKey(q))})).filter(x=>x.branch_parent!==undefined);
  const selected=chain(g,source.map(x=>x.branch_parent),name);
  return{join45:source,stages:selected};
 }
 const A=branch(d.twelve_fourteen_branch,"twelve_fourteen_branch"),B=branch(d.other45_branch,"other45_branch");
 expect(A.join45.length+B.join45.length===at45.states.length,"45case coverage");
 const firstEmpty=stages.find(s=>!s.states.length)?.phase??null;
 return{schema:"p196.v10-k0-x12-four-y-saved-selection.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",seed_parameters:initial.map(i=>({...d.parameters[i],parent_index:i})),stages,join36,branchA:A,branchB:B,
  counts:{seed_count:initial.length,total_rows:stages.reduce((a,s)=>a+s.states.length,0),total_edges:stages.reduce((a,s)=>a+s.edges.length,0),first_empty_phase:firstEmpty,at45:at45.states.length,A53:A.stages.at(-1).states.length,B53:B.stages.at(-1).states.length,phase_counts:stages.map(s=>[s.phase,s.states.length,s.edges.length])},
  required_guards:["actual head domain every target","actual phase27 prefix7 [14,13,6,4,6,5,2]","actual phase36 fifth13","official terminal45 profile and TenNine exclusion","conditional12/14 history only when actual45 [4,5,12,14], if a late branch is needed"],
  width_lower_bound:12,original_model_calls:0,Lean_invocations:0};
}
