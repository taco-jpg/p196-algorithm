function deriveBadParameterGraph(parameterData, originalData) {
 const allow=[[5,1],[6,0],[9,1],[10,0],[10,1],[11,0],[14,1],[15,0],[15,1]];
 const isAllowed=p=>allow.some(([v,k])=>p.V===v&&p.K===k);
 const badRows=new Set(parameterData.parameters.filter(p=>!isAllowed(p)).map(p=>p.row.join(",")));
 const early=parameterData.early_stages,orig=originalData.all_unrestricted_stages;
 const early31toOld=parameterData.at31_mapping_to_saved,old31toEarly=new Map(early31toOld.map((v,i)=>[v,i]));
 const full=[...early,...orig.filter(s=>s.phase>31&&s.phase<=45).map(s=>s.phase===32?{...s,edges:s.edges.filter(e=>old31toEarly.has(e[0])).map(e=>[old31toEarly.get(e[0]),e[1],e[2]])}:s)];
 let alive=new Set(full[0].states.flatMap((q,i)=>badRows.has(q.join(","))?[i]:[]));
 let previousIndices=[...alive].sort((a,b)=>a-b);
 const stages=[{phase:22,states:previousIndices.map(i=>full[0].states[i]),edges:[]}];
 const original_indices=[{phase:22,indices:previousIndices}];
 for(let j=1;j<full.length;j++){
  const srcMap=new Map(previousIndices.map((v,i)=>[v,i]));
  const candidates=full[j].edges.filter(e=>srcMap.has(e[0])&&(full[j].phase!==36||full[j].states[e[2]][4]===13));
  const indices=[...new Set(candidates.map(e=>e[2]))].sort((a,b)=>a-b),dstMap=new Map(indices.map((v,i)=>[v,i]));
  stages.push({phase:full[j].phase,states:indices.map(i=>full[j].states[i]),edges:candidates.map(([i,c,k])=>[srcMap.get(i),c,dstMap.get(k)])});
  original_indices.push({phase:full[j].phase,indices});previousIndices=indices;
 }
 if(stages.at(-1).states.length)throw Error("Bad parameter branch not empty");
 return{schema:"p196-phase22-thirteen-bad-parameters-data-v1",status:"SAVED_EDGE_FILTER_ONLY_NOT_LEAN",allowed_pairs:allow,stages,original_indices,bad_parameter_cases:parameterData.parameters.filter(p=>!isAllowed(p)),counts:{states:stages.reduce((n,s)=>n+s.states.length,0),edges:stages.reduce((n,s)=>n+s.edges.length,0),initial:stages[0].states.length,final:stages.at(-1).states.length},transition_model_calls:0,Lean_invocations:0};
}
