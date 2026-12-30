function compareFresh44WithOld162(input) {
  "use strict";
  if (input.queries.length!==44 || input.provider.length!==162) throw Error("FIXED_SCOPE");
  let comparisons=0;
  const records=input.queries.map((q,index)=>{
    const matches=[];
    for(let j=0;j<input.provider.length;j++){
      comparisons++;
      const p=input.provider[j];
      if(q.prefix.length===p.length && q.prefix.every((v,k)=>v===p[k])) matches.push(j);
    }
    return {query_index:index,...q,provider_indices:matches};
  });
  if(comparisons!==7128)throw Error("COUNT");
  return {schema:"p196-fresh44-old162-exact-lookup-v1",status:"COMPLETE",comparisons,records,
    matched:records.filter(x=>x.provider_indices.length>0),
    missing:records.filter(x=>x.provider_indices.length===0),
    qualification:"Literal row equality only; actual exclusion requires the existing exact arbitrary-entry cap theorem and its inherited native qualifications."};
}
