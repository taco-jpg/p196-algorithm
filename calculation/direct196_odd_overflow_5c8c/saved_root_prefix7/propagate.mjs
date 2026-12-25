// Saved-edge label propagation only. This module never computes a new outgoing transition.
export function retainedRootPrefixLabels(result,prefixLength=7){
 const start=Date.now(),initial={states:result.growth.map(g=>[0,g,g]),route:1};
 let current=new Map([[JSON.stringify(initial),new Map([["|0",{prefix:[],mask:0}]])]]);
 const stages=[];
 for(const st of result.stages){
  if(!st.complete)throw Error("incomplete saved stage before prefix-label recovery");
  const next=new Map();
  for(const edge of st.edges){
   const labels=current.get(edge.from);
   if(!labels)continue;
   for(const lab of labels.values()){
    const prefix=lab.prefix.length<prefixLength?lab.prefix.concat(edge.coefficients[0]):lab.prefix;
    const mask=lab.mask|(edge.coefficients[3]>=10?1:0)|(edge.coefficients[5]>=10?2:0)|(edge.coefficients[7]>=10?4:0);
    if(!next.has(edge.to))next.set(edge.to,new Map());
    next.get(edge.to).set(prefix.join(",")+"|"+mask,{prefix,mask});
   }
  }
  if(Date.now()-start>18000)throw Error("bounded retained-edge propagation stopped");
  const prefixes=new Set(),stateMasks=new Set();
  for(const [state,ls] of next)for(const lab of ls.values()){prefixes.add(lab.prefix.join(","));stateMasks.add(state+"|"+lab.mask);}
  stages.push({depth:st.width,states_with_labels:next.size,state_prefix_mask_labels:[...next.values()].reduce((n,x)=>n+x.size,0),distinct_prefixes:[...prefixes].sort(),state_masks:stateMasks.size});
  current=next;
 }
 return {m:result.m,b:result.b,prefixLength,stages,final_labels:[...current].map(([state,labs])=>({state,labels:[...labs.values()]})),new_outgoing_queries:0,scope:"All prefix/mask labels propagated over saved complete stage edges; no rank/age filter or ordinary membership assertion.",elapsed_ms:Date.now()-start};
}
