
function extendConditionalSuffix(model,state,graph,cursor){
 const key=JSON.stringify,ix=new Map(model.vertices.map((p,i)=>[key(p),i])),seen=new Set(graph.edges.map(e=>Math.min(e.u,e.v)+":"+Math.max(e.u,e.v)));
 const edges=graph.edges.slice();let checks=0,matches=0,self=null;
 for(let i=cursor;i<state.labels.length&&!self;i++){
  const [wi,si]=state.labels[i],a=model.words[wi];
  for(let j=0;j<i&&!self;j++){
   const [wj,sj]=state.labels[j],b=model.words[wj]; if(si===sj||a.center!==b.center)continue;
   for(let k=0;k<=Math.min(a.prefix.length,b.prefix.length);k++){
    if(k>0&&a.prefix[a.prefix.length-k]!==b.prefix[b.prefix.length-k])break;
    checks++;const u=ix.get(key(a.prefix.slice(0,a.prefix.length-k))),v=ix.get(key(b.prefix.slice(0,b.prefix.length-k)));
    if(u===undefined||v===undefined)throw Error("Missing trie prefix");
    const id=Math.min(u,v)+":"+Math.max(u,v),w=["conditional_label_common_suffix",i,j,k];
    if(u===v){self={u,w};break;}if(!seen.has(id)){edges.push({u,v,w});seen.add(id);matches++;}
   }
  }
 }
 return {graph:{...graph,edges},cursor:state.labels.length,checks,added:matches,self};
}