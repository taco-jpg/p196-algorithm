function cachedEighthCoverage(nodes,root,initial,maxDepth){
 const low=w=>{const a=[0];for(const x of w)a.push(Math.floor((x+a.at(-1))/10));return a;};
 const all=[];for(let x=0;x<=18;x++)for(let h=0;h<=1;h++)if([0,1].some(k=>Math.floor((x+k)/10)===h))all.push({x,h});
 const key=s=>s.x*2+s.h,wordKey=w=>w.join(",");
 function lift(source,target,allowed){
  const g=source[0]===9?(target[0]===10?1:target[0]===18?0:-1):source[0]>=10?1:0;
  if(g<0)throw Error("outer9 does not select a mode");
  const l=low(source),out=new Map();
  for(const state of all)for(let k=0;k<2;k++){
   if(Math.floor((state.x+k)/10)!==state.h)continue;
   const image6=g?(source[6]+l[6])%10+(source[5]+Math.floor((source[6]+state.h)/10))%10:(source[6]+l[6])%10+(source[6]+state.h)%10;
   if(image6!==target[6])continue;
   const image7=g?(state.x+l[7])%10+(source[6]+state.h)%10:(state.x+l[7])%10+(state.x+k)%10;
   if(allowed.some(t=>t.x===image7))out.set(key(state),state);
  }
  return [...out.values()];
 }
 let layer=new Map([[wordKey(root),{word:root,states:initial??all}]]),layers=[],open=[],removedEdges=0;
 for(let depth=0;depth<=maxDepth;depth++){
  const next=new Map(),missing=[],closed=[];let edges=0,cut=0;
  for(const [wk,current]of layer){
   const node=nodes[wk];if(!node){missing.push(current);continue;}
   if(node.edges.length===0)closed.push(current);
   for(const pred of node.edges){
    edges++;const states=lift(pred,current.word,current.states);if(!states.length){cut++;continue;}
    const pk=wordKey(pred);if(!next.has(pk))next.set(pk,{word:pred,states:[]});
    const n=next.get(pk),merged=new Map(n.states.map(s=>[key(s),s]));for(const s of states)merged.set(key(s),s);n.states=[...merged.values()];
   }
  }
  removedEdges+=cut;
  layers.push({depth,words:layer.size,states:[...layer.values()].reduce((n,x)=>n+x.states.length,0),cached:[...layer.keys()].filter(k=>nodes[k]).length,missing_words:missing.length,missing_states:missing.reduce((n,x)=>n+x.states.length,0),cached_empty_rows:closed.length,considered_edges:edges,pruned_edges:cut,next_words:next.size});
  open.push(...missing.map(x=>({depth,...x})));
  layer=next;
 }
 return{schema:"P196_CACHED_SEVEN_EIGHTH_COVERAGE_V1",status:"COMPUTATIONAL_CONDITIONAL_COVERAGE_NOT_LEAN_VERIFIED",root,initial:initial??all,max_depth:maxDepth,layers,open_frontier:open,after_boundary:[...layer.values()],removed_edge_visits:removedEdges,inverse_evaluations:0,qualification:"Traverses only literal cached filtered predecessor edges. Missing live rows remain open. Eighth-state projection requires eighth-coordinate room on each physical row; root width>=maxDepth+9 suffices for the extra boundary step reported here. Actual-time application also needs enough clock and the original4194 invariant filter at every time. No all-history/root exclusion or physical realization is asserted."};
}
