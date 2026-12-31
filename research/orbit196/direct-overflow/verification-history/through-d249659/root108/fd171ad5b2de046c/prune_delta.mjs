export function pruneExistingFwdW3(graph,initialWord,extraSeeds,root95Seeds){
 const key=w=>w.reduce((a,d)=>19*a+d,1),initial=key(initialWord),nodes=graph.words.map(x=>x.key).sort((a,b)=>a-b),byKey=new Map(graph.words.map(x=>[x.key,x.word])),incoming=new Map(nodes.map(k=>[k,[]]));
 for(const e of graph.edges){if(!incoming.has(e.to))throw Error("edge outside old graph");incoming.get(e.to).push(e);}
 function run(seedWords){
  const seeds=seedWords.map(key);if(new Set(seeds).size!==seeds.length)throw Error("duplicate seed");if(seeds.includes(initial))throw Error("initial seed removed");
  const removed=new Map();for(let i=0;i<seeds.length;i++){const k=seeds[i];if(!byKey.has(k))throw Error("seed absent");removed.set(k,{key:k,word:byKey.get(k),round:0,reason:"accepted_seed",seed:seedWords[i],incoming:incoming.get(k)});}
  const rounds=[];let round=1;
  for(;;round++){
   const next=nodes.filter(k=>k!==initial&&!removed.has(k)&&incoming.get(k).every(e=>removed.has(e.from)));
   if(!next.length)break;
   for(const k of next)removed.set(k,{key:k,word:byKey.get(k),round,reason:"all_existing_predecessors_removed",incoming:incoming.get(k)});
   rounds.push({round,keys:next,words:next.map(k=>byKey.get(k))});
  }
  const residual=nodes.filter(k=>!removed.has(k)),live=new Set(residual);
  const protectedInitial={key:initial,word:byKey.get(initial),retained:live.has(initial)};
  const residualPredecessors=residual.map(k=>({key:k,word:byKey.get(k),incoming:incoming.get(k).filter(e=>live.has(e.from))}));
  if(residualPredecessors.some(r=>r.key!==initial&&r.incoming.length===0))throw Error("not a fixed point");
  return{seeds:seedWords,removed_count:removed.size,residual_count:residual.length,round_count:rounds.length,rounds,removed:[...removed.values()].sort((a,b)=>a.round-b.round||a.key-b.key),residual,protectedInitial,residualPredecessors};
 }
 const onlyNew=run(extraSeeds),combined=run([...extraSeeds,...root95Seeds]),oldRemoved=new Set(onlyNew.removed.map(x=>x.key));
 const delta=combined.removed.filter(x=>!oldRemoved.has(x.key));
 const watched=[[11,0,11],[11,11,0],[5,10,5],[5,15,9],[3,7,7],[12,4,12],[6,2,6],[1,10,11],[5,9,5],[2,9,12],[2,14,12]];
 function watch(stage){const gone=new Map(stage.removed.map(x=>[x.key,x]));return watched.map(word=>{const k=key(word),row=gone.get(k);return{word,key:k,removed:!!row,round:row?.round??null,residual_incoming:row?[]:stage.residualPredecessors.find(x=>x.key===k)?.incoming.map(e=>({source:byKey.get(e.from),innerCarry:e.innerCarry,outerCarry:e.outerCarry}))??[]};});}
 return{schema:"p196.existing-fwdw3-backward-deletion.v1",initial_word:initialWord,initial_key:initial,graph_nodes:nodes.length,graph_edges:graph.edges.length,algorithm:"Synchronous deletion of each noninitial key whose every existing incoming edge starts at an already removed key; initial q100 is retained as a permanent base case.",new_only:onlyNew,combined,combined_delta_after_new_only:delta,watch_new_only:watch(onlyNew),watch_combined:watch(combined),root95_only_closure_computed:false};
}
