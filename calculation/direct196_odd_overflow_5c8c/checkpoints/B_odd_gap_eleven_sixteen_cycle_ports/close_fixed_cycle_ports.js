function closeFixedCycleSixteenthPorts(pump,exploration,row0){
 const cycle=pump.cycle,word=cycle.map(e=>e.inputs[14]),n=cycle.length;
 if(n!==32||row0.h!==0||row0.count!==4||row0.offset!==64)throw Error("fixed cycle/input scope");
 const row=exploration.results.find(r=>r.growth===0),roots=[];
 for(const code of[64,67]){
  const loop=row.cycles.find(x=>x.from===code).paths.find(x=>x.code===code);
  const suffix=row.terminals.find(x=>x.from===code).paths[0];
  for(let j=0;j<n;j++)roots.push({id:4*j+loop.states[j]-64,phase:j,state16:loop.states[j],cycleStartCode:code,rotation:j,originalRootIndex:roots.length,vertex:4*cycle[j].from+loop.states[j]-64,loop,suffix});
 }
 const incoming=Array.from({length:n*4},()=>[]),edges=[];
 for(let j=0;j<n;j++)for(let c=0;c<4;c++)row0.table[c][word[j]].forEach((a,choice)=>{
  const edge={from:4*j+c,to:4*((j+1)%n)+a.next,phase:j,state16:64+c,nextState16:64+a.next,input:a.input,rowChoice:choice};
  incoming[edge.to].push(edge);edges.push(edge);
 });
 const records=new Map(),queue=[];
 for(const root of roots)if(!records.has(root.id)){records.set(root.id,{depth:0,parent:null,edge:null,rootIndex:root.originalRootIndex});queue.push(root.id);}
 for(let p=0;p<queue.length;p++){const next=records.get(queue[p]);for(const edge of incoming[queue[p]])if(!records.has(edge.from)){
  records.set(edge.from,{depth:next.depth+1,parent:edge.to,edge,rootIndex:next.rootIndex});queue.push(edge.from);
 }}
 const ports=queue.map(id=>{const r=records.get(id),route=[];let at=id;while(records.get(at).parent!==null){const q=records.get(at);route.push(q.edge);at=q.parent;}const root=roots[r.rootIndex],phase=Math.floor(id/4);
  if(at!==root.id)throw Error("saved route root");
  return{id,phase,state16:64+id%4,vertex15:cycle[phase].from,vertex:4*cycle[phase].from+id%4,steps:route.length,route,originalRootIndex:r.rootIndex,originalRoot:{id:root.id,vertex:root.vertex,rotation:root.rotation,cycleStartCode:root.cycleStartCode},exitColumns:route.length+(root.rotation===0?0:n-root.rotation)+pump.suffix.length};
 });
 const histogram={};for(const p of ports)histogram[p.steps]=(histogram[p.steps]||0)+1;
 return{schema:"p196.sixteenth-fixed-cycle-ports.v1",status:"COMPUTATIONAL_CERTIFICATE_LEAN_PENDING",growth:0,cycleColumns:n,scope:"Only the fixed 32-column fifteen-row cycle plus one nongrowing older row. No entry path, complete sixteen-row graph, ordinary realization, or196 conclusion.",originalRoots:roots.length,originalUniqueRoots:new Set(roots.map(r=>r.id)).size,vertices:n*4,edgeCount:edges.length,coaccessible:ports.length,complete:ports.length===n*4,maximumBridge:Math.max(...ports.map(p=>p.steps)),bridgeHistogram:histogram,cycleWord:word,edges,ports};
}
