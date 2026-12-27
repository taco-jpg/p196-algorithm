"use strict";
const G=JSON.parse(graphText);
const encode=s=>s.slice(0,27),key=s=>s.join(",");
const unique=xs=>[...new Map(xs.map(s=>[key(s),s])).values()];
const seeds=unique(G.seeds.map(i=>encode(G.states[i])));
const edges=[];
for(let depth=0;depth<2;depth++){
 const m=new Map();
 for(const[u,v]of G.edges)if(G.depth[u]===depth&&G.depth[v]===depth+1){
  const a=encode(G.states[u]),b=encode(G.states[v]);
  m.set(key(a)+"|"+key(b),[a,b]);
 }
 edges.push([...m.values()]);
}
const terminals=unique(edges[1].map(x=>x[1]));
return JSON.stringify({schema:"saved_graph_core_projection_v1",source_graph:input.graph_pin,
 qualification:"A lossless deduplication of the saved first-nine-row witness coordinates; no new transitions or model search.",
 names:G.names.slice(0,9),state_encoding:"nine triples: coefficient,next-low,next-reflected",
 seeds,first_edges:edges[0],second_edges:edges[1],terminals},null,2)+"\n";