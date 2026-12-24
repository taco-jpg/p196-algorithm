function prependNongrowthHistory(record,stateLimit=1000,edgeLimit=20000) {
 const initialBase=JSON.stringify({states:record.growth.map(g=>[0,g,g]),route:1});
 let current=[{base:initialBase,low:0,high:0}],totalEdges=0,limited=false;const stages=[];
 for(const stage of record.stages){
  if(!stage.complete)break;
  const byFrom=new Map();
  for(let e=0;e<stage.edges.length;e++){const edge=stage.edges[e];if(!byFrom.has(edge.from))byFrom.set(edge.from,[]);byFrom.get(edge.from).push({edge,index:e});}
  const next=new Map(),edges=[];
  for(const n of current)for(const {edge,index} of byFrom.get(n.base)||[])for(let x=0;x<=18;x++)for(let h=0;h<=1;h++){
   if(limited)continue;
   if(Math.floor((x+h)/10)!==n.high)continue;
   if((x+n.low)%10+(x+h)%10!==edge.coefficients[0])continue;
   const target={base:edge.to,low:Math.floor((x+n.low)/10),high:h},key=JSON.stringify(target);
   if(!next.has(key)){if(next.size>=stateLimit){limited=true;continue;}next.set(key,target);}
   if(totalEdges>=edgeLimit){limited=true;continue;}
   totalEdges++;edges.push({from:JSON.stringify(n),to:key,preceding_coefficient:x,original_edge_index:index});
  }
  current=[...next.values()];stages.push({width:stage.width,states:current,edges,complete:!limited});
  if(limited||!current.length)break;
 }
 return {status:"COMPUTATIONAL_EDGE_JOIN_PENDING_LEAN",m:record.m,b:record.b,stateLimit,edgeLimit,totalEdges,limited,exhausted:!limited&&current.length===0,
   original_ten_layer_prefix_recomputed:false,original_checkpoint:"55ef5993d1cd4e759473e74a7af70b6b4082ac0e",stages,
   meaning:"Prepend the SAME genuine nongrowth predecessor S→R supplied by previous_nine_nine_eleven. Join only exact retained ten-layer edges; all eleven original rows remain coupled."};
}