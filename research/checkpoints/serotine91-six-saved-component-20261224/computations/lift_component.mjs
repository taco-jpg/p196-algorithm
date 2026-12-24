function liftComponent(g5,g6,vertices){
const allowed=new Set(vertices),graph={};let reused=0,fresh=0,rows=0;
for(const v of vertices)for(let s=0;s<19;s++){const k=v+","+s;let r;
if(g6[k]){reused++;r=g6[k].rows.filter(x=>allowed.has(x.source.slice(0,5).join(",")));}
else{fresh++;r=[];for(const a of g5[v].rows){if(!allowed.has(a.source.join(",")))continue;for(let x=0;x<19;x++)for(let b=0;b<2;b++){if(Math.floor((x+b)/10)!==a.back[5])continue;const z=a.carry===0?(x+a.low[5])%10+(x+b)%10:(x+a.low[5])%10+(a.source[4]+a.back[5])%10;if(z===s)r.push({source:a.source.concat(x),carry:a.carry,low:a.low.concat(Math.floor((x+a.low[5])/10)),back:a.back.concat(b)});}}}
graph[k]={target:k.split(",").map(Number),rows:r,sources:[...new Set(r.map(x=>x.source.join(",")))]};rows+=r.length;}
return{scope:"COMPLETE_RESTRICTED_LOCAL_SIX_LIFT_OF_SAVED_31_FIVE_VERTEX_COMPONENT",vertices,graph,reused_cached_six_rows:reused,new_restricted_six_rowsets:fresh,port_rows:rows,new_five_queries:0,new_four_queries:0,new_orbit_steps:0};}
export { liftComponent };
