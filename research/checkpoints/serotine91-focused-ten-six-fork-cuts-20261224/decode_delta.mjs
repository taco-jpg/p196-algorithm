export function applySixDelta(base,delta){
const word=id=>{const w=[];for(let i=0;i<6;i++){w.unshift(id%19);id=Math.floor(id/19);}return w;},bits=n=>Array.from({length:7},(_,i)=>(n>>i)&1),graph=JSON.parse(JSON.stringify(base.graph));
for(const [id,depth,width,rs] of delta.new_graph){const target=word(id),rows=rs.map(([s,carry,l,b])=>({source:word(s),carry,low:bits(l),back:bits(b)}));graph[target.join(",")]={target,depth,minimum_admissible_width:width,rows,sources:[...new Set(rows.map(r=>r.source.join(",")))]};}
const queue=base.queue.concat(delta.queue_append.map(([id,depth])=>({p:word(id),depth})));return{...delta.metadata,graph,queue,boundary:queue.map(x=>x.p.join(",")).filter(k=>!graph[k])};}
