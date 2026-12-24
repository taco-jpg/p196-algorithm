export function decodePacked(p) {
const word=id=>{const w=[];for(let i=0;i<5;i++){w.unshift(id%19);id=Math.floor(id/19);}return w;};
const bits=n=>Array.from({length:6},(_,i)=>(n>>i)&1);
const graph=Object.fromEntries(p.graph.map(([id,depth,width,rows])=>{
const target=word(id),rs=rows.map(([s,carry,l,b])=>({source:word(s),carry,low:bits(l),back:bits(b)}));
return[target.join(","),{target,minimum_admissible_width:width,depth,rows:rs,sources:[...new Set(rs.map(r=>r.source.join(",")))]}];}));
const {encoding,...rest}=p;
return{...rest,graph,queue:p.queue.map(([id,depth])=>({p:word(id),depth}))};
}
