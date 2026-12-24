const encodeWord=p=>p.reduce((a,x)=>19*a+x,0);
const decodeWord=n=>{const p=[0,0,0,0];for(let i=3;i>=0;i--){p[i]=n%19;n=Math.floor(n/19);}return p;};
const bits=a=>a.reduce((n,b,i)=>n+(b<<i),0);
const unpackBits=n=>[0,1,2,3,4].map(i=>(n>>i)&1);
export function pack(r){const meta={...r};delete meta.graph;delete meta.queue;return{schema:"p196-r91-lossless-port-graph-v1",meta,nodes:Object.values(r.graph).map(v=>[encodeWord(v.target),v.depth,v.minimum_admissible_width,v.rows.map(x=>[encodeWord(x.source),x.carry,bits(x.low),bits(x.back)])]),queue:r.queue.map(x=>[encodeWord(x.p),x.depth])};}
export function unpack(x){const graph={};for(const[id,depth,width,rr]of x.nodes){const target=decodeWord(id),rows=rr.map(([s,carry,l,b])=>({source:decodeWord(s),carry,low:unpackBits(l),back:unpackBits(b)}));const sources=Array.from(new Set(rows.map(z=>z.source.join(","))));graph[target.join(",")]={target,minimum_admissible_width:width,depth,rows,sources};}return{...x.meta,graph,queue:x.queue.map(([id,depth])=>({p:decodeWord(id),depth}))};}
