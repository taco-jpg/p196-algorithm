function inspect(graph){
const keys=Object.keys(graph), index=new Map(keys.map((k,i)=>[k,i])), n=keys.length;
const out=keys.map(k=>[...new Set(graph[k].sources)].filter(q=>index.has(q)).map(q=>index.get(q)));
const rev=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)for(const j of out[i])rev[j].push(i);
const seen=new Uint8Array(n),order=[];
for(let a=0;a<n;a++){if(seen[a])continue;seen[a]=1;const stack=[[a,0]];while(stack.length){const f=stack[stack.length-1];if(f[1]<out[f[0]].length){const b=out[f[0]][f[1]++];if(!seen[b]){seen[b]=1;stack.push([b,0]);}}else{order.push(f[0]);stack.pop();}}}
const comp=new Int32Array(n).fill(-1),parts=[];for(let k=n-1;k>=0;k--){const a=order[k];if(comp[a]>=0)continue;const c=parts.length,p=[],stack=[a];comp[a]=c;while(stack.length){const b=stack.pop();p.push(b);for(const t of rev[b])if(comp[t]<0){comp[t]=c;stack.push(t);}}parts.push(p);}
const cyclic=parts.map((p,i)=>({id:i,nodes:p.map(j=>keys[j])})).filter(p=>p.nodes.length>1||out[index.get(p.nodes[0])].includes(index.get(p.nodes[0])));
return {expanded:n,known_edges:out.reduce((s,x)=>s+x.length,0),components:parts.length,cyclic:cyclic.sort((a,b)=>b.nodes.length-a.nodes.length),node_component:Object.fromEntries(keys.map((k,i)=>[k,comp[i]])),new_inverse_queries:0};}
export { inspect };
