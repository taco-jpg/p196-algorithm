import fs from "node:fs";
function fourthSccAudit(g) {
  const rows=g.stages[g.stages.length-1], ids=new Map(), nodes=[];
  for(let p=0;p<12;p++)for(const code of rows[p]){ids.set(p+":"+code,nodes.length);nodes.push({phase:p,code});}
  const adj=nodes.map(()=>[]);
  for(let p=0;p<12;p++)for(const[a,b]of g.finalEdges[p])adj[ids.get(p+":"+a)].push(ids.get(((p+1)%12)+":"+b));
  const idx=nodes.map(()=>-1),low=nodes.map(()=>-1),stack=[],on=new Set(),comps=[];let next=0;
  function visit(v){idx[v]=low[v]=next++;stack.push(v);on.add(v);for(const w of adj[v]){if(idx[w]<0){visit(w);low[v]=Math.min(low[v],low[w]);}else if(on.has(w))low[v]=Math.min(low[v],idx[w]);}if(low[v]===idx[v]){const c=[];let w;do{w=stack.pop();on.delete(w);c.push(w);}while(w!==v);comps.push(c);}}
  for(let i=0;i<nodes.length;i++)if(idx[i]<0)visit(i);
  const cyclic=comps.filter(c=>c.length>1||adj[c[0]].includes(c[0])),kept=new Set(cyclic.flat());
  return {classification:"computational graph diagnostic, not a Lean theorem or cap witness",node_count:nodes.length,edge_count:adj.reduce((n,r)=>n+r.length,0),scc_sizes:comps.map(c=>c.length).sort((a,b)=>b-a),cyclic_scc_sizes:cyclic.map(c=>c.length).sort((a,b)=>b-a),additional_removed:nodes.filter((_,i)=>!kept.has(i)),components:comps.map(c=>c.map(i=>nodes[i]))};
}
const graph=JSON.parse(fs.readFileSync(new URL("fourth-graph.json",import.meta.url),"utf8"));
const result=fourthSccAudit(graph);
fs.writeFileSync(new URL("fourth-scc-audit.json",import.meta.url),JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({...result,components:undefined}));
