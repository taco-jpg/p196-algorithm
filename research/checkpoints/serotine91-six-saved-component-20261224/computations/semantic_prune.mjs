function inspectPruned(graph,roots,rules){
return roots.map(p=>{const queue=[p.join(",")],seen=new Set(queue),boundary=[],cuts=[],empty=[];for(let i=0;i<queue.length;i++){const k=queue[i],w=k.split(",").map(Number),rule=rules.find(r=>r.p.every((v,j)=>w[j]===v));if(rule){cuts.push({word:k,rule:rule.p,required_age:rule.age,accepted:rule.accepted});continue;}const node=graph[k];if(!node){boundary.push(k);continue;}if(!node.sources.length)empty.push(k);for(const s of node.sources)if(!seen.has(s)){seen.add(s);queue.push(s);}}
return{root:p,reachable:seen.size,cut_vertices:cuts,boundary,empty_count:empty.length};});}
export { inspectPruned };
