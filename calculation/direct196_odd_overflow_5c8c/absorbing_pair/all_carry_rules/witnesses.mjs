export function retainedCyclesAndWitnesses(cycleCases,guardedCases,cachedEntries) {
 const cache=new Map(cachedEntries),out=[];
 function edgeRecord(nodes,from,to,j){const e=cache.get(nodes[from].state)[j];return {from_state:nodes[from].state,to_state:nodes[to].state,from_mask:nodes[from].mask,to_mask:nodes[to].mask,cached_edge_index:j,coefficients:e.coefficients};}
 for(const c of cycleCases){
  const colour=new Map(),pred=new Map();let found=null;
  outer:for(let root=0;root<c.nodes.length;root++)if(!colour.has(root)){
   const stack=[[root,0]];colour.set(root,1);
   while(stack.length){
    const frame=stack.at(-1),u=frame[0];if(frame[1]===c.edges[u].length){colour.set(u,2);stack.pop();continue;}
    const e=c.edges[u][frame[1]++],v=e.to;
    if(!colour.has(v)){pred.set(v,{from:u,to:v,edge:e.edge});colour.set(v,1);stack.push([v,0]);}
    else if(colour.get(v)===1){
     const chain=[];let at=u;while(at!==v){const p=pred.get(at);chain.push(p);at=p.from;}
     found=chain.reverse().concat([{from:u,to:v,edge:e.edge}]);break outer;
    }
   }
  }
  const g=guardedCases.find(g=>g.m===c.m&&g.b===c.b),witnesses=[];
  for(const [kind,arr]of [["unknown_mask7",g.unknown_records.filter(n=>n.mask===7)],["cut23_mask7",g.boundary_records.filter(n=>n.mask===7)]]){
   if(!arr.length)continue;const leaf=arr[0],path=[];let at=leaf.index;
   while(g.nodes[at].parent!==null){const n=g.nodes[at];path.push(edgeRecord(g.nodes,n.parent,at,n.edge));at=n.parent;}
   witnesses.push({kind,seed_index:g.nodes[at].seed_index,seed_state:g.nodes[at].state,seed_mask:g.nodes[at].mask,seed_depth:g.nodes[at].depth,final_depth:leaf.depth,path:path.reverse(),final_state:leaf.state,final_mask:leaf.mask,final_status:leaf.status});
  }
  let loop=null;
  if(found){
   let at=found[0].from;const prefix=[];while(c.nodes[at].parent!==null){const n=c.nodes[at];prefix.push(edgeRecord(c.nodes,n.parent,at,n.edge));at=n.parent;}
   loop={mask:c.nodes[found[0].from].mask,seed_index:c.nodes[at].seed_index,path_from_seed:prefix.reverse(),cycle:found.map(e=>edgeRecord(c.nodes,e.from,e.to,e.edge))};
  }
  out.push({m:c.m,b:c.b,mask7_cycle:c.observed_mask7_cycle,any_saved_cycle:loop!==null,cycle_witness:loop,open_witnesses:witnesses});
 }
 return out;
}

export function findOpenMask7Exit(cycleCase,loop,cachedEntries) {
 const c=cycleCase,cache=new Map(cachedEntries),start=c.nodes.findIndex(n=>n.state===loop.cycle[0].from_state&&n.mask===loop.mask);
 const queue=[start],previous=new Map([[start,null]]);let target=null;
 for(let i=0;i<queue.length;i++){
  const u=queue[i];if(c.nodes[u].mask===7&&!cache.has(c.nodes[u].state)){target=u;break;}
  for(const e of c.edges[u])if(!previous.has(e.to)){previous.set(e.to,{from:u,edge:e.edge});queue.push(e.to);}
 }
 const path=[];if(target!==null){let at=target;while(at!==start){const p=previous.get(at),e=cache.get(c.nodes[p.from].state)[p.edge];path.push({from_state:c.nodes[p.from].state,to_state:c.nodes[at].state,from_mask:c.nodes[p.from].mask,to_mask:c.nodes[at].mask,cached_edge_index:p.edge,coefficients:e.coefficients});at=p.from;}path.reverse();}
 return {found:target!==null,path,final_state:target===null?null:c.nodes[target].state};
}
