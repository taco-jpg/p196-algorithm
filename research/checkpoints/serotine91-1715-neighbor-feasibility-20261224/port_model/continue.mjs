export function continueExplore(state, newMaxDepth, newMaxExpanded) {
function predecessors(target) {
  const rows=[];
  for(const growth of [0,1]){
    const visit=(q,low,back)=>{
      const i=q.length;
      if(i===4){rows.push({source:q,carry:growth,low,back});return;}
      for(let x=i===0?1:0;x<=18;x++)for(let nextBack=0;nextBack<=1;nextBack++){
        if(Math.floor((x+nextBack)/10)!==back[i])continue;
        const nextLow=Math.floor((x+low[i])/10);
        const emitted=growth===0?(x+low[i])%10+(x+nextBack)%10:
          i===0?x%10+1:(x+low[i])%10+(q[i-1]+back[i])%10;
        if(emitted===target[i])visit(q.concat(x),low.concat(nextLow),back.concat(nextBack));
      }
    };
    visit([], [0], [growth]);
  }
  return rows;
}
function minAdmissibleWidth(p){
  for(let width=4;width<=8;width++){
    let ok=true;
    for(let i=0;i<4;i++){const j=width-1-i;
      if(j<4&&p[i]!==p[j])ok=false;
      if(i===j&&p[i]%2!==0)ok=false;
    }
    if(ok)return width;
  }
  throw Error("No admissible width for positive bounded prefix");
}
const graph=JSON.parse(JSON.stringify(state.graph)),roots=state.roots;
const priorQueue=new Map(state.queue.map(row=>[row.p.join(","),row]));
const queue=state.boundary.map(k=>priorQueue.get(k));
const seen=new Set([...Object.keys(graph),...state.boundary]);
const maxDepth=newMaxDepth,maxExpanded=newMaxExpanded;
let cursor=0,expandedCount=Object.keys(graph).length;
while(cursor<queue.length&&expandedCount<maxExpanded){
  const item=queue[cursor++];
  if(item.depth>=maxDepth)continue;
  const key=item.p.join(",");
  if(graph[key])continue;
  const rows=predecessors(item.p);
  const sources=Array.from(new Map(rows.map(r=>[r.source.join(","),r.source])).values());
  graph[key]={target:item.p,minimum_admissible_width:minAdmissibleWidth(item.p),depth:item.depth,rows,sources:sources.map(s=>s.join(","))};
  expandedCount++;
  for(const p of sources){const k=p.join(",");if(!seen.has(k)){seen.add(k);queue.push({p,depth:item.depth+1});}}
}
const boundary=Array.from(seen).filter(k=>!graph[k]);
let nextIndex=0;
const index={},lowIndex={},stack=[],onStack=new Set(),components=[];
function strong(v){
  index[v]=nextIndex;lowIndex[v]=nextIndex++;stack.push(v);onStack.add(v);
  for(const w of graph[v].sources){if(!graph[w])continue;
    if(index[w]===undefined){strong(w);lowIndex[v]=Math.min(lowIndex[v],lowIndex[w]);}
    else if(onStack.has(w))lowIndex[v]=Math.min(lowIndex[v],index[w]);
  }
  if(lowIndex[v]===index[v]){const c=[];let w;do{w=stack.pop();onStack.delete(w);c.push(w);}while(w!==v);components.push(c);}
}
for(const k of Object.keys(graph))if(index[k]===undefined)strong(k);
const cycles=components.filter(c=>c.length>1||graph[c[0]].sources.includes(c[0]));
function reachable(root){const reached=new Set([root]),work=[root];for(let j=0;j<work.length;j++){const node=graph[work[j]];if(!node)continue;for(const k of node.sources)if(!reached.has(k)){reached.add(k);work.push(k);}}
return {nodes:reached.size,boundary:boundary.filter(k=>reached.has(k)),cyclic_components:cycles.filter(c=>c.some(k=>reached.has(k)))};}
return {status:"COMPUTATIONAL_WIDE_PORT_MODEL_ONLY",model_scope:"Necessary local four-column predecessor conditions assuming source width at least4 at each edge. The model omits same-word interior/center realizability; cycles are not actual orbit witnesses.",roots,maxDepth,maxExpanded,graph,queue,cursor,boundary,cycles,root_reports:roots.map(p=>({root:p,first_predecessors:graph[p.join(",")].sources,...reachable(p.join(","))})),expanded:Object.keys(graph).length,seen:seen.size,empty_nodes:Object.values(graph).filter(n=>n.sources.length===0).length,complete:boundary.length===0};

}
