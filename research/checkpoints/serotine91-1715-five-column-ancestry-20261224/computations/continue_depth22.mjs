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

function continueFive22(oldFour,firstFive,prior){
  const fourCache=Object.fromEntries(Object.entries(oldFour).map(([k,v])=>[k,v.rows]));
  let newFourQueries=0,reusedFourQueries=0,reusedFirstFiveQueries=0,newFiveQueries=0;
  const firstCache={};
  for(const r of firstFive.results)for(const x of r.rows){
    const k=x.target.join(",");
    (firstCache[k]??=[]).push({source:x.source,carry:x.growth,low:x.low,back:x.back});
  }
  function minWidth(p){
    for(let n=5;n<=10;n++){
      let ok=true;for(let i=0;i<5;i++){
        const j=n-1-i;
        if(j<5&&p[i]!==p[j])ok=false;
        if(i===j&&p[i]%2!==0)ok=false;
      }
      if(ok)return n;
    }
    throw Error("No finite admissible width");
  }
  function pred5(target){
    const key=target.join(",");
    if(firstCache[key]){reusedFirstFiveQueries++;return firstCache[key];}
    newFiveQueries++;
    const key4=target.slice(0,4).join(",");
    let rr=fourCache[key4];
    if(rr){reusedFourQueries++;}else{rr=predecessors(target.slice(0,4));fourCache[key4]=rr;newFourQueries++;}
    const rows=[];
    for(const r of rr)for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){
      if(Math.floor((x+b)/10)!==r.back[4])continue;
      const emitted=r.carry===0?(x+r.low[4])%10+(x+b)%10:
        (x+r.low[4])%10+(r.source[3]+r.back[4])%10;
      if(emitted!==target[4])continue;
      rows.push({source:r.source.concat(x),carry:r.carry,low:r.low.concat(Math.floor((x+r.low[4])/10)),back:r.back.concat(b)});
    }
    return rows;
  }
  const roots=[];for(let e=1;e<=9;e++)roots.push([1,7,15,10,e]);for(let e=4;e<=11;e++)roots.push([1,7,15,11,e]);
  const queue=prior.queue.map(x=>({p:x.p.slice(),depth:x.depth})),seen=new Set(queue.map(x=>x.p.join(","))),graph=JSON.parse(JSON.stringify(prior.graph)),shortBoundary=prior.shortBoundary.slice();
  const maxDepth=22,maxExpanded=30000;let cursor=queue.findIndex(x=>!graph[x.p.join(",")]); if(cursor<0)cursor=queue.length;
  let expandedCount=Object.keys(graph).length;
  while(cursor<queue.length&&expandedCount<maxExpanded){
    const item=queue[cursor++],key=item.p.join(",");
    if(graph[key])continue;
    if(item.depth>=maxDepth)continue;
    const width=minWidth(item.p);
    if(width===5){if(!shortBoundary.includes(key))shortBoundary.push(key);continue;}
    const rows=pred5(item.p),sources=Array.from(new Set(rows.map(r=>r.source.join(","))));
    graph[key]={target:item.p,minimum_admissible_width:width,depth:item.depth,rows,sources};expandedCount++;
    for(const k of sources)if(!seen.has(k)){seen.add(k);queue.push({p:k.split(",").map(Number),depth:item.depth+1});}
  }
  const boundary=Array.from(seen).filter(k=>!graph[k]);
  function report(root){
    const visited=new Set(),active=new Set();let cycle=false;let longest=0;const frontier=new Set(),empty=new Set();
    const heights={};
    function visit(k){
      if(active.has(k)){cycle=true;return 0;}
      if(visited.has(k))return heights[k]||0;
      visited.add(k);active.add(k);
      let h=0;const node=graph[k];
      if(!node)frontier.add(k);
      else if(!node.rows.length)empty.add(k);
      else for(const s of node.sources)h=Math.max(h,1+visit(s));
      active.delete(k);heights[k]=h;return h;
    }
    longest=visit(root.join(","));
    return {root,nodes:visited.size,cycle,boundary:[...frontier],empty:[...empty],max_path_in_saved_graph:longest,closed_acyclic_empty:!cycle&&frontier.size===0};
  }
  return {status:"COMPUTATIONAL_FIVE_PORT_ANCESTRY_ONLY",continuation_of:"e3b62d734841f19c62f89b1f70c42b14a10f5a15",priorExpanded:prior.expanded,scope:"Necessary local5-column conditions; min-width5 nodes remain explicit unresolved boundaries. Not a physical/orbit exclusion until Lean transport.",roots,maxDepth,maxExpanded,graph,queue,cursor,boundary,shortBoundary,newFourQueries,reusedFourQueries,reusedFirstFiveQueries,newFiveQueries,expanded:Object.keys(graph).length,seen:seen.size,rootReports:roots.map(report),newFourRows:Object.fromEntries(Object.entries(fourCache).filter(([k])=>!oldFour[k]))};
}
