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


function exploreZeroFour(oldGraph, rootQuery) {
 const graph={},queue=[{p:rootQuery.root,depth:0}],seen=new Set([rootQuery.root.join(",")]),boundary=[];
 let cursor=0,reused=0,newQueries=0;
 const minWidth=p=>{for(let w=4;w<=8;w++){let ok=true;for(let i=0;i<4;i++){const j=w-1-i;if(j<4&&p[i]!==p[j])ok=false;if(j===i&&p[i]%2)ok=false;}if(ok)return w;}throw Error("width");};
 while(cursor<queue.length&&Object.keys(graph).length<2000){
  const row=queue[cursor++],key=row.p.join(",");
  if(row.depth>=12){boundary.push({key,reason:"depth"});continue;}
  const width=minWidth(row.p);if(width===4){boundary.push({key,reason:"short-width"});continue;}
  let rows;if(key===rootQuery.root.join(","))rows=rootQuery.rows;
  else if(oldGraph[key]){rows=oldGraph[key].rows;reused++;}
  else{rows=predecessors(row.p);newQueries++;}
  const sources=[...new Set(rows.map(x=>x.source.join(",")))];
  graph[key]={target:row.p,minimum_admissible_width:width,depth:row.depth,rows,sources,reused:!!oldGraph[key]};
  for(const s of sources)if(!seen.has(s)){seen.add(s);queue.push({p:s.split(",").map(Number),depth:row.depth+1});}
 }
 const active=new Set(),done=new Map(),stack=[],cycles=[];
 function visit(k){if(active.has(k)){cycles.push(stack.slice(stack.indexOf(k)).concat(k));return null;}if(done.has(k))return done.get(k);if(!graph[k])return null;active.add(k);stack.push(k);let h=0;for(const s of graph[k].sources){const z=visit(s);if(z===null)h=null;else if(h!==null)h=Math.max(h,z+1);}stack.pop();active.delete(k);done.set(k,h);return h;}
 const rank=visit(rootQuery.root.join(","));
 return {status:"COMPUTATIONAL_ONLY",scope:"17109 necessary local four-prefix inverse; all rows retain predecessor low/high ports; unresolved widths explicit",root:rootQuery.root,graph,queue,cursor,reusedFourQueries:reused,newFourQueries:newQueries+1,originalRootQueryReused:true,maxDepth:12,maxExpanded:2000,boundary,unexpanded:queue.filter(x=>!graph[x.p.join(",")]),rank,cycles};
}
