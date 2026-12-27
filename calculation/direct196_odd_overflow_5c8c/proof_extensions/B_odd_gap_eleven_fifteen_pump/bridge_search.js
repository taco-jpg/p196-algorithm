function bridgeFifteenCycleToKnownPath(base,extra,index13,T14,index14,T15,cycleWalk,knownSkeleton,fullInitial,maxDepth,maxStates){
 const R13=thirteenReverseExtra(extra),R14=reverseSingleRow(T14),R15=reverseSingleRow(T15),cycle=cycleWalk.vertices.slice(cycleWalk.firstRepeat.first,cycleWalk.firstRepeat.second),known=new Map();
 for(const seed of fullInitial.selected)known.set(seed.vertex,{m:5,zeroLength:0,seed});known.set(knownSkeleton.seed.vertex,{m:5,zeroLength:0,seed:knownSkeleton.seed});knownSkeleton.zeroSteps.forEach((e,i)=>known.set(e.to,{m:6+i,zeroLength:i+1}));
 const route=new Map(),queue=[];for(let i=0;i<cycle.length;i++){const v=cycle[i].vertex;route.set(v,{rootIndex:cycleWalk.firstRepeat.first+i,depth:0,edge:null});queue.push(v);}
 let position=0;const counts=[{depth:0,states:queue.length}],hits=[];let depth=0;
 while(position<queue.length&&depth<maxDepth){const stop=queue.length;let added=0;
  while(position<stop){const current=queue[position++],rec=route.get(current),v14=index14.ids[Math.floor(current/T15.count)],c15=current%T15.count,c14=v14%T14.count,v13=index13.ids[Math.floor(v14/T14.count)],id9=Math.floor(v13/extra.count),e13=v13%extra.count;
   for(const a of base.incoming[id9])for(const r of R13[a.input][e13]){const ix13=index13.index(a.from*extra.count+r.extra);if(ix13<0)continue;const z=extra.table[r.extra][a.input][r.choice];
    for(const t of R14[z[4]][c14]){const ix14=index14.index(ix13*T14.count+t.before);if(ix14<0)continue;const q14=T14.table[t.before][z[4]][t.choice].input;
     for(const u of R15[q14][c15]){const v=ix14*T15.count+u.before;if(route.has(v))continue;const edge={from:v,to:current,baseEdge:a.edge,extraChoice:r.choice,fourteenChoice:t.choice,fifteenChoice:u.choice},entry={rootIndex:rec.rootIndex,depth:rec.depth+1,edge};route.set(v,entry);queue.push(v);added++;
      if(known.has(v)){const k=known.get(v),path=[];let p=v;while(route.get(p).edge){path.push(route.get(p).edge);p=route.get(p).edge.to;}hits.push({vertex:v,...k,bridge:path,cycleVertex:p,cycleWalkIndex:rec.rootIndex,baseM:k.m+path.length+rec.rootIndex});}
      if(queue.length>=maxStates)return{status:"CAP",depth:depth+1,counts,hits,visited:queue.length};
     }
    }
   }
  }
  depth++;counts.push({depth,added,states:queue.length});if(hits.length)return{status:"FOUND",counts,hits,visited:queue.length};
 }
 return{status:"NO_HIT_WITHIN_BOUND",counts,hits,visited:queue.length};
}
