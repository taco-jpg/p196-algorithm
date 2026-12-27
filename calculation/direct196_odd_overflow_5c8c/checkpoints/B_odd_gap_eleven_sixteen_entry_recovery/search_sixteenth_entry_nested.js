function searchSixteenthEntry(base,extra,index13,T14,index14,T15,T16,good15even,good15odd,roots,known,progress,maxDepth,maxStates){
 const B=makeTwelveBitTools(),good0=B.unhex(good15even),good1=B.unhex(good15odd),R13=thirteenReverseExtra(extra),R14=reverseSingleRow(T14),R15=reverseSingleRow(T15),R16=reverseSingleRow(T16),target=new Map(known.map(x=>[x.vertex,x]));
 const P=progress||{queue:[],links:[],rootIndices:[],position:0,depth:0,layerEnd:0,counts:[],hits:[]};
 const visited=new Map(P.queue.map((v,i)=>[v,i]));
 if(!P.queue.length){roots.forEach((r,i)=>{if(!visited.has(r.vertex)){visited.set(r.vertex,P.queue.length);P.queue.push(r.vertex);P.links.push([-1]);P.rootIndices.push(i);}});P.layerEnd=P.queue.length;P.counts.push({depth:0,states:P.queue.length});}
 while(P.position<P.queue.length&&P.depth<maxDepth){
  while(P.position<P.layerEnd){
   const currentIndex=P.position,current=P.queue[currentIndex],v15=Math.floor(current/4),c16=current%4,v14=index14.ids[Math.floor(v15/T15.count)],c15=v15%T15.count,c14=v14%T14.count,v13=index13.ids[Math.floor(v14/T14.count)],id9=Math.floor(v13/extra.count),e13=v13%extra.count;
   for(const a of base.incoming[id9])for(const r of R13[a.input][e13]){const ix13=index13.index(a.from*extra.count+r.extra);if(ix13<0)continue;const z=extra.table[r.extra][a.input][r.choice];
    for(const t of R14[z[4]][c14]){const ix14=index14.index(ix13*T14.count+t.before);if(ix14<0)continue;const q14=T14.table[t.before][z[4]][t.choice].input;
     for(const u of R15[q14][c15]){const prior15=ix14*T15.count+u.before;if(!B.has(good0,prior15)&&!B.has(good1,prior15))continue;const q15=T15.table[u.before][q14][u.choice].input;
      for(const s of R16[q15][c16]){const prior=4*prior15+s.before;if(visited.has(prior))continue;const index=P.queue.length;visited.set(prior,index);P.queue.push(prior);P.links.push([currentIndex,a.edge,r.choice,t.choice,u.choice,s.choice]);P.rootIndices.push(P.rootIndices[currentIndex]);
       if(target.has(prior)){const path=[];let at=index;while(P.links[at][0]>=0){const link=P.links[at],next=link[0];path.push({from:P.queue[at],to:P.queue[next],baseEdge:link[1],extraChoice:link[2],fourteenChoice:link[3],fifteenChoice:link[4],sixteenChoice:link[5]});at=next;}P.hits.push({known:target.get(prior),rootIndex:P.rootIndices[index],bridge:path,cycleMacroExitColumns:(roots[P.rootIndices[index]].rotation===0?0:32-roots[P.rootIndices[index]].rotation)+12});}
       if(P.queue.length>=maxStates){P.status="CAP";return P;}
      }
     }
    }
   }
   P.position++;
  }
  P.depth++;P.counts.push({depth:P.depth,states:P.queue.length});P.layerEnd=P.queue.length;if(P.hits.length){P.status="FOUND";return P;}
 }
 P.status=P.position===P.queue.length?"CLOSED_NO_PATH":"DEPTH_BOUND";return P;
}
