function searchSixteenthEntryPacked(base,extra,index13,T14,index14,T15,T16,good15even,good15odd,roots,known,progress,maxDepth,maxStates){
 const B=makeTwelveBitTools(),good0=B.unhex(good15even),good1=B.unhex(good15odd),R13=thirteenReverseExtra(extra),R14=reverseSingleRow(T14),R15=reverseSingleRow(T15),R16=reverseSingleRow(T16),target=new Map(known.map(x=>[x.vertex,x]));
 const P=progress||{rootVertices:roots.map(r=>r.vertex),schema:"sixteenth-entry-cycle-ports-v2",records:{count:0,blocks:[]},position:0,depth:0,layerEnd:0,counts:[],hits:[]};
 if(P.schema!=="sixteenth-entry-cycle-ports-v2")throw Error("packed search schema");
 if(JSON.stringify(P.rootVertices)!==JSON.stringify(roots.map(r=>r.vertex)))throw Error("packed root identity");
 const records=makePackedSearchRecords(P.records),ambient=index14.ids.length*T15.count*T16.count,visited=new Uint8Array(Math.ceil(ambient/8));
 for(let i=0;i<records.count;i++){const v=records.vertex(i);if(v>=ambient||!B.add(visited,v))throw Error("invalid saved vertex");}
 function finish(status){P.status=status;P.records=records.exportBlocks();return P;}
 function capture(index){const vertex=records.vertex(index),entry=target.get(vertex);if(!entry||P.hits.some(h=>h.known.vertex===vertex))return false;const path=[];let at=index;while(records.parent(at)>=0){const next=records.parent(at),c=records.choices(at);path.push({from:records.vertex(at),to:records.vertex(next),baseEdge:c[0],extraChoice:c[1],fourteenChoice:c[2],fifteenChoice:c[3],sixteenChoice:c[4]});at=next;}
  const rootIndex=records.root(index),root=roots[rootIndex];if(!root||root.vertex!==records.vertex(at))throw Error("root binding");
  P.hits.push({known:entry,rootIndex,bridge:path,cycleMacroExitColumns:(root.prelude?root.prelude.length:0)+(root.rotation===0?0:32-root.rotation)+12});return true;
 }
 if(!records.count){roots.forEach((r,i)=>{if(r.vertex>=ambient)throw Error("root range");if(B.add(visited,r.vertex))records.append(r.vertex,-1,[0,0,0,0,0],i);});P.layerEnd=records.count;P.counts.push({depth:0,states:records.count});}
 for(let i=0;i<records.count;i++)if(target.has(records.vertex(i))&&capture(i))return finish("FOUND");
 if(P.hits.length)return finish("FOUND");
 if(records.count>=maxStates&&P.position<records.count)return finish("CAP");
 while(P.position<records.count&&P.depth<maxDepth){
  while(P.position<P.layerEnd){
   const currentIndex=P.position,current=records.vertex(currentIndex),v15=Math.floor(current/4),c16=current%4,v14=index14.ids[Math.floor(v15/T15.count)],c15=v15%T15.count,c14=v14%T14.count,v13=index13.ids[Math.floor(v14/T14.count)],id9=Math.floor(v13/extra.count),e13=v13%extra.count;
   for(const a of base.incoming[id9])for(const r of R13[a.input][e13]){const ix13=index13.index(a.from*extra.count+r.extra);if(ix13<0)continue;const z=extra.table[r.extra][a.input][r.choice];
    for(const t of R14[z[4]][c14]){const ix14=index14.index(ix13*T14.count+t.before);if(ix14<0)continue;const q14=T14.table[t.before][z[4]][t.choice].input;
     for(const u of R15[q14][c15]){const prior15=ix14*T15.count+u.before;if(!B.has(good0,prior15)&&!B.has(good1,prior15))continue;const q15=T15.table[u.before][q14][u.choice].input;
      for(const s of R16[q15][c16]){const prior=4*prior15+s.before;if(B.has(visited,prior))continue;if(prior>=ambient)throw Error("edge range");
       const index=records.append(prior,currentIndex,[a.edge,r.choice,t.choice,u.choice,s.choice],records.root(currentIndex));B.add(visited,prior);
       if(capture(index))return finish("FOUND");
       if(records.count>=maxStates)return finish("CAP");
      }
     }
    }
   }
   P.position++;
  }
  P.depth++;P.counts.push({depth:P.depth,states:records.count});P.layerEnd=records.count;
 }
 return finish(P.position===records.count?"CLOSED_NO_PATH":"DEPTH_BOUND");
}

