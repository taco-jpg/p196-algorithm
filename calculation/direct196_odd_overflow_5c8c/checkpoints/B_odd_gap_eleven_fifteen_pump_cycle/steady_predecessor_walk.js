function walkFifteenSteadyPredecessors(base,extra,index13,T14,index14,T15,evenHex,oddHex,startVertex,startParity,limit){
 const B=makeTwelveBitTools(),frontiers=[B.unhex(evenHex),B.unhex(oddHex)],R13=thirteenReverseExtra(extra),R14=reverseSingleRow(T14),R15=reverseSingleRow(T15),vertices=[],edges=[],seen=new Map();let current=startVertex,parity=startParity;
 for(let n=0;n<=limit;n++){
  const key=current+":"+parity;if(seen.has(key))return{complete:true,firstRepeat:{first:seen.get(key),second:n,length:n-seen.get(key),vertex:current,parity},vertices,edges};
  if(n===limit)return{complete:false,limit,vertices,edges,current,parity};
  if(!B.has(frontiers[parity],current))throw Error("steady target membership");seen.set(key,n);vertices.push({vertex:current,parity});
  const old14=index14.ids[Math.floor(current/T15.count)],c15=current%T15.count,c14=old14%T14.count,old13=index13.ids[Math.floor(old14/T14.count)],id9=Math.floor(old13/extra.count),e13=old13%extra.count,prior=frontiers[1-parity];let chosen=null;
  outer:for(const a of base.incoming[id9])for(const r of R13[a.input][e13]){
   const ix13=index13.index(a.from*extra.count+r.extra);if(ix13<0)continue;const z=extra.table[r.extra][a.input][r.choice];
   for(const t of R14[z[4]][c14]){const ix14=index14.index(ix13*T14.count+t.before);if(ix14<0)continue;const q14=T14.table[t.before][z[4]][t.choice].input;
    for(const u of R15[q14][c15]){const v=ix14*T15.count+u.before;if(B.has(prior,v)){chosen={from:v,to:current,baseEdge:a.edge,extraChoice:r.choice,fourteenChoice:t.choice,fifteenChoice:u.choice};break outer;}}
   }
  }
  if(!chosen)throw Error("missing steady predecessor");edges.push(chosen);current=chosen.from;parity=1-parity;
 }
 throw Error("unreachable");
}
