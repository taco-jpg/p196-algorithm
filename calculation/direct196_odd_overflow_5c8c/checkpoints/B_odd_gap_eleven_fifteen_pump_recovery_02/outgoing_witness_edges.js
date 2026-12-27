function fifteenOutgoingWitnessEdges(v,base,extra,index13,T14,index14,T15){
 const old14=index14.ids[Math.floor(v/T15.count)],c15=v%T15.count,c14=old14%T14.count,old13=index13.ids[Math.floor(old14/T14.count)],id9=Math.floor(old13/extra.count),e13=old13%extra.count,out=[];
 base.outgoing[id9].forEach(([to,ins],baseEdge)=>extra.table[e13][ins[8]].forEach((z,extraChoice)=>{
  const ix13=index13.index(to*extra.count+z[0]);if(ix13<0)return;
  T14.table[c14][z[4]].forEach((t,fourteenChoice)=>{
   const ix14=index14.index(ix13*T14.count+t.next);if(ix14<0)return;
   T15.table[c15][t.input].forEach((u,fifteenChoice)=>out.push({from:v,to:ix14*T15.count+u.next,baseEdge,extraChoice,fourteenChoice,fifteenChoice,inputs:ins.concat(z.slice(1),[t.input,u.input])}));
  });
 }));return out;
}
