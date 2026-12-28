function exploreSeventeenColumn24(saved){
 const ports=saved.surviving_future_ports.filter(x=>x.q22===17);
 const predecessors=[...new Map(saved.predecessor_ports.map(x=>[JSON.stringify([x.p23,x.u23,x.a23,x.aa23,x.aa24,x.pp24]),{p23:x.p23,u23:x.u23,a23:x.a23,ah23:x.aa23,ah24:x.aa24,ph24:x.pp24}])).values()];
 const results=[]; let attempts=0, predecessorJoins=0;
 for(const f of ports)for(const p of predecessors){
  if(f.u23!==p.u23)continue;predecessorJoins++;
  for(let a24=0;a24<=18;a24++)for(let ah25=0;ah25<=1;ah25++){
   if(Math.floor((a24+ah25)/10)!==p.ah24)continue;
   const p24=(a24+p.ah23)%10+(p.a23+p.ah24)%10;
   for(let ph25=0;ph25<=1;ph25++){
    if(Math.floor((p24+ph25)/10)!==p.ph24)continue;
    const pl24=Math.floor((p.p23+1)/10);
    const u24=(p24+pl24)%10+(p.p23+p.ph24)%10;
    for(let uh25=0;uh25<=1;uh25++){
     if(Math.floor((u24+uh25)/10)!==f.uh24)continue;
     const t24=(u24+Math.floor(f.u23/10))%10+(u24+uh25)%10;
     for(let th25=0;th25<=1;th25++){
      if(Math.floor((t24+th25)/10)!==f.th24)continue;
      const r24=(t24+Math.floor((f.t23+1)/10))%10+(t24+th25)%10;
      for(let rh25=0;rh25<=1;rh25++){
       if(Math.floor((r24+rh25)/10)!==f.rh24)continue;
       const q24=(r24+Math.floor(f.r23/10))%10+(r24+rh25)%10;
       for(let qh25=0;qh25<=1;qh25++){
        if(Math.floor((q24+qh25)/10)!==f.qh24)continue;
        const b24=(q24+Math.floor((f.q23+1)/10))%10+(f.q23+f.qh24)%10;
        for(let bh25=0;bh25<=1;bh25++){
         if(Math.floor((b24+bh25)/10)!==f.bh24)continue;
         const c24=(b24+Math.floor((f.b23+f.bLow23)/10))%10+(b24+bh25)%10;
         for(let ch25=0;ch25<=1;ch25++){
          if(Math.floor((c24+ch25)/10)!==f.ch24)continue;attempts++;
          const d24=(c24+Math.floor((f.c23+f.cLow23)/10))%10+(c24+ch25)%10;
          if(d24>9)continue;
          results.push({p23:p.p23,u23:f.u23,q23:f.q23,p24,u24,t24,r24,q24,b24,c24,d24,ah23:p.ah23,ah24:p.ah24,a24,ah25,ph24:p.ph24,ph25,uh24:f.uh24,th24:f.th24,rh24:f.rh24,uh25,th25,rh25,qh24:f.qh24,qh25,bh24:f.bh24,bh25,ch24:f.ch24,ch25});
         }
        }
       }
      }
     }
    }
   }
  }
 }
 return {source:"saved current column23 ports only",old_ports:ports.length,old_predecessor_ports:saved.predecessor_ports.length,unique_predecessor_ports:predecessors.length,predecessor_joins:predecessorJoins,column24_future_candidates:attempts,survivors:results};
}
