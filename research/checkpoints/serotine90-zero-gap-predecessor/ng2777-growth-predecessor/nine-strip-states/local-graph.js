function buildNineStripGraph() {
  const start = [9,1,0,0,1,1,0];
  const key = s => s.join(",");
  function step(s, output) {
    const [previous, qLow, qHigh, rLow, rHigh, pLow, pHigh] = s;
    const edges = [];
    for (let x=0;x<=18;x++) for (let qNextHigh=0;qNextHigh<=1;qNextHigh++) {
      if (Math.floor((x+qNextHigh)/10)!==qHigh) continue;
      const r = (x+qLow)%10+(previous+qHigh)%10;
      if (r>18) continue;
      for (let rNextHigh=0;rNextHigh<=1;rNextHigh++) {
        if (Math.floor((r+rNextHigh)/10)!==rHigh) continue;
        const p = (r+rLow)%10+(r+rNextHigh)%10;
        if (p>18) continue;
        for (let pNextHigh=0;pNextHigh<=1;pNextHigh++) {
          if (Math.floor((p+pNextHigh)/10)!==pHigh) continue;
          if ((p+pLow)%10+(p+pNextHigh)%10!==output) continue;
          const next = [x,Math.floor((x+qLow)/10),qNextHigh,
            Math.floor((r+rLow)/10),rNextHigh,Math.floor((p+pLow)/10),pNextHigh];
          edges.push({coefficient:[x,r,p],next});
        }
      }
    }
    return edges;
  }
  const states=[start],seen=new Map([[key(start),0]]),edges=[];
  for(let i=0;i<states.length;i++) {
    const outgoing=step(states[i],9);
    for(const e of outgoing) {
      const k=key(e.next);
      if(!seen.has(k)){seen.set(k,states.length);states.push(e.next);}
      edges.push({from:i,to:seen.get(k),coefficient:e.coefficient});
    }
  }
  const marker=states.flatMap((s,from)=>step(s,4).map(e=>({from,...e})));
  let productive=new Set(marker.map(e=>e.from));
  for(;;){const next=new Set(productive);for(const e of edges)if(productive.has(e.to))next.add(e.from);
    if(next.size===productive.size)break;productive=next;}
  const dead=states.map((_,i)=>i).filter(i=>!productive.has(i));
  return {start,state_format:["previous_q","q_low","q_high","r_low","r_high","p_low","p_high"],
    states,edges,marker,productive:[...productive].sort((a,b)=>a-b),dead};
}

