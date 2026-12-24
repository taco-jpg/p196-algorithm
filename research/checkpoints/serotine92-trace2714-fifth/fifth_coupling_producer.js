function trace27FifthCoupling(forwardFourthRows, backwardFourthRows) {
  const low = s => Math.floor(s / 2), high = s => s % 2;
  const first = p => p % 4, second = p => Math.floor(p / 4);
  const out = (x,p,q) => (x + low(p)) % 10 + (x + high(q)) % 10;
  const edge = (x,p,q) => {
    const a=first(p), b=first(q), c=second(p), d=second(q);
    const y=out(x,a,b), z=out(y,c,d);
    return Math.floor((x+low(a))/10)===low(b) &&
      Math.floor((x+high(b))/10)===high(a) &&
      Math.floor((y+low(c))/10)===low(d) &&
      Math.floor((y+high(d))/10)===high(c) && z<=9;
  };
  const starts = forwardFourthRows.filter(f => f.z===2 && f.w===7 &&
    f.passesSharedPath && f.passesPendingIncomingUpper && f.passesPending1716 &&
    [10,11,14].includes(f.d));
  const rows=[];
  for (let index=0;index<starts.length;index++) {
    const f=starts[index], b=backwardFourthRows[f.fourthTraceIndex];
    if(b.d!==f.d || b.g!==f.g)throw Error("Input index mismatch");
    const lowU4=Math.floor((b.d+b.lowU)/10);
    const lowT4=Math.floor((b.e+b.lowT)/10);
    const lowR4=Math.floor((b.f+b.lowR)/10);
    const lowQ4=Math.floor((b.g+f.qLow3)/10);
    for(let u4=0;u4<19;u4++)for(let highU5=0;highU5<2;highU5++) {
      if(Math.floor((u4+highU5)/10)!==b.p)continue;
      const t4=(u4+lowU4)%10+(u4+highU5)%10;
      for(let highT5=0;highT5<2;highT5++) {
        if(Math.floor((t4+highT5)/10)!==b.q)continue;
        const r4=(t4+lowT4)%10+(t4+highT5)%10;
        for(let highR5=0;highR5<2;highR5++) {
          if(Math.floor((r4+highR5)/10)!==b.r)continue;
          const q4=(r4+lowR4)%10+(r4+highR5)%10;
          for(let highQ5=0;highQ5<2;highQ5++) {
            if(Math.floor((q4+highQ5)/10)!==f.qHigh4)continue;
            const s4=(q4+lowQ4)%10+(b.g+f.qHigh4)%10;
            for(const path of f.sharedPaths)for(let nextState=0;nextState<16;nextState++) {
              if(!edge(s4,path[path.length-1],nextState))continue;
              rows.push({start:index,fourthTraceIndex:f.fourthTraceIndex,
                u3:b.d,t3:b.e,r3:b.f,q3:b.g,u4,t4,r4,q4,s4,
                high4:[b.p,b.q,b.r,f.qHigh4],low4:[lowU4,lowT4,lowR4,lowQ4],
                high5:[highU5,highT5,highR5,highQ5],path:[...path,nextState]});
            }
          }
        }
      }
    }
  }
  const summary=[10,11,14].map(u3=>{
    const group=rows.filter(r=>r.u3===u3);
    const bound=x=>u3===10 ? x<=11 : u3===11 ? 1<=x&&x<=12 : 4<=x&&x<=15;
    return {u3,rows:group.length,u4:[...new Set(group.map(r=>r.u4))].sort((a,b)=>a-b),
      afterProvisionalIncoming:group.filter(r=>bound(r.u4)).length,
      provisionalU4:[...new Set(group.filter(r=>bound(r.u4)).map(r=>r.u4))].sort((a,b)=>a-b),
      q4:[...new Set(group.map(r=>r.q4))].sort((a,b)=>a-b)};
  });
  return {status:"COMPUTATIONAL_ONLY",originalEnumerationRepeated:false,
    scope:"Only one additional column of the saved 18 physical shared fourth rows; fourth9 left with owner91.",
    inputRows:starts,rows,summary};
}
