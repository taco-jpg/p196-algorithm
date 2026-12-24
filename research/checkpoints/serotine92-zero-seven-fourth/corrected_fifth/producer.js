function zeroSevenNextColumn() {
  const low=s=>Math.floor(s/2), high=s=>s%2;
  const first=p=>p%4, second=p=>Math.floor(p/4);
  const out=(x,p,q)=>(x+low(p))%10+(x+high(q))%10;
  const edge=(x,p,q)=>{
    const a=first(p),b=first(q),c=second(p),d=second(q);
    const y=out(x,a,b),z=out(y,c,d);
    return Math.floor((x+low(a))/10)===low(b) &&
      Math.floor((x+high(b))/10)===high(a) &&
      Math.floor((y+low(c))/10)===low(d) &&
      Math.floor((y+high(d))/10)===high(c) && z<=9;
  };
  const rows=[];
  for(let x=0;x<19;x++)for(let p=0;p<2;p++) {
    if(Math.floor((x+p)/10)!==1)continue;
    const y=(x+1)%10+(x+p)%10;
    for(let q=0;q<2;q++) {
      if(Math.floor((y+q)/10)!==0)continue;
      const v=y%10+(y+q)%10;
      for(let r=0;r<2;r++) {
        if(Math.floor((v+r)/10)!==0)continue;
        const w=v%10+(v+r)%10;
        for(let e=0;e<2;e++) {
          const label=w%10+Math.floor((w+e)/10);
          const successors=[];
          for(let s=0;s<16;s++)if(edge(label,8,s))successors.push(s);
          if(successors.length)rows.push({x,y,v,w,p,q,r,e,label,successors});
        }
      }
    }
  }
  return {status:"COMPUTATIONAL_ONLY",sourcePrefix:[1,7,10,9],
    incomingHigh:[1,0,0],incomingLow:[1,0,0],incomingProductState:8,
    rows,sourceFifth:[...new Set(rows.map(x=>x.x))],
    qFifth:[...new Set(rows.map(x=>x.w))]};
}
