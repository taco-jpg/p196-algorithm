function extendNineForwardRoots(fifthRows) {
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
  const inputs=fifthRows.map((row,index)=>({row,index})).filter(({row:r})=>
    (r.u3===10 && r.u4>=6 && r.u4<=9) ||
    (r.u3===11 && r.u4>=4 && r.u4<=8));
  const rows=[];
  for (const {row:r,index} of inputs) {
    const lows=[r.u4,r.t4,r.r4,r.q4].map((x,i)=>Math.floor((x+r.low4[i])/10));
    for(let u5=0;u5<19;u5++)for(let h=0;h<2;h++) {
      if(Math.floor((u5+h)/10)!==r.high5[0])continue;
      const t5=(u5+lows[0])%10+(u5+h)%10;
      for(let k=0;k<2;k++) {
        if(Math.floor((t5+k)/10)!==r.high5[1])continue;
        const r5=(t5+lows[1])%10+(t5+k)%10;
        for(let j=0;j<2;j++) {
          if(Math.floor((r5+j)/10)!==r.high5[2])continue;
          const q5=(r5+lows[2])%10+(r5+j)%10;
          for(let qh=0;qh<2;qh++) {
            if(Math.floor((q5+qh)/10)!==r.high5[3])continue;
            const s5=(q5+lows[3])%10+(r.q4+r.high5[3])%10;
            for(let next=0;next<16;next++)if(edge(s5,r.path[r.path.length-1],next)) {
              rows.push({fifthRowIndex:index,u3:r.u3,u4:r.u4,u5,t5,r5,q5,s5,
                low5:lows,high5:r.high5,high6:[h,k,j,qh],path:[...r.path,next]});
            }
          }
        }
      }
    }
  }
  const unique=a=>[...new Set(a)].sort((a,b)=>a-b);
  const roots=[[10,6],[10,7],[10,8],[10,9],[11,4],[11,5],[11,6],[11,7],[11,8]];
  const summary=roots.map(([u3,u4])=>{
    const before=inputs.filter(({row:r})=>r.u3===u3 && r.u4===u4);
    const rs=rows.filter(r=>r.u3===u3 && r.u4===u4);
    return {u3,u4,originalFifthRows:before.length,sixthRows:rs.length,u5:unique(rs.map(r=>r.u5)),
      q5:unique(rs.map(r=>r.q5)),endStates:unique(rs.map(r=>r.path[r.path.length-1]))};
  });
  return {status:"COMPUTATIONAL_ONLY",originalFifthEnumerationRepeated:false,
    widthScope:"Necessary constraints for an actual common word of width at least6; physical overlap can further restrict short widths",
    ancestryScope:"Nine roots are conditional on original91 pending eight-cut theorem; no acceptance assumed",
    sourceFifthRowCount:fifthRows.length,inputs,rows,summary};
}
