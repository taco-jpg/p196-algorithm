export function fourthColumnCensus() {
  const rows=[];
  for(let A=0; A<=18; A++) for(let b=0; b<=1; b++) for(let ab=0; ab<=1; ab++) {
    if(Math.floor((A+ab)/10)!==b) continue;
    const Z=(A+1)%10+(11+b)%10;
    for(let h=0; h<=1; h++) for(let zb=0; zb<=1; zb++) {
      if(Math.floor((Z+zb)/10)!==h) continue;
      const V=Z%10+(1+h)%10;
      for(let vb=0; vb<=1; vb++) {
        if(Math.floor((V+vb)/10)!==0) continue;
        const T=2*V+1+vb-10*Math.floor((V+1)/10);
        for(let tb=0; tb<=1; tb++) {
          if(Math.floor((T+tb)/10)!==1) continue;
          const S=2*T+tb-10*(Math.floor(T/10)+1);
          for(let sb=0; sb<=1; sb++) {
            if(Math.floor((S+sb)/10)!==1) continue;
            const R=2*S+sb-10*(Math.floor(S/10)+1);
            for(let rb=0; rb<=1; rb++) {
              if(Math.floor((R+rb)/10)!==0) continue;
              if([Z,V,T,S,R].some(x=>x<0||x>18)) continue;
              rows.push({A,b,ab,Z,h,zb,V,vb,T,tb,S,sb,R,rb});
            }
          }
        }
      }
    }
  }
  return rows;
}
