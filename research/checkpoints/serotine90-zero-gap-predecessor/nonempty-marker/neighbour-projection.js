function enumerateMarkerNeighbours() {
  const f = n => Math.floor(n / 10);
  const valid = xs => xs.every(n => n >= 0 && n <= 18);
  const results = {};
  for (const x of [4, 7]) {
    const rows = [];
    for (let A=0; A<=18; A++) for (let B=0; B<=18; B++)
    for (let r=0; r<=1; r++) {
      if (![0,1].some(s => r === f(B+s))) continue;
      const p=f(A), t=f(B+p), u=f(A+r);
      const G=A+x+u-10*p, V=B+A+p+r-10*(t+u);
      if (!valid([G,V])) continue;
      for (let w=0; w<=1; w++) {
        const v=f(V+w), b=f(G+v), c=f(G+1), d=f(V+c);
        const E=G+x+1+b-10*c, F=V+G+c+v-10*(d+b);
        if (!valid([E,F])) continue;
        for (let eta=0; eta<=1; eta++) {
          const delta=f(F+eta), alpha=f(E+delta), a0=f(E), a1=f(F+a0);
          const H=2*x+1+alpha;
          const H1=2*E+delta-10*(a0+alpha);
          const H2=2*F+a0+eta-10*(a1+delta);
          if (!valid([H,H1,H2])) continue;
          for (let theta=0; theta<=1; theta++) {
            const epsilon=f(H2+theta), beta=f(H1+epsilon);
            const b0=f(H), b1=f(H1+b0), b2=f(H2+b1);
            const highH=f(H+beta);
            if (highH !== 1) continue;
            const K=2*H+beta-10*(b0+highH);
            const K1=2*H1+b0+epsilon-10*(b1+beta);
            const K2=2*H2+b1+theta-10*(b2+epsilon);
            if (!valid([K,K1,K2])) continue;
            for (let iota=0; iota<=1; iota++) {
              const zeta=f(K2+iota), gamma=f(K1+zeta);
              const c0=f(K), c1=f(K1+c0), c2=f(K2+c1);
              const highK=f(K+gamma);
              if (highK !== 1) continue;
              const M=2*K+gamma-10*(c0+highK);
              const M1=2*K1+c0+zeta-10*(c1+gamma);
              const M2=2*K2+c1+iota-10*(c2+zeta);
              if (![M,M1,M2].every(n => n>=0 && n<=9)) continue;
              rows.push({x,A,B,r,p,t,u,G,V,w,v,b,c,d,E,F,eta,delta,alpha,a0,a1,
                H,H1,H2,theta,epsilon,beta,b0,b1,b2,
                K,K1,K2,iota,zeta,gamma,c0,c1,c2,M,M1,M2});
            }
          }
        }
      }
    }
    results[x]={rows,sourceNeighbourValues:[...new Set(rows.map(a=>a.A))].sort((a,b)=>a-b),
      nextPairValues:[...new Set(rows.map(a=>a.A+","+a.B))].sort(),
      eNeighbourValues:[...new Set(rows.map(a=>a.E))].sort((a,b)=>a-b)};
  }
  return results;
}
