function enumerateMirroredSeventeenNineLocal() {
  const actual_assignments=[];
  for(let a=0;a<=18;a++)for(let innerA=0;innerA<=1;innerA++){
    if(Math.floor((a+innerA)/10)!==1)continue;
    const e=a%10;
    for(let innerE=0;innerE<=1;innerE++){
      const eb=Math.floor((e+innerE)/10),el=Math.floor((e+1)/10),u=(e+1)%10+7+eb;
      for(let eta=0;eta<=1;eta++)for(let theta=0;theta<=1;theta++)for(let phi=0;phi<=1;phi++){
        if(Math.floor((u+eta)/10)!==1)continue;
        const t=u%10+(u+eta)%10;
        if(Math.floor((t+theta)/10)!==0)continue;
        const r=(t+1)%10+(t+theta)%10;
        if(Math.floor((r+phi)/10)!==1)continue;
        const q=r%10+(r+phi)%10;
        actual_assignments.push({a,e,u,t,r,q,innerA,innerE,eb,el,eta,theta,phi,an:Math.floor(a/10),un:Math.floor(u/10),tn:Math.floor((t+1)/10),rn:Math.floor(r/10)});
      }
    }
  }
  const unique=rows=>[...new Map(rows.map(x=>[JSON.stringify(x),x])).values()];
  const all_scalar_rows=unique(actual_assignments.map(({u,t,r,q,eta,theta,phi,un,tn,rn})=>({u,t,r,q,eta,theta,phi,un,tn,rn})));
  const profiles=unique(actual_assignments.map(({a,e,u,eb,el,an,un})=>({a,e,u,eb,el,an,un})));
  return {schema:"p196-mirrored-seventeen-nine-local-implication-v1",status:"COMPUTATIONAL_LOCAL_IMPLICATION_NOT_ORBIT_MEMBERSHIP",input:"Actual A previous9/back1/nextlow0/next reflected1 and E previous17/back1/nextlow1; UTR next low010/back101; all newly exposed inner carry bits bounded1.",constraints:"Actual A reflection and output; E reflection and output; all three nongrowth row emissions and reflected carries. No global history realizability asserted.",assignments:actual_assignments.length,distinct_rows:all_scalar_rows.length,profiles,selected_q_rows:all_scalar_rows.filter(x=>[9,10,11,14].includes(x.q)),all_scalar_rows,actual_assignments};
}
