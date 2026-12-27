(() => {
  const leadRows = [
    [10,1,2,3,0,6,0,9,1],
    [10,1,2,3,1,7,0,10,null],
    [11,0,3,4,0,8,0,11,null],
    [12,1,6,7,1,15,1,9,1],
    [13,0,7,8,0,16,1,10,null],
    [13,0,7,8,1,17,1,11,null],
    [13,1,8,9,0,18,1,12,null]
  ];
  const preRows = [[2,1,5,10],[3,0,6,11],[3,1,7,12],[4,0,8,13],
    [7,0,14,10],[7,1,15,11],[8,0,16,12],[8,1,17,13]];
  const lead = [], pre = [], bad = [];
  let leadDomain = 0, preDomain = 0;
  for (let k=0;k<=14;k++) for(let c=0;c<=1;c++) for(let u=0;u<=1;u++)
  for(let t=0;t<=1;t++) for(let f=0;f<=1;f++) for(let z=0;z<=1;z++){
    leadDomain++;
    const d=(k+1)%10+(k+c)%10, e=Math.floor((d+u)/10),
      r=(d+1)%10+e, x=r%10+(r+t)%10, v=Math.floor((x+f)/10),
      j=(x+1)%10+2+v;
    if(Math.floor((k+c)/10)!==1 || Math.floor((r+t)/10)!==0 ||
       Math.floor((j+z)/10)!==1) continue;
    const row=[k,c,d,r,t,x,v,j,z];
    const matches=leadRows.map((q,i)=>q.every((v,n)=>v===null||v===row[n])?i+1:0).filter(Boolean);
    if(e!==0 || matches.length!==1)bad.push({kind:"leading",k,c,u,t,f,z,d,e,r,x,v,j,matches});
    lead.push({k,c,u,t,f,z,d,e,r,x,v,j,row:matches[0]});
  }
  for(let p=0;p<=9;p++)for(let q=0;q<=1;q++)for(let v=0;v<=1;v++){
    preDomain++;
    const a=p%10+(p+q)%10,e=Math.floor((a+v)/10),k=(a+1)%10+4+e;
    if(Math.floor((p+q)/10)!==0||![10,11,12,13].includes(k))continue;
    const row=[p,q,a,k], matches=preRows.map((r,i)=>r.every((v,n)=>v===row[n])?i+1:0).filter(Boolean);
    if(matches.length!==1)bad.push({kind:"phase46",p,q,v,a,e,k,matches});
    pre.push({p,q,v,a,e,k,row:matches[0]});
  }
  return {method:"Finite JavaScript arithmetic sanity only; not Lean, kernel, word realization, or performance verification.",
    leading_domain:leadDomain,leading_survivors:lead.length,leading_rows:leadRows,
    leading_observed_rows:[...new Set(lead.map(x=>x.row))],
    phase46_domain:preDomain,phase46_survivors:pre.length,phase46_rows:preRows,
    phase46_observed_rows:[...new Set(pre.map(x=>x.row))],bad,lead,pre};
})()
