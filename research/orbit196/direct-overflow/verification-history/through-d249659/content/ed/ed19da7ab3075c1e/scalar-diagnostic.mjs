export function run() {
  function ng(x,lo,hi) {
    const a=Math.floor((x+lo)/10), out=[];
    for(let b=0;b<2;b++){
      if(Math.floor((x+b)/10)!==hi)continue;
      const y=2*x+lo+b-10*(a+hi);
      if(0<=y&&y<=18)out.push({x,lo,hi,y,a,b});
    }
    return out;
  }
  const rows=[];
  for(let v=5;v<=9;v++)for(let f=0;f<2;f++)for(let g=0;g<2;g++){
    if(f!==Math.floor((v+g)/10))continue;
    const u=v+4+f;
    for(const e1 of ng(u,0,1))for(const e2 of ng(e1.y,1,0))
    for(const e3 of ng(e2.y,0,0))for(const e4 of ng(e3.y,0,0))
      rows.push({v,u,f,g,edges:[e1,e2,e3,e4]});
  }
  const checks=[
    {name:"nonempty local scalar profile",pass:rows.length>0},
    {name:"all V fifths exactly six",pass:rows.every(r=>r.v===6)},
    {name:"all U fifths exactly ten",pass:rows.every(r=>r.u===10)},
    {name:"all V reverse fourth carries zero",pass:rows.every(r=>r.f===0)},
    {name:"all four NG scalar equations exact",pass:rows.every(r=>r.edges.every(e=>e.y+10*(e.a+e.hi)===2*e.x+e.lo+e.b&&e.a===Math.floor((e.x+e.lo)/10)&&e.hi===Math.floor((e.x+e.b)/10)))}
  ];
  return {schema:"p196.low16840.forced_fifth.scalar.v1",status:"FINITE_SCALAR_EVIDENCE_ONLY",rows,checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,native_actions:0};
}
