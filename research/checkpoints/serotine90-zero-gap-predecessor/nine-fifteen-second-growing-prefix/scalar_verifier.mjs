function verifySecondGrowthScalars() {
  const ng=(low,high,out)=>{const z=[];for(let x=0;x<=18;x++)for(let n=0;n<=1;n++)if(Math.floor((x+n)/10)===high&&((x+low)%10+(x+n)%10)===out)z.push({x,n});return z;};
  const grow=(prev,low,out)=>{const z=[];for(let x=0;x<=18;x++)for(let h=0;h<=1;h++)for(let n=0;n<=1;n++)if(Math.floor((x+n)/10)===h&&((x+low)%10+(prev+h)%10)===out)z.push({x,h,n});return z;};
  const d={
    a1:ng(0,0,4),
    q1:grow(10,1,2),
    r1_by_q1:{one:ng(0,0,1),ten:ng(0,0,10)},
    s1_by_r1:{zero:ng(0,1,0),five:ng(0,1,5)},
    t1_by_s1:{ten:grow(11,1,10),twelve:grow(11,1,12)},
    a2:ng(0,0,17),
    q2:grow(1,0,8),
    r2_by_q2:{seven:ng(0,1,7),sixteen:ng(0,1,16)},
    s2_by_r2:{thirteen:ng(1,0,13),eighteen:ng(1,0,18)},
    t2_by_previous:{eight_six:grow(8,0,6),eight_eight:grow(8,0,8),seventeen_six:grow(17,1,6),seventeen_eight:grow(17,1,8)},
    a3:ng(0,1,14),
    q3_output_bounds:[]
  };
  for(let digit=0;digit<=9;digit++)for(let high=0;high<=1;high++)d.q3_output_bounds.push({digit,high,out:digit+(16+high)%10});
  const checks=[
    ["a1=2/high2=0",d.a1.length===1&&d.a1[0].x===2&&d.a1[0].n===0],
    ["q1=1/high1=0 or10/high1=1",d.q1.every(z=>(z.x===1&&z.h===0)||(z.x===10&&z.h===1))&&d.q1.length===4],
    ["r1 correlation",JSON.stringify(d.r1_by_q1)==='{"one":[{"x":0,"n":1}],"ten":[{"x":5,"n":0}]}'],
    ["s1 correlation",JSON.stringify(d.s1_by_r1)==='{"zero":[{"x":10,"n":0}],"five":[{"x":12,"n":1}]}'],
    ["tG11 excludes s1=12",d.t1_by_s1.twelve.length===0],
    ["remaining t1=8 or17",d.t1_by_s1.ten.length===4&&d.t1_by_s1.ten.every(z=>(z.x===8&&z.h===0)||(z.x===17&&z.h===1))],
    ["a2=8/high3=1",d.a2.length===1&&d.a2[0].x===8&&d.a2[0].n===1],
    ["q2=7/high2=0 or16/high2=1",d.q2.length===4&&d.q2.every(z=>(z.x===7&&z.h===0)||(z.x===16&&z.h===1))],
    ["r2 correlation",JSON.stringify(d.r2_by_q2)==='{"seven":[{"x":13,"n":1}],"sixteen":[{"x":18,"n":0}]}'],
    ["s2 correlation",JSON.stringify(d.s2_by_r2)==='{"thirteen":[{"x":6,"n":0}],"eighteen":[{"x":8,"n":1}]}'],
    ["delayed t excludes s2=6",d.t2_by_previous.eight_six.length===0&&d.t2_by_previous.seventeen_six.length===0],
    ["a3=17/high4=0",d.a3.length===1&&d.a3[0].x===17&&d.a3[0].n===0],
    ["q2=16 growing output cannot17",d.q3_output_bounds.every(z=>z.out<=16)&&Math.max(...d.q3_output_bounds.map(z=>z.out))===16]
  ].map(([name,pass])=>({name,pass}));
  if(checks.some(c=>!c.pass))throw Error(JSON.stringify(checks.filter(c=>!c.pass)));
  return {schema:"p196-outer-five-second-growth-new-local-scalars-v1",status:"COMPUTATIONAL_SOURCE_SUPPORT_NATIVE_PENDING",checks,data:d,scope:"Independent bounded individual-cell arithmetic for the new proof. No prior state census, orbit-target search, fixed control or accepted proof was executed."};
}

function verifySecondGrowthComplete() {
  const base=verifySecondGrowthScalars();
  const ng=(l,h,o)=>{const a=[];for(let x=0;x<=18;x++)for(let n=0;n<=1;n++)if(Math.floor((x+n)/10)===h&&(x+l)%10+(x+n)%10===o)a.push({x,n});return a;};
  const g=(prev,l,o)=>{const a=[];for(let x=0;x<=18;x++)for(let h=0;h<=1;h++)for(let n=0;n<=1;n++)if(Math.floor((x+n)/10)===h&&(x+l)%10+(prev+h)%10===o)a.push({x,h,n});return a;};
  const earlier=base.data.t2_by_previous;
  const data={a3:ng(0,1,11),q3:g(16,1,15),r3_by_q3:{eight:ng(1,0,8),seventeen:ng(1,0,17)},s3_by_r3:{three:ng(0,1,3),eight:ng(0,1,8)},t2_cases:[...earlier.eight_eight,...earlier.seventeen_eight].map(z=>({t2:z.x,high2:z.h,high3:z.n})),t3_delayed_bounds:[]};
  for(const z of data.t2_cases)data.t3_delayed_bounds.push({...z,delayed:(z.t2+z.high3)%10,max_output:9+(z.t2+z.high3)%10});
  const checks=[
    ["b3=11 forces a3=15/high4=1",JSON.stringify(data.a3)==='[{"x":15,"n":1}]'],
    ["a3=15 forces q3=8/17",data.q3.length===4&&data.q3.every(z=>(z.x===8&&z.h===0)||(z.x===17&&z.h===1))],
    ["q3 branches force r3=3/8",JSON.stringify(data.r3_by_q3)==='{"eight":[{"x":3,"n":1}],"seventeen":[{"x":8,"n":0}]}'],
    ["r3 branches force s3=11/14",JSON.stringify(data.s3_by_r3)==='{"three":[{"x":11,"n":1}],"eight":[{"x":14,"n":0}]}'],
    ["t2 is0 or9 with high3=1",data.t2_cases.every(z=>z.t2===0||(z.t2===9&&z.high3===1))],
    ["interior t3 output is at most10",data.t3_delayed_bounds.every(z=>z.max_output<=10)],
    ["T=3 boundary mirror index is0",(3+1)-1-3===0]
  ].map(([name,pass])=>({name,pass}));
  if(checks.some(c=>!c.pass))throw Error(JSON.stringify(checks));
  return {schema:"p196-outer-five-second-growth-complete-local-scalars-v1",status:"COMPUTATIONAL_SOURCE_SUPPORT_NATIVE_PENDING",base,extension:{checks,data},total_checks:base.checks.length+checks.length,qualification:"Only new bounded scalar implications are checked; no orbit census, old graph or accepted proof is executed."};
}
