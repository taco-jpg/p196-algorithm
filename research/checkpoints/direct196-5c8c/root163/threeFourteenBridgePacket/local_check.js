
function checkThreeFourteenLocal(){
 const div=n=>Math.floor(n/10),mod=n=>n%10,bits=[0,1],rows=[],rejected=[],checks=[];
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 let attempted=0;
 for(const s of[3,12])for(const wf7 of bits)for(let zv=4;zv<=19;zv++)for(const zf8 of bits)for(const yf8 of bits)for(const df8 of bits)for(const xf7 of bits){
  attempted++;
  const t=14,wf6=div(t+wf7),zs=mod(s)+mod(1+div(s+wf6)),zt=mod(t+div(s))+mod(s+wf6);
  const zf7=div(zv+zf8),zf6=div(zt+zf7);
  const ys=mod(zs+1)+mod(zs+zf6),yt=mod(zt+div(zs+1))+mod(zt+zf7);
  const yv=mod(zv+div(zt+div(zs+1)))+mod(zv+zf8);
  const yf7=div(yv+yf8),yf6=div(yt+yf7);
  const ds=mod(ys)+mod(ys+yf6),dt=mod(yt+div(ys))+mod(yt+yf7);
  const dv=mod(yv+div(yt+div(ys)))+mod(yv+yf8);
  const df7=div(dv+df8),df6=div(dt+df7);
  const xs=mod(ds)+mod(5+div(ds+df6)),xt=mod(dt+div(ds))+mod(ds+df6);
  const xv=mod(dv+div(dt+div(ds)))+mod(dt+df7),xf6=div(xt+xf7);
  const r={s,t,zs,zt,zv,ys,yt,yv,ds,dt,dv,xs,xt,xv,wf6,wf7,zf6,zf7,zf8,yf6,yf7,yf8,df6,df7,df8,xf6,xf7};
  const carryValid=[wf6,wf7,zf6,zf7,zf8,yf6,yf7,yf8,df6,df7,df8,xf6,xf7].every(x=>x<=1);
  if(!carryValid||div(xs+xf6)!==1){rejected.push({input:{s,wf7,zv,zf8,yf8,df8,xf7},reason:!carryValid?"DERIVED_CARRY_EXCEEDS_ONE":"ORIGINAL_X_FIFTH_PORT"});continue;}
  rows.push(r);
 }
 const conclusion=r=>r.xs===15&&2<=r.xt&&r.xt<=5&&r.xt<=r.xv&&(r.xt!==2||[2,3,11,12].includes(r.xv));
 check("complete derived scalar input domain4..19",attempted===1024);
 check("every retained row has original SAME reverse equations",rows.every(r=>r.wf6===div(r.t+r.wf7)&&r.zf6===div(r.zt+r.zf7)&&r.zf7===div(r.zv+r.zf8)&&r.yf6===div(r.yt+r.yf7)&&r.yf7===div(r.yv+r.yf8)&&r.df6===div(r.dt+r.df7)&&r.df7===div(r.dv+r.df8)&&r.xf6===div(r.xt+r.xf7)));
 check("all retained rows satisfy full new conclusion",rows.every(conclusion));
 check("both original W sixth alternatives retained",[3,12].every(s=>rows.some(r=>r.s===s)));
 check("all four X seventh alternatives locally retained",[2,3,4,5].every(v=>rows.some(r=>r.xt===v)));
 check("seventh2 keeps exactly four eighth possibilities",JSON.stringify([...new Set(rows.filter(r=>r.xt===2).map(r=>r.xv))].sort((a,b)=>a-b))===JSON.stringify([2,3,11,12]));
 check("seventh2 forces both prior far7 carries zero",rows.filter(r=>r.xt===2).every(r=>r.zf7===0&&r.yf7===0));
 check("seventh2 forces SAME Z eighth4",rows.filter(r=>r.xt===2).every(r=>r.zv===4));
 check("seventh2 retains Y eighth8or9 and D eighth17or18or9",rows.filter(r=>r.xt===2).every(r=>[8,9].includes(r.yv)&&[9,17,18].includes(r.dv)));
 return {schema:"p196.u0-three-fourteen.local-check.v1",status:checks.every(x=>x.pass)?"PASS_NEW_LOCAL_ARITHMETIC_ONLY":"FINDINGS",attempted,retained:rows.length,rejected:rejected.length,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,rows,rejected_rows:rejected,
  scope:"Fresh enumeration of this new scalar signature only. From zf7=(zv+zf8)/10 and zf7<=1 follows zv<=19; the scalar supplies4<=zv. The W eighth equation is projected to that lower bound, so some retained rows need not admit a full physical lift. All other displayed forward/reverse equations and the original X fifth port are retained. No old finite graph, actual orbit, provider proof, or native action is executed."};
}
return checkThreeFourteenLocal;
