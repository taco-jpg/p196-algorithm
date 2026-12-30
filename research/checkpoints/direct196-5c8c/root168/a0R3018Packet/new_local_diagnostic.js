"use strict";
// New local coefficient checks only. No accepted graph or certificate is recomputed.
const bit=[0,1], digit=Array.from({length:19},(_,i)=>i);
const div=x=>Math.floor(x/10), mod=x=>x%10;
function ng(target) {
 let rows=[{q:[],low:[0],far:[0]}];
 for(const y of target){const out=[];
  for(const s of rows)for(const x of digit)for(const b of bit){
   const lo=s.low.at(-1),hi=s.far.at(-1),a=div(x+lo);
   if(div(x+b)===hi && mod(x+lo)+mod(x+b)===y)
    out.push({q:[...s.q,x],low:[...s.low,a],far:[...s.far,b]});
  } rows=out;
 } return rows;
}
function growing(target) {
 let rows=[];
 for(const x of digit)for(const b of bit)
  if(div(x+b)===1 && 1+mod(x)===target[0])
   rows.push({q:[x],low:[0,div(x)],far:[1,b]});
 for(let i=1;i<target.length;i++){const out=[];
  for(const s of rows)for(const x of digit)for(const b of bit){
   const lo=s.low.at(-1),hi=s.far.at(-1),prev=s.q.at(-1);
   if(div(x+b)===hi && mod(x+lo)+mod(prev+hi)===target[i])
    out.push({q:[...s.q,x],low:[...s.low,div(x+lo)],far:[...s.far,b]});
  }rows=out;
 }return rows;
}
const rHead=[3,0,18,6,10],aHead=[1,10,8,13,4];
const rNG=ng(rHead),rG=growing(rHead),aG=growing(aHead);
const cExtensions=[];
for(const v of bit) {
 const all=ng([10,18,9,3,1+9*v]);
 for(const r of all)cExtensions.push({v,...r});
}
const sixth=[], baseSixth=[];
for(const v of bit)for(const h of bit)
 for(const c of digit)for(const cf of bit) {
  if(div(c+cf)!==v)continue;
  const b=mod(c+1)+mod(c+cf);
  for(const bf of bit) {
   if(div(b+bf)!==h)continue;
   const a=mod(b+v)+mod(1+9*v+h);
   for(const af of bit){
    if(div(a+af)!==1)continue;
    const r=mod(a)+mod(a+af);
    baseSixth.push({v,h,c,cf,b,bf,a,af,r});
    for(const rf of bit){
     const u=div(r+rf);
     const q=mod(r+1)+mod(r+rf);
     for(const qf of bit) {
      if(div(q+qf)!==0)continue;
      const w=mod(q)+mod(q+qf);
      for(const wf of bit){
       const k=div(w+wf);
       const z=mod(w)+1+2*u+k;
       for(const zf of bit) {
        if(div(z+zf)!==u)continue;
        sixth.push({u,v,h,c,cf,b,bf,a,af,r,rf,q,qf,w,wf,k,z,zf});
       }
      }
     }
    }
   }
  }
 }
const count=(xs,f)=>Object.fromEntries([...new Set(xs.map(f))].sort().map(k=>[k,xs.filter(x=>f(x)===k).length]));
const assertions=[
 ["R incoming G is empty",rG.length===0],
 ["R incoming NG is unique",rNG.length===1],
 ["R NG source is A",JSON.stringify(rNG[0].q)===JSON.stringify(aHead)],
 ["A G retains exactly four v/h profiles",aG.length===4],
 ["A G profile",aG.every(s=>s.q[0]===10&&s.q[1]===18&&s.q[2]===9&&s.q[3]===3&&[1,10].includes(s.q[4]))],
 ["C profiles exactly two",cExtensions.length===2],
 ["C source fourth/fifth",cExtensions.every(s=>JSON.stringify(s.q)===JSON.stringify([5,9,4,11,10+4*s.v]))],
 ["R sixth bound before any W filter",baseSixth.every(s=>s.r<=9)],
 ["SAME old Z reverse carry excludes u1",sixth.every(s=>s.u===0)],
 ["Both v remain",new Set(sixth.map(s=>s.v)).size===2],
 ["Surviving local chains nonempty",sixth.length>0]
];
return {scope:"NEW_LOCAL_COEFFICIENT_CHECKS_NO_NATIVE_NO_OCCURRENCE_CLAIM",
 rNG,rG,aG,cExtensions,baseSixth,sixth,counts:{baseSixth:baseSixth.length,sixth:sixth.length,byV:count(sixth,s=>String(s.v)),byW:count(sixth,s=>String(s.w))},
 checks:assertions.map(([name,pass])=>({name,pass})),failed:assertions.filter(x=>!x[1]).length};
