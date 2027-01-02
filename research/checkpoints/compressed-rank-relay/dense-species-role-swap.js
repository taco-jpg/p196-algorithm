'use strict';const assert=require('node:assert/strict');
const pow=n=>10n**BigInt(n),rev=n=>BigInt(String(n).split('').reverse().join('')),f=n=>n+rev(n),w=n=>String(n).length;
const M=h=>pow(h)-1n,R=h=>M(h)/99n;
const len=(k,h)=>h-(k==='S'?1:0);
const block=(k,h)=>[k,h];
const blank=z=>({z});
const atom=(k,h)=>({k,h});
const wrap=(k,h,g,s)=>({k,h,g:g+6,s});
const skeleton=(s,p)=>{if('z'in s)return [s.z,0n];const L=len(s.k,s.h),a=p(s.k,s.h);if(!('s'in s))return[L,a];const [l,v]=skeleton(s.s,p),off=L+s.g,H=L+2*s.g+l;return[2*L+2*s.g+l,a+pow(off)*v+pow(H)*a]};
const ds=[[2,36],[3,32],[5,121],[7,187],[8,165],[9,143]];
let masks=0,edges=0,rows=0;
for(let r=1;r<=4;r++)for(let q=1;q<=5;q++)for(let z=0;z<4;z++){
 const centers=[atom('S',2*q+2),atom('A',2*q+2),blank(z),wrap('S',2*q+2,1,atom('A',2*r+2))];
 const sh=wrap('A',2*r+2,z,wrap('S',2*q+2,r,centers[z]));
 const [m,E]=skeleton(sh,(k,h)=>(k==='A'?10n:1n)*R(h)); const [mm,Ep]=skeleton(sh,(_,h)=>R(h));
 assert.equal(mm,m);assert.equal(w(E),m);assert.equal(w(Ep),m-1);
 for(const [d,dp] of ds){
  const n=99n*BigInt(d)*E,np=99n*BigInt(dp)*Ep;
  const n1=f(n),n2=f(n1),n3=f(n2);
  const [,a1]=skeleton(sh,(k,h)=>(k==='A'?BigInt(9*d+11):11n)*M(h));
  const [,a2]=skeleton(sh,(k,h)=>(k==='A'?10n*BigInt(18*d+11):209n)*M(h));
  assert.equal(n1,a1);assert.equal(10n*n2,a2);
  const p=dp<100?2:3;
  assert.equal(w(n),m+2);assert.equal(w(n1),m+2);assert.equal(w(n2),m+p);assert.equal(w(np),m+p);
  assert.equal(f(np),n3);
  for(const x of[n,n1,n2,n3,np]){assert.notEqual(x,rev(x));rows++}
  edges++;
 }
 masks++;
}
console.log('PASS',JSON.stringify({masks,edges,rows,exactRebases:true}))
