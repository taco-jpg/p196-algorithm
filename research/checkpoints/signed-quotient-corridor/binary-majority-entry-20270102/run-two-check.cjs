'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const val=s=>BigInt([...s].reverse().join(''));
const step=n=>n+rev(n);
function Hword(p){return p.map((v,i)=>i===0||i===p.length-1?6:4*v+7*(p[i-1]+p[i+1])-9*+(p[i-1]+v+p[i+1]>=2)).join('');}
function source(p){return val(p.map((v,i)=>i===p.length-1?1:i===0?0:9*v).join(''));}
function signed(A){let a=[...String(A)].reverse().map(Number),m=a.length,c=[0];for(let i=0;i<m;i++){c.push(Math.floor((a[i]+(a[i-1]??0)+c[i])/10))}
 assert.equal(c[m]+a[m-1]<10,true);const k=a.map((_,i)=>c[m-i]),b=[0],d=[];
 for(let i=0;i<m;i++){let z=a[i]+a[m-1-i]-9*k[i]+b[i],carry=Math.floor(z/10);b.push(carry);d.push(z-10*carry);}
 assert.ok(b[m]>=0&&b[m]<=1);if(b[m])d.push(b[m]);const Q=val(d.join(''));
 assert.equal(11n*Q,step(11n*A));
 return {Q,b,T:b.map((v,i)=>v+b[m-i]),k};
}
let rows=0,steps=0;
for(const gaps of [[2],[2,2],[2,4,2],[4,2,4],[2,3,4,3,2]]){
 assert.deepEqual(gaps,[...gaps].reverse());const p=[...("0"+"11"+gaps.map(g=>"0".repeat(g)+"11").join("")+"0")].map(Number),m=p.length;
 assert.equal(m%2,0);const H=val(Hword(p)),A=gaps.map(g=>+(g===2));
 const Q=val("25"+gaps.map(g=>g===2?"5445":"441"+"0".repeat(g-3)+"45").join("")+"421");
 const Q2=val("37"+gaps.map((g,i)=>String(8+A[i]-8*(A[i-1]||0))+"9"+(g===2?"80":"5"+"0".repeat(g-3)+"59")).join("")+String(8-8*A[0])+"73");
 let n=source(p),cal="";
 for(let t=0;t<=8;t++){rows++;assert.notEqual(n,rev(n));
  if(t===5)assert.equal(n,11n*H);
  if(t===6)assert.equal(n,11n*Q);
  if(t===7)assert.equal(n,11n*Q2);
  if(t<8){const nn=step(n);cal+=String(nn).length>String(n).length?"G":"F";steps++;n=nn}
 }
 assert.equal(cal,"FFFGFGFF");
 const s1=signed(H),s2=signed(Q),s3=signed(Q2);
 assert.equal(s1.Q,Q);assert.ok(s1.T.every(t=>t>=0));assert.equal(s1.b[m],1);
 assert.equal(s2.Q,Q2);assert.ok(s2.b.every(b=>b===0));assert.ok(s2.T.every(t=>t===0));
 assert.equal(s3.Q,n/11n);assert.equal(s3.T[1],-1);assert.equal(s3.b[1],-1);assert.equal(s3.b.at(-2),0);
}
for(const s of ["011110","011100001110","01110100101110"]){
 const p=[...s].map(Number),m=p.length;assert.equal(m%2,0);assert.deepEqual(p,[...p].reverse());assert.deepEqual(p.slice(0,4),[0,1,1,1]);
 let n=source(p),H=val(Hword(p));for(let t=0;t<=6;t++){rows++;assert.notEqual(n,rev(n));if(t===5)assert.equal(n,11n*H);if(t<6){n=step(n);steps++;}}
 const out=signed(H);assert.equal(n,11n*out.Q);assert.equal(out.b[2],-1);assert.equal(out.b[m-2],0);assert.equal(out.T[2],-1);
}
console.log("PASS",rows,"safe literal rows",steps,"original steps; run-two G/F exact + next F T1=-1, outer-three T2=-1");
