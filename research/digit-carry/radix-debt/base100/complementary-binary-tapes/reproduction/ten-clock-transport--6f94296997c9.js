'use strict';
const assert=require('node:assert/strict');
const P=[0,0,1,1,1,0,1,0,0],R=x=>BigInt(String(x).split('').reverse().join('')),r=x=>10*(x%10)+Math.floor(x/10);
const Z=[
 (a,p,b,n)=>18+45*b,
 (a,p,b,n)=>54-10*b+p,
 (a,p,b,n)=>99*b,
 (a,p,b,n)=>99-91*b-8*p,
 (a,p,b,n)=>99-93*b-6*p,
 (a,p,b,n)=>99-97*b-2*p,
 (a,p,b,n)=>76*p+23*b,
 (a,p,b,n)=>99-2*a-50*p-47*b,
 (a,p,b,n)=>4*a+90*p+5*b,
 (a,p,b,n)=>99-10*p-89*b,
 (a,p,b,n)=>9*a+69*p+21*b
],C=[
 (a,p,b,n)=>b,
 (a,p,b,n)=>6-b-n,
 (a,p,b,n)=>9-8*b,
 (a,p,b,n)=>8*n+2*b,
 (a,p,b,n)=>6*n+4*b,
 (a,p,b,n)=>1-b,
 (a,p,b,n)=>9-2*p-6*b,
 (a,p,b,n)=>6*p+2*n+1,
 (a,p,b,n)=>9-4*p-4*n,
 (a,p,b,n)=>9*p+1-b
],g=[1,0,0,0,1,1,0,0,0,1];
const ev=(f,G)=>f(G(-2),G(-1),G(0),G(1));
// All local arithmetic identities on arbitrary bit windows; reflection
// of the old bit index shifts by one after the first pair of growths.
let windows=0;
for(let t=0;t<10;t++)for(let w=0;w<128;w++){
 let G=i=>(w>>(i+3))&1,delta=t<5?0:1,odd=(t%5)!==0,
      Q=ev(Z[t],G)+(odd?10:1)*r(ev(Z[t],i=>1-G(-delta-i))),
      ci=ev(C[t],i=>G(i-1)),co=ev(C[t],G);
 assert(ci>=0&&ci<=(odd?10:1));assert(co>=0&&co<=(odd?10:1));
 assert.equal(Math.floor((Q+ci)/100),co);
 assert.equal(Q+ci-100*co,ev(Z[t+1],G));windows++;
}
function make(W){
 let b=P.concat(W,P),lo=[39,18,...b.map(x=>18+45*x)],hi=[...b.slice().reverse().map(x=>18+45*(1-x)),23,10],z=lo.concat(hi),bits=[null,null,...b,...b.slice().reverse().map(x=>1-x),null,null];
 return {n:BigInt(z.slice().reverse().map(x=>String(x).padStart(2,'0')).join('')),bits,m0:z.length};
}
function frame(n){let d=[...String(n)].reverse().map(Number),m=Math.floor(d.length/2),z=Array.from({length:m},(_,i)=>d[2*i]+10*d[2*i+1]),H=d.length%2?d.at(-1):0;return {d,z,H}}
function step(n){
 let {z,H}=frame(n),c=H,out=[],cs=[];
 for(let i=0;i<z.length;i++){let q=z[i]+(H?10:1)*r(z.at(-1-i)),s=q+c;c=Math.floor(s/100);out.push(s%100);cs.push(c)}
 let h=H+c;if(h)out.push(h);
 let actual=BigInt(out.slice().reverse().map(x=>String(x).padStart(2,'0')).join(''));
 assert.equal(actual,n+R(n));return {actual,cs}
}
function trace(W,base){
 let {n,bits,m0}=make(W),rr=m0-9,mismatch=[];
 let arr=[];
 for(let t=0;t<=10;t++){
  let {d,z,H}=frame(n),G=(i,k)=>bits[i+k];
  for(let i=8;i<=rr;i++)assert.equal(z[i],ev(Z[t],k=>G(i,k)));
  let L=z.slice(0,8),B=z.slice(rr+1),headq=d.slice(0,3).map((x,i)=>x+d.at(-1-i));
  assert.equal(d.length,2*m0+g.slice(0,t).reduce((a,b)=>a+b,0));
  let j=0;while(j<d.length/2&&d[j]===d.at(-1-j))j++;assert(j<9&&j<d.length/2);mismatch.push(j);
  let row={t,H,L,B,headq,j,center:d.length%2?d[(d.length-1)/2]:null};
  if(t<10){
   let {actual,cs}=step(n),cl=cs[7],cr=cs[rr];
   assert.equal(cl,ev(C[t],k=>G(7,k)));assert.equal(cr,ev(C[t],k=>G(rr,k)));
   for(let i=8;i<=rr;i++)assert.equal(cs[i],ev(C[t],k=>G(i,k)));
   assert.equal(Number(String(actual).length>String(n).length),g[t]);
   row.cl=cl;row.cr=cr;n=actual;
  }
  if(base){for(let k of ['H','L','B','headq','j','cl','cr','center'])assert.deepEqual(row[k],base[t][k])}
  arr.push(row);
 }
 return arr;
}
let base=trace([],null),cases=0;
for(let len=0;len<=6;len++)for(let w=0;w<2**len;w++){trace(Array.from({length:len},(_,j)=>(w>>j)&1),base);cases++}
console.log(JSON.stringify({windows,cases,calendar:g.join(''),base,scope:'arbitrary inserted bit word via fixed cap + local block arithmetic splice, ten true safe clocks only; no returned source palette'}));
