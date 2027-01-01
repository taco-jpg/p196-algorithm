'use strict';
const assert=require('node:assert/strict');
const R=(x,w)=>BigInt([...x.toString().padStart(w,'0')].reverse().join(''));
const literalR=x=>BigInt([...x.toString()].reverse().join(''));
function reverseCoeffs(C){
 const n=C.length-1,f=Array(n+2).fill(0n),D=Array(n+1);
 for(let j=n;j>=1;j--)f[j]=C[j]-f[j+1]<0n?1n:0n;
 const H=C[0]-f[1];assert(H>0n);
 const w=H.toString().length,P=10n**BigInt(w);
 for(let j=1;j<=n;j++){const a=C[j]-f[j+1];assert(a>=-P&&a<P);D[j]=a+P*f[j]}
 const RC=[R(D[n],w)+f[n]];
 for(let i=1;i<n;i++){const j=n-i;RC.push(R(D[j],w)+f[j]-P*f[j+1])}
 RC.push(R(H,w)-P*f[1]);
 return {RC,w,f,D,H};
}
const evalP=(C,E)=>C.reduce((x,c,i)=>x+c*10n**BigInt(E[i]),0n);
function exponents(runs){const E=[runs.reduce((a,b)=>a+b,0)];for(let r of runs)E.push(E.at(-1)-r);return E}
const tests=[[3,3],[3,4],[4,3],[4,5],[5,4],[5,7],[7,5],[7,7]];
let checks=0,rows=[];
for(let k=2;k<=4;k++)for(let half of tests){
 const hs=Array.from({length:k},(_,i)=>half[i%2]),runs=hs.concat(hs.slice().reverse()),E=exponents(runs);
 let X=BigInt(runs.map((r,i)=>(i%2?'0':'1').repeat(r)).join(''));
 const Q=10n**BigInt(E[0]),P1=10n**BigInt(E[1]),Pr=10n**BigInt(runs[0]);
 let C=[11n,...Array.from({length:2*k-1},(_,i)=>i%2?11n:-11n),0n],n=99n*X;
 let sample=[];
 for(let t=0;t<=6;t++){
  assert.equal(evalP(C,E),n);assert.notEqual(n,literalR(n));
  if(t===4)assert.equal(n,99n*(2n*(Q-1n)/9n+6n*X));
  if(t===5)assert.equal(n,11n*(14n*Q+18n*X-4n-10n*P1));
  if(t===6)assert.equal(n,11n*(154n*Q-702n*X-43n-110n*P1-Pr));
  assert(C.every(x=>x%11n===0n));sample.push(C.map(String));checks++;
  if(t===6)break;
  const z=reverseCoeffs(C);assert(runs.every(r=>r>=z.w));assert.equal(evalP(z.RC,E),literalR(n));assert(z.RC.every(x=>x%11n===0n));
  n+=literalR(n);C=C.map((x,i)=>x+z.RC[i]);
 }
 if(k===4&&half===tests[0])rows=sample;
}
function T(c,w){const P=10n**BigInt(w),v=c<0n?-c:c;if(!v||v>=P)return null;const z=v+R(v-1n,w)-P;return c<0n?-z:z}
let scalarCases=0,hits=0;
for(let d=1;d<=9;d++){
 const C=11n*BigInt(d);
 for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let c=0;c<=4;c++){
  let s=C,w=2;
  const cal=[...Array(a).fill(0),1,...Array(b).fill(0),1,...Array(c).fill(0)];
  for(let g of cal){s=T(s,w);if(s===null||s===0n)break;if(g)w++}
  scalarCases++;if(s===10n*C)hits++;
 }
}
assert.equal(checks,168);assert.equal(scalarCases,1125);assert.equal(hits,0);
assert.deepEqual(rows[5],['176','-132','22','-22','22','-22','22','-22','-44']);
assert.deepEqual(rows[6],['836','-352','-858','858','-858','858','-858','847','-473']);
console.log(JSON.stringify({checks,scalarCases,hits,rows,scope:'exact arbitrary pal gap coefficient map, finite t0..6, w2 necessary two-G scalar return with at most4 F per interval'}));
