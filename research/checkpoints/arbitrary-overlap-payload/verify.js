// Original decimal reverse-add, arbitrary-payload even/odd overlap and odd Pal8 debt repair.
'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const f=n=>n+rev(n);
const safe=n=>n>0n&&n!==rev(n);
const w=n=>String(n).length;
const comp=s=>[...s].map(d=>9-Number(d)).join('');
const rstr=s=>[...s].reverse().join('');
const mid=b=>b<=5?11-2*b:20-2*b;
let casesE=0,casesO=0,unsafeO=0,casesRepair=0,casesComplement=0,maxW=0;
function carrySafety(P,Y){
  const s=String(P); let any=false;
  for(let i=1;i<s.length;i++)if(Number(s[i])+Number(s[i-1])>=10)any=true;
  assert.equal(safe(Y),any);
}
function even(t,b,C,d){
  const T=10n**BigInt(t),R=T*T,c=BigInt(C),D=rstr(C),v=BigInt(D),B=BigInt(b);
  const N=(R-1n)*(B*R+(10n*c+BigInt(d))*T+1n);
  const Y0=(B+10n)*T**4n+10n*c*T**3n+(2n-2n*B-10n*v)*T*T-(10n*c+11n)*T+10n*v+B-1n;
  const P=BigInt(String(b)+C+'8'+comp(D)+String(mid(b))+comp(C)+'8'+D+String(b));
  const Y=11n*P;
  assert.equal(f(N),Y0);assert.equal(f(Y0),Y);assert.equal(f(10n*P),Y);
  assert.equal(rev(P),P);assert.equal(w(N),4*t+1);assert.equal(w(Y0),4*t+2);assert.equal(w(P),4*t+1);
  for(const z of [N,Y0,Y,10n*P])assert(safe(z));
  carrySafety(P,Y); if(b<9)assert.equal(w(Y),4*t+2);
  casesE++;maxW=Math.max(maxW,w(Y));
}
function odd(t,b,J,d,e){
  const T=10n**BigInt(t),R=10n*T*T,j=BigInt(J),K=rstr(J),k=BigInt(K),B=BigInt(b),delta=e-d,D=BigInt(delta);
  const N=(R-1n)*(B*R+(100n*j+10n*BigInt(e)+BigInt(d))*T+1n);
  const bs=[D*T+10n*k+B-1n,T-10n*j-D-11n,(10n-D)*T-10n*k+1n-2n*B,10n*j+D-1n,B+10n];
  assert(bs[0]>=0n&&bs[0]<10n*T&&bs[1]>=0n&&bs[1]<T&&bs[2]>=0n&&bs[2]<10n*T&&bs[3]>=0n&&bs[3]<T);
  const Y0=bs[0]+10n*T*bs[1]+10n*T*T*bs[2]+100n*T**3n*bs[3]+100n*T**4n*bs[4];
  const P=BigInt(String(b)+J+String(delta)+String(8-delta)+comp(K)+String(mid(b))+comp(J)+String(8-delta)+String(delta)+K+String(b));
  const Y=11n*P;assert.equal(f(N),Y0);assert.equal(f(Y0),Y);assert.equal(f(10n*P),Y);
  assert.equal(rev(P),P);assert.equal(w(N),4*t+3);assert.equal(w(Y0),4*t+4);assert.equal(w(P),4*t+3);
  for(const z of [N,Y0,10n*P])assert(safe(z));
  carrySafety(P,Y);if(!safe(Y))unsafeO++;if(b===1||b>=6)assert(safe(Y));
  if(b<9)assert.equal(w(Y),4*t+4);casesO++;maxW=Math.max(maxW,w(Y));
}
function repair(t){
  const T=10n**BigInt(t),R=10n*T*T,J=BigInt('50'+'2'.repeat(t-5)+'46'),a=100n*J+51n;
  const N0=(R-1n)*(8n*R+a*T+1n);
  const N=(R-1n)*(8n*R+(a+T)*T+11n);
  const Y0=f(N0),Y1=f(N),Z0=f(Y0),Z1=f(Y1);
  const half='850'+'2'.repeat(t-5)+'464535'+'7'.repeat(t-5)+'934';
  const P=BigInt(half+rstr(half.slice(0,-1)));
  assert.equal(Y1-Y0,-11n*T*T+110n*T);
  assert.equal(Z1-Z0,11n*(10n*T**3n-101n*T*T+10n*T));
  assert.equal(Z1,11n*P);assert.equal(f(10n*P),Z1);assert.equal(rev(P),P);
  assert.equal(w(N),4*t+3);assert.equal(w(Y1),4*t+4);assert.equal(w(Z1),4*t+4);
  for(const z of [N0,N,Y0,Y1,Z0,Z1,10n*P])assert(safe(z));
  casesRepair++;maxW=Math.max(maxW,w(Z1));
}
function payloads(t,full){
 const a=[];if(full){for(let j=1;j<10**(t-1);j++){let s=String(j).padStart(t-1,'0');if(+s.at(-1)>=1&&+s.at(-1)<=8)a.push(s);}}
 else a.push('0'.repeat(t-2)+'1','1'.repeat(t-1),'8'.repeat(t-1),'5'+'0'.repeat(t-3)+'7','9'+'1'.repeat(t-2));return a;
}
for(let t=2;t<=6;t++)for(let b=1;b<=9;b++)for(let C of payloads(t,t<=4)){
 if(b>=6&&+C[0]>8)continue;for(let d of [1,5,9])even(t,b,C,d);
}
for(let t=2;t<=5;t++)for(let b=1;b<=9;b++)for(let J of payloads(t,t<=3)){
 if(b>=6&&+J[0]>8)continue;for(let d=1;d<=8;d++)for(let e=d+1;e<=9;e++)odd(t,b,J,d,e);
}
for(let t of [5,6,7,9,15,32,100])repair(t);
function complement(t,b){
 const T=10n**BigInt(t),R=10n*T*T,B=BigInt(b);
 const H=String(b)+(String(10-b)+String(b-1)).repeat(t-1)+String(10-b)+String(b-2);
 const P=BigInt(H+String(20-2*b)+rstr(H));
 const J=BigInt(H.slice(1,t)),delta=Number(H[t]),a=100n*J+10n*BigInt(delta+1)+1n;
 const N0=(R-1n)*(B*R+a*T+1n),N=(R-1n)*(B*R+(a+T)*T+11n);
 const Y0=f(N0),Y=f(N),Z0=f(Y0),Z=f(Y);
 assert.equal(Y-Y0,-11n*T*T+110n*T);
 assert.equal(Z-Z0,11n*(10n*T**3n-101n*T*T+10n*T));
 assert.equal(Z,11n*P);assert.equal(f(10n*P),Z);assert.equal(rev(P),P);
 assert.equal(w(N),4*t+3);assert.equal(w(Y),4*t+4);assert.equal(w(Z),4*t+4+(b===9?1:0));
 assert.equal(Z%(10n*R-1n),0n);
 for(const u of [N0,N,Y0,Y,Z0,Z,10n*P])assert(safe(u));
 casesComplement++;maxW=Math.max(maxW,w(Z));
}
for(let t of [2,3,4,5,9,20,100])for(let b=6;b<=9;b++)complement(t,b);
for(let t of [15,51,100])for(let b of [1,5,8,9]){
 let C='1'+'207'.repeat(Math.ceil((t-3)/3)).slice(0,t-3)+'1';
 assert.equal(C.length,t-1);even(t,b,C,3);odd(t,b,C,1,5);
}
console.log(JSON.stringify({casesE,casesO,unsafeO,casesRepair,casesComplement,maxW}));
