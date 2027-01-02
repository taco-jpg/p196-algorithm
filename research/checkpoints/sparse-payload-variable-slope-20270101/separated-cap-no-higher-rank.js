// Exact regression for the separated-cap rank-birth obstruction.
// Paper theorem is universal; this finite program is not a proof.
"use strict";
function ok(v){if(!v)throw Error("assertion")}
function norm(q){let d=[],c=0;for(let x of q){let t=x+c;d.push(t%10);c=Math.floor(t/10)}if(c)d.push(c);return d}
function sum(a){return a.reduce((s,x)=>s+x,0)}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function fold(a,b,f,t){let v=Array(f).fill(0);a.forEach((x,i)=>v[i%f]+=x);b.forEach((x,i)=>v[(i+t)%f]+=x);return v}
function dec(a){return BigInt(a.slice().reverse().join(""))}
function rev(n){return BigInt(String(n).split("").reverse().join(""))}
let tests=0,shifts=0,physical=0;
function check(q,p,actual=false){
 const r=q.length;
 if(q[0]===0||q.every(x=>x===9))return;
 const b=norm(q),a=norm(q.slice().reverse()),mass=sum(a)+sum(b);
 ok(mass%9===0);
 const f=mass/9;
 if(actual){
  const B=q.map(x=>Math.max(x-9,0));
  const A=B.map((_,i)=>9-B[(i+p)%r]);
  ok(A[r-1]>0);
  const P=p+r+(p===0?r:0);
  const N=dec(A)*10n**BigInt(P)+dec(B);
  const Y=N+rev(N);
  ok(N%(10n**BigInt(r)-1n)===0n);
  ok(Y===dec(a)*10n**BigInt(P)+dec(b));
  ok(Y%(10n**BigInt(r)-1n)===0n);
  ok(sum(String(Y).split("").map(Number))===mass);
  physical++;
 }
 if(f<=r)return;
 tests++;
 for(let t=0;t<f;t++){
  if((t-p)%gcd(r,f)!==0)continue;
  shifts++;
  const col=fold(b,a,f,t);
  ok(!col.every(x=>x===9));
 }
}
for(let r=5;r<=8;r++)for(let p=0;p<r;p++){
 let q=Array(r).fill(9),pairs=[];
 for(let i=0;i<r;i++){let j=(r-1+p-i)%r;if(i<j)pairs.push([i,j])}
 function run(k){if(k===pairs.length){check(q,p);return}
  let [i,j]=pairs[k];for(let x=0;x<=18;x++){q[i]=x;q[j]=18-x;run(k+1)}}
 run(0);
}
let seed=123456789;function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n}
for(let r=5;r<=80;r++)for(let v=0;v<40;v++){
 let p=rnd(r),q=Array(r).fill(9);
 for(let i=0;i<r;i++){let j=(r-1+p-i)%r;if(i<j){let x=[0,1,8,9,9,9,10,17,18][rnd(9)];q[i]=x;q[j]=18-x}}
 check(q,p,true);
}
console.log({tests,shifts,physical});
