'use strict';
const assert=require('node:assert/strict');
const rev=x=>BigInt([...x.toString()].reverse().join(''));
const pow=(x,n)=>x**BigInt(n);
const P=(p)=>pow(10n,p);
const choose=p=>p%2?BigInt('35'+'45'.repeat((p-3)/2)+'6'):BigInt('2'+'4'.repeat(p/2-1)+'5'.repeat(p/2-1)+'8');
function words(H,p){
 const Q=P(p),s=H.toString(),d=s.length,L=d+p,h=[...s].reverse().map(Number),out=[],borrow=[0];let b=0;
 for(let i=0;i<L;i++){
  let a=(h[i-p]??0)-(h[i]??0)+(i<p?9:0),v=a-b;
  b=+(v<0);out.push(v+10*b);borrow.push(b)
 }
 assert.equal(b,0);
 let val=BigInt(out.slice().reverse().join(''));
 assert.equal(val,(Q-1n)*(H+1n));
 assert.equal(val.toString().length,L);
 let W=0n;for(let i=1;i<L;i++)if(borrow[i])W+=pow(10n,L-1-i);
 assert.equal(rev(val),(Q-1n)*(pow(10n,d)-rev(H))+99n*W);
 return {val,W,borrow};
}
function check(p,u,w){
 const Q=P(p),R=Q*Q,D=choose(p),L=11n*Q/10n-rev(D),a=(u-1)/2,b=w/2;
 const X=pow(Q,u),Y=pow(Q,w),S=(X-1n)/(Q-1n),gap=p*(u+w),d=p*(2*u+w);
 assert.equal(D+rev(D),11n*Q/10n-(p%2?(Q+1n)/11n:0n));
 assert.equal(rev(L),11n*Q/10n-D);
 const H0=D*X*Y*S,H1=X*X*Y+D*X*Y*S+L*S;
 const z0=words(H0,p),z1=words(H1,p),N0=z0.val,N1=z1.val;
 for(let i=0;i<z0.borrow.length;i++)assert.equal(z0.borrow[i],+(i>=gap+1&&i<=d));
 for(let i=0;i<z1.borrow.length;i++)assert.equal(z1.borrow[i],+(i>=gap+1&&i<=d));
 assert.equal(z0.W,(Q/10n)*(X-1n)/9n);
 assert.equal(z1.W,Q*(X-1n)/9n);
 assert.equal(N0+rev(N0),N1);
 const N2=N1+rev(N1),formula=11n*((D-1n)*X*X*Y+(Q-D)*X*Y+L*X-L);
 assert.equal(N2,formula);
 assert.equal(N2%(R-1n),0n);
 const A=11n*(D-1n),B=11n*Q*(Q-D),C=11n*Q*L;
 const sr=j=>(pow(R,j)-1n)/(R-1n),H2=A*sr(2*a+b+1)+B*sr(a+b)+C*sr(a)+(p%2?11n:10n);
 assert.equal(N2,(R-1n)*(H2+1n));
 for(let N of [N0,N1,N2])assert.notEqual(N,rev(N));
 return {p,u,w,N0:N0.toString(),N1:N1.toString(),N2:N2.toString(),H2:H2.toString(),lengths:[N0,N1,N2].map(x=>x.toString().length)};
}
if(require.main===module){
 let rows=[];for(let p=3;p<=17;p++)for(let u of [3,5,9])for(let w of [2,4,8])rows.push(check(p,u,w));
 const sample=check(3,3,2);
 console.log(JSON.stringify({status:'PASS',cases:rows.length,actualSteps:2*rows.length,nonpalRows:3*rows.length,allCarryColumns:rows.reduce((a,r)=>a+r.lengths[0]+r.lengths[1],0),sample}));
}
module.exports={check};
