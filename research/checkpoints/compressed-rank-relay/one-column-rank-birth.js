"use strict";
const A=require("node:assert/strict");
const rev=n=>BigInt([...String(n)].reverse().join(""));
const f=n=>n+rev(n),p=k=>10n**BigInt(k),u=k=>(p(k)-1n)/9n,rr=k=>(100n**BigInt(k)-1n)/99n;
let cases=0,safe=0,birth=0,ternary=0;
for(let t=2;t<=50;t++) for(let l=t+1;l<=2*t;l++){
  const X=p(t),Y=p(l),Q=X*X,R=Y*X,P=R*Q,a=l+t,d=l+2*t,b=l+3*t,M=Y*Q-1n;
  const n0=(R-1n)*(Q+1n),n=n0+p(b-l)-p(l),D=(P+1n)*n;
  const F=11n*Q*M*(Y*Q-X+1n),T=11n*M*((Q+9n)*(Y*Q+1n)-X**3n-9n*Y*X);
  A.equal(n,P-1n+(X-1n)*(Y+Q)); A.equal(f(n0),11n*(P-Q)); A.equal(f(n),f(n0));
  A.equal(f(D),F); A.equal(f(F),T);
  A.equal(String(D).length,2*b+1); A.equal(String(F).length,2*b+2); A.equal(String(T).length,2*b+2);
  for(const x of [n0,n,D,F,T]){A.notEqual(x,rev(x));safe++;}
  A.notEqual(D%M,0n); A.equal((D-(p(2*t-l)-Y))%M,0n); A.equal(F%M,0n); A.equal(T%M,0n); birth++;
  const E=p(2*t)*(u(t)+p(d+t)*u(d-t)); A.equal(F,99n*E);
  A.equal(String(E),"1".repeat(d-t)+"0".repeat(d)+"1".repeat(t)+"0".repeat(2*t));
  if(t%2===0&&l%2===1){const V=rr(b)+(P+1n)*(Y+Q)*rr(t/2); A.equal(D,99n*V);A.equal(V,rev(V));A.match(String(V),/^[012]+$/);ternary++;}
  if(l===2*t-1){const V=rr(b)+(P+1n)*p(2*t-1)*u(t); A.equal(D,99n*V);A.equal(V,rev(V));A.match(String(V),/^[012]+$/);ternary++;}
  cases++;
}
console.log(JSON.stringify({cases,safe,birth,ternary,status:"PASS",scope:"finite rank birth; no recurrence"}));
