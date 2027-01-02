'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const f=n=>n+rev(n);
const M=j=>10n**BigInt(j)-1n;
let cases=0,clocks=0,safe=0;
for(let b=4;b<=14;b++)for(let m of [2,3,4,7,11]){
  const r=b+1,X=10n**BigInt(b-1),H=10n**BigInt(r),L=m*r;
  const T=H*H,U=10n*H**BigInt(m+3),g=b+2;
  const u=2*r,v=(m+3)*r+1;
  const P=M(b)*(1n+U)+M(L)*T;
  const W=(A,C)=>A*M(r)*(1n+U)+C*M(L)*T;
  const rows=[M(r)/9n*P,11n*X*(M(r)*(1n+U)+10n*M(L)*T),
   W(11n*X+99n,110n*X+99n)];
  for(const [k,e] of [[22n,88n],[44n,66n],[88n,22n],[176n,-66n],[836n,363n]])
    rows.push(W(k*X+e,10n*k*X+e));
  const n8=W(1573n*X-275n,15730n*X-275n)+990n*X*(1n+U)-99n*(T/10n+U/10n);
  rows.push(n8);
  assert.equal(P,rev(P));
  assert.equal(n8,M(r)*((583n*X-275n)+(15730n*X-275n)*H*H*(H**BigInt(m)-1n)/(H-1n)+(15730n*X-2651n)*H**BigInt(m+3)));
  assert.equal(u,b+g);assert.equal(v,u+L+g);
  const widths=[v+2*r-1,v+2*r,v+2*r,v+2*r,v+2*r,v+2*r,v+2*r+1,v+2*r+1,v+2*r+2];
  for(let i=0;i<rows.length;i++){assert.notEqual(rows[i],rev(rows[i]));assert.equal(String(rows[i]).length,widths[i]);safe++;if(i+1<rows.length){assert.equal(f(rows[i]),rows[i+1]);clocks++;}}
  cases++;
}
console.log(JSON.stringify({cases,clocks,safe,rankRetained:cases}));
