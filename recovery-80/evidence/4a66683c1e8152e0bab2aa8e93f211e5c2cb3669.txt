'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const f=n=>n+rev(n);
const safe=n=>n>0n&&n!==rev(n);
const pow=k=>10n**BigInt(k);
const nine=k=>'9'.repeat(k);
const zero=k=>'0'.repeat(k);
const raw=n=>{const d=[...String(n)].map(Number),m=Math.floor(d.length/2);return [d.length,d.slice(0,m).map((x,i)=>x+d.at(-1-i)),d.length%2?2*d[m]:null];};
let cases=0,clocks=0;
for(let u=1;u<=14;u++)for(let l=5;l<=18;l++){
  const s=2*u+1,A=pow(s),R=A*pow(l),O='45'.repeat(u)+'4';
  const P4=BigInt(O+nine(l)+O),N=10n*P4;
  assert.equal(11n*BigInt(O),5n*A-6n);
  const row=[N,
    (A+1n)*(5n*R-6n),
    (10n*A-1n)*R-12n*A-1n,
    (200n*A-31n)*(R/10n)-13n*A-2n,
    (1100n*A-341n)*(R/10n)-143n*A-11n,
    (11000n*A-3751n)*(R/10n)-1573n*A-110n];
  assert.equal(row[1],BigInt('5'+zero(s-1)+'4'+nine(l-1)+'3'+nine(s-1)+'4'));
  assert.equal(rev(row[1]),(5n*A-6n)*R-6n*A+5n);
  assert.equal(row[2],BigInt(nine(s)+'8'+nine(l-2)+'87'+nine(s)));
  assert.equal(rev(row[2]),(100n*A-21n)*(R/10n)-A-1n);
  const P9=BigInt(nine(s)+'68'+nine(l-3)+'86'+nine(s));
  assert.equal(P9,10n*A*R-1n-31n*(R/10n)-13n*A);
  assert.equal(row[3],P9+10n*A*R-1n);
  assert.equal(P9,rev(P9));
  assert.equal(f(10n*P9),row[4]);
  assert.deepEqual(raw(row[3]),raw(10n*P9));
  assert.equal(row[4],BigInt('10'+nine(s-1)+'658'+nine(l-4)+'856'+nine(s-2)+'89'));
  assert.equal(rev(row[4]),(990n*A-341n)*R-1430n*A-99n);
  assert.equal(row[5],BigInt('10'+nine(s-1)+'6248'+nine(l-5)+'8426'+nine(s-3)+'890'));
  const P1=BigInt('18'+nine(s-2)+'6248'+nine(l-5)+'8426'+nine(s-2)+'81');
  const Y=10n*P1;
  assert.equal(P1,rev(P1));
  assert.deepEqual(raw(row[5]),raw(Y));
  assert.equal(f(row[5]),f(Y));
  assert.equal(String(row[5]).slice(3,-3),[...String(Y)].reverse().join('').slice(3,-3));
  assert.equal(row.every(safe),true);
  assert.equal(safe(10n*P9)&&safe(Y),true);
  for(let k=0;k<5;k++){assert.equal(f(row[k]),row[k+1]);assert.equal(String(row[k+1]).length-String(row[k]).length,k<2?0:1);clocks++}
  cases++;
}
console.log(JSON.stringify({status:'PASS',cases,clocks,calendar:'FFGGG',scope:'finite exact Pal4 odd to Pal9 and Pal1 aliases'}));
