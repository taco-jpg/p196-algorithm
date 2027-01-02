// Exact literal replay of asymmetric rank contact, and only this finite identity sample.
// Usage: node check.cjs
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const f=n=>n+rev(n);
const len=n=>String(n).length;
const safe=n=>n>0n&&n!==rev(n);
let cases=0,rows=0;
for(let h=3;h<=16;h++){
  const T=10n**BigInt(h),R=T/10n,U=T*T,M=U-1n,P=10n*U-1n;
  const Y=P*(T*T*T+R*T-T+1n),Z=P*(T*T*T+99n*T+1n);
  const C=110n*T**5n-99n*T**4n+979n*T**3n+1089n*R*T-99n*T;
  assert.equal(f(Y),C);assert.equal(f(Z),C);
  assert.equal(Y%P,0n);assert.equal(Z%P,0n);
  assert.equal(10n*Y%M,99n);assert.equal(10n*C%P,99n);
  for(let a=2;a<=9;a++)for(let b=1;b<a;b++){
    const A=BigInt(a),B=BigInt(b);
    const N=M*((A*T+A+1n)*(U+1n)-10n*(B*T+B+11n)*R);
    assert.equal(N%M,0n);assert.equal(f(N),Y);
    assert.equal(len(N),5*h+1);assert.equal(len(Y),5*h+2);
    assert.equal(len(Z),5*h+2);assert.equal(len(C),5*h+3);
    for(const n of [N,Y,Z,C]){assert(safe(n));rows++}
    cases++;
  }
}
console.log('PASS',cases,'parameter cases;',rows,'safe rows');
