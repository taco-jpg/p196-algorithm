'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const f=n=>n+rev(n);
let firstGrowth=0,checks=0;
for(let r=1;r<=4;r++){
  const R=10n**BigInt(r);
  for(let C=R/10n;C<R;C++){
    const U=f(C);
    if(U<R) continue;
    firstGrowth++;
    assert.ok(U<2n*R);
    const b=U-R;
    assert.ok(b+1n<R); // 1 followed by r nines cannot be a G image
    let k=0,a=b;
    while(a%10n===9n){k++;a/=10n;}
    const P=10n**BigInt(r-k-1);
    if(k>0)assert.ok(b<10n*P); // true high carry through k low nines
    const rb=BigInt([...String(b).padStart(r,'0')].reverse().join(''));
    const rb1=BigInt([...String(b+1n).padStart(r,'0')].reverse().join(''));
    assert.equal(rb1-rb,11n*P-R);
    const n=(R+1n)*U;
    const fn=R*R+(b+1n)*R+b+10n*R*rb+10n*rb1+1n;
    assert.equal(f(n),fn);
    for(let j=1;j<=6;j++){
      const D=10n**BigInt(j),M=D*R+1n;
      const S=D*(D-1n)*(b+10n*rb+1n)+10n*D*D*(rb1-rb)+1n;
      assert.equal((D*D*fn-S)%M,0n);
      assert.notEqual(fn%M,0n);
      checks++;
    }
  }
}
console.log(JSON.stringify({status:'PASS',firstGrowth,checks,scope:'diagnostic literal checks; proof is all r,j in note'}));
