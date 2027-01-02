'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const f=n=>n+rev(n);
const pow=k=>10n**BigInt(k);
const M=k=>pow(k)-1n;
let cases=0,released=0,boundary=0,one=0;
for(let h=1;h<=9;h++)for(let d=1;d<=h;d++){
  const D=pow(d),A=new Set([pow(d-1)+1n,D-1n,
       2n*pow(d-1)+1n, 4n*pow(d-1)+2n, 5n*pow(d-1)+5n,6n,55n,179n]);
  for(const a of A){
    if(a<2n||a%10n===0n||String(a-1n).length!==d)continue;
    const b=D-rev(a-1n);
    assert(b>=2n&&b<D&&b%10n!==0n&&String(b-1n).length===d);
    assert.equal(D-rev(b-1n),a);
    for(let s=h+d;s<=h+d+8;s++){
      const H=pow(h),R=pow(s),W=H*D,P=a*R-b;
      const n=(H-1n)*P,K=M(s)*M(h+d),want=11n*pow(h+d-1)*M(s);
      assert.equal(P,rev(P));
      assert.equal(String(n).length,s+h+d);
      assert.equal(String(K).length,s+h+d);
      assert.equal(String(want).length,s+h+d+1);
      assert.equal(rev(a*M(h)),b*M(h));
      assert.equal(rev(a*M(h)-1n),b*M(h)-W/10n);
      assert.equal(f(n),want);assert.equal(f(K),want);
      for(const q of [n,K,want])assert.notEqual(q,rev(q));
      assert.equal(n%M(h),0n);assert.equal(want%M(s),0n);
      if(h>=3&&s%h!==0){assert.notEqual(want%M(h),0n);released++;}
      if(s===h+d)boundary++;
      if(h===1)one++;
      cases++;
    }
  }
}
console.log(JSON.stringify({cases,released,boundary,one,safeRows:3*cases}));
