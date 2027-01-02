'use strict';
const assert = require('node:assert/strict');
const pow = n => 10n**BigInt(n);
const rev = (x,p=x.toString().length) => BigInt(x.toString().padStart(p,'0').split('').reverse().join(''));
const phi = q => q*q-q+1n;
const N = (q,a) => (a+1n)*phi(q)-1n+(q*q-q)/10n;
const mod = (x,m) => ((x%m)+m)%m;
let flat=0,under=0,over=0,safeCarryFree=0,correction=0,cols=0;
for(let p=1;p<=15;p++){
  let Q=pow(p);
  for(let A of [Q/10n,Q/10n+1n,Q/5n, Q/2n, 9n*Q/10n,Q-1n,...(p>=2?[(Q+8n)/6n]:[])]){
    let n=N(Q,A), R=rev(n), S=A+rev(A,p), T=S-Q;
    assert.equal(n.toString().length,3*p);assert.equal(R,rev(A,p)*phi(Q));
    assert.notEqual(n,R);assert.equal(n+R,N(Q,S));flat++;
    if(S<Q) under++;
    if(T>=0n && T<Q/10n && T%10n===9n){
      let m=n+R,Z=T+10n*rev(T,p),m2=(Q+Z+90n)*Q*Q+(101n*Q/10n-101n-Z)*Q+9n*Q/10n+Z+1n;
      assert.equal(m.toString().length,3*p+1);assert.notEqual(m,rev(m));assert.equal(m+rev(m),m2);
      assert.equal(m2.toString().length,3*p+2);assert.notEqual(m2,rev(m2));over++;
    }
  }
}
for(let p=2;p<=16;p++){
  let Q=pow(p), cap=Q-Q/10n;
  for(let j=1;j<=p;j++){
    let H=pow(j);
    for(let a of [H/10n,H/10n+1n,H/2n,H-1n])for(let D of [0n,1n,8n,9n,Q/100n,Q/10n-1n,Q/5n,Q/2n,cap-a-1n]){
      if(a<1n||a>=H||D<0n||D+a>=cap)continue;
      let U=D+a,T=Q/10n+U,A=a*Q+T,n=N(Q,A), W=0n,c=0n;
      let word=a.toString()+[D+Q/10n,Q-1n-D,U].map(x=>x.toString().padStart(p,'0')).join('');
      assert.equal(n,BigInt(word));assert.equal(n.toString().length,3*p+j);
      for(let i=0;i<p;i++){
        let t=(D/pow(i))%10n+(a/pow(i))%10n+c;c=t/10n;
        assert.equal((U/pow(i))%10n,t%10n); if(i<p-1) W+=c*pow(p-2-i);cols++;
      }
      assert.equal(c,0n);assert(90n*W<Q);
      let v=rev(U,p),r=rev(D,p),b=rev(a,j);
      assert.equal(v-r,Q/H*b-99n*W);
      let rN=(H*(v+1n)+b)*phi(Q)-99n*H*(Q-1n)*W;
      assert.equal(rev(n),rN);
      let ast=A+H*(v+1n)+b;
      assert.equal(n+rev(n),N(Q,ast)-99n*H*(Q-1n)*W);
      if(W===0n){assert.notEqual(n,rev(n));safeCarryFree++;}else correction++;
      if(j<p-1){let X=pow(p-j-1),lo=W%X;assert(lo===0n||lo>=X/10n);let s=lo.toString().padStart(p-j-1,'0');assert(/^(?:0+|1+0*)$/.test(s));}
    }
  }
}
// Finite diagnostic checks of aligned digit-end necessary constraints (the MD carries the general proof).
let aligned=0;
for(let r=2;r<=30;r++){
  let K=pow(r),e=(K-1n)/9n;
  // K=+/-1 mod11 and binary ending constraints in p=3r+1.
  for(let k=0;k<=2;k++)for(let l=1;l<=2;l++){
    if(mod(BigInt(9*l-10*k)*K-BigInt(9*k+l),11n)!==0n)continue;
    assert.equal(r%2,0);assert.equal(k,l);assert(![0,1].includes((10-l-1)%10));aligned++;
  }
  for(let k of [0,9,10])for(let l of [9,10]){
    if(mod((2n-10n*K)*BigInt(k)-(2n*K+1n)*BigInt(l),11n)!==0n)continue;
    assert.equal(k,l);assert.equal(r%2,0);
    let u=mod(91n*(90n-BigInt(l)),100n);assert(![0n,1n,10n,11n].includes(u));aligned++;
  }
  for(let k of [-1,9]){if(mod(-10n-BigInt(k)*K,11n)!==0n)continue;assert.equal(k,-1);assert.equal(r%2,1);assert((10n*K+1n-10n*e)/110n>K/90n);assert((10n*K+1n-e)/110n<K/10n);aligned++;}
}
console.log(JSON.stringify({literalFlat:flat,under,firstTwoGrowth:over,carryFree:safeCarryFree,carryCorrection:correction,actualCarryColumns:cols,alignedNecessaryCases:aligned}));
