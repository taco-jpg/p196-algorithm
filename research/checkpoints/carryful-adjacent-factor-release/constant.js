const assert=require('node:assert/strict');
const p=n=>10n**BigInt(n),R=n=>(p(n)-1n)/9n,rev=n=>BigInt([...String(n)].reverse().join(''));
let cases=0;
for(let m of [...Array.from({length:97},(_,i)=>i+4),127,256,501,1000]){
  let X=p(m),Y=10n*X,b=3n*X/10n+23n,V=400n*R(m-4)+17n,U=b+V,B=U+1n;
  assert.equal(U,(137n*X-2000n)/450n);
  assert.equal(rev(b),32n*X/100n+3n);
  let RV=BigInt([...String(V).padStart(m,'0')].reverse().join(''));
  assert.equal(RV,(643n*X-40000n)/900n);
  let c=0,C=0n;
  for(let i=0;i<m;i++){
    let t=Number((b/p(i))%10n+(V/p(i))%10n)+c;
    c=+(t>=10);if(i<m-1)C=10n*C+BigInt(c);
  }
  assert.equal(c,0);assert.equal(C,X/100n);
  let N=(X-1n)*(b*X+B),N1=N+rev(N),Q=BigInt("12"+"5".repeat(m-4)+"6198"+"4".repeat(m-4)+"38");
  assert.equal(N1,(Y-1n)*Q);
  assert.equal(-101n+110n*(rev(b)-b)-100n*V+10n*RV+110n*C,Y-1n);
  assert.equal(N%(Y-1n),Y-X/1000n);
  assert.equal(N1%(X-1n),99n*X/100n);
  assert.equal(N.toString().length,3*m);assert.equal(N1.toString().length,3*m+1);
  assert.equal(N.toString().at(0),'3');assert.equal(N.toString().at(-1),'9');
  assert.equal(N1.toString().at(0),'1');assert.equal(N1.toString().at(-1),'2');
  assert.notEqual(N,rev(N));assert.notEqual(N1,rev(N1));
  cases++;
}
console.log(JSON.stringify({cases,actualG:cases,safeRows:2*cases,rankGain:cases,oldFactorRelease:cases}));
