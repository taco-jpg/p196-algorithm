const assert=require("node:assert/strict");
const rev=n=>BigInt([...String(n)].reverse().join(""));
const f=n=>n+rev(n);
let pairs=0;
for(let a=2;a<=100;a++){
  let T=10n**BigInt(a),K=(T-1n)**2n,S=(10n*T-1n)**2n,Y=11n*T*(10n*T-1n);
  assert.equal(f(S),Y);
  assert.notEqual(S,rev(S));
  for(let c of [19n,28n,37n,46n]){
    let N=c*K;
    assert.equal(f(N),Y);
    assert.notEqual(N,rev(N));
    assert.equal(String(N).length,2*a+2);
    assert.equal(String(S).length,2*a+2);
    pairs++;
  }
}
console.log("PASS",pairs,"literal common-next pairs");
