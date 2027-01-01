const assert=require("node:assert/strict");
const p=n=>10n**BigInt(n),R=n=>(p(n)-1n)/9n,rev=n=>BigInt([...String(n)].reverse().join(''));
let cases=0;
function check(P){
  let d=P.length,m=d+5,X=p(m),Y=10n*X,Pn=BigInt(P||"0"),b=3n*X/10n+23n,V=4n*p(m-3)+100n*Pn+17n,B=b+V+1n;
  assert.equal(P,[...P].reverse().join(''));
  let rv=BigInt([...String(V).padStart(m,'0')].reverse().join(''));
  assert.equal(rv,10n*V+67n*X/100n+230n);
  let c=0,C=0n;for(let i=0;i<m;i++){c=+(Number(b/p(i)%10n+V/p(i)%10n)+c>=10);if(i<m-1)C=10n*C+BigInt(c);}
  assert.equal(c,0);assert.equal(C,X/100n);
  let N=(X-1n)*(b*X+B),N1=N+rev(N),comp=[...P].map(x=>9-Number(x)).join(''),Q=BigInt("125"+comp+"61"+"984"+P+"38");
  assert.equal(N1,(Y-1n)*Q);assert.equal(Q,13n*X*X/100n-1051n*X/50n+21n-V*(X-1n));
  let delta=Pn-4n*R(d);assert.equal(N%(Y-1n),Y-X/1000n-90n*delta);
  assert.notEqual(N%(Y-1n),0n);assert.equal(N1%(X-1n),99n*X/100n);
  assert.equal(N.toString().length,3*m);assert.equal(N1.toString().length,3*m+1);
  assert.equal(N.toString().at(0),'3');assert.equal(N.toString().at(-1),'9');assert.equal(N1.toString().at(0),'1');assert.equal(N1.toString().at(-1),'2');
  assert.notEqual(N,rev(N));assert.notEqual(N1,rev(N1));cases++;
}
for(let d of [...Array.from({length:24},(_,i)=>i),45,100,251,500]){
  for(let a=0;a<10;a++)check(String(a).repeat(d));
  for(let t=0;t<5;t++){let left=Array.from({length:Math.floor(d/2)},(_,i)=>String((i*7+i*i+t*3)%10)).join('');check(left+(d%2?String(t*2):"")+[...left].reverse().join(''))}
}
console.log(JSON.stringify({cases,actualG:cases,safeRows:cases*2,rankGain:cases,oldFactorRelease:cases}));
