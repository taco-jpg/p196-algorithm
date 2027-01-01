import fs from 'node:fs';import assert from 'node:assert/strict';
const p=JSON.parse(fs.readFileSync(new URL('./packet.json',import.meta.url),'utf8'));
const gen=Function(p.generator+';return case0;')();
const scan=Function(p.polynomialSource+';return scan();');
assert.deepStrictEqual(scan(),p.polynomial);
const factors=Function(p.factorSource+';return factors;')();
assert.deepStrictEqual(p.polynomial.map(x=>({s:x.sign,rows:x.rows.map(y=>({t:y.t,f:factors(y.P,y.r)}))})),p.allBinomial);
const helpers=Function(p.polynomialSource+';return {step};')();
for(const x of p.polynomial)for(const row of x.rows){
 const P=row.P.map(BigInt),z=helpers.step(P,row.r);
 assert(z.cap<=12&&row.r===0&&z.r===0&&!z.pal);
 let diff=z.P.map((a,i)=>a-2n*P[i]);while(diff.at(-1)===0n)diff.pop();
 const abs=a=>a<0n?-a:a,lead=abs(diff.at(-1));
 assert(lead>0n&&diff.slice(0,-1).every(a=>abs(a)<lead));
 let rem=[0n,0n];for(let i=0;i<P.length;i++)rem[i%2]+=P[i]*1000n**BigInt(4-Math.floor(i/2));
 if(row.roots.includes(3)){
   let c=P.slice(),q=Array(P.length-2).fill(0n);
   for(let i=c.length-1;i>=2;i--){assert(c[i]%1000n===0n);q[i-2]=c[i]/1000n;c[i-2]+=q[i-2];c[i]=0n}
   assert(c[0]===0n&&c[1]===0n&&q.reduce((a,b)=>a+b,0n)%9n===0n);
 }else if(x.sign<0)assert.deepStrictEqual(rem,[0n,989010000000000000n]);
 else assert.deepStrictEqual(rem,[99000000000000n,-99000000000000n]);
}
let rows=0;const rev=n=>BigInt(String(n).split('').reverse().join(''));
for(const m of [5,7,9,11,13,15,17,19,21,23,41,81,101,201])for(const sign of [-1,1]){
 const x=gen(m,sign);assert(x.skew&&x.alias&&x.rank&&x.pals.every(v=>!v));const R=10n**BigInt(m+2);let N=BigInt(x.M),stop=sign<0?4:1;
 for(let t=0;t<=stop;t++){assert(N!==rev(N));assert.equal(N%(R-1n)===0n,t<stop);rows++;if(t<stop)N+=rev(N)}
}
console.log('PASS: arithmetic aliases, 28 literal parameter cases, '+rows+' continued rows, exact symbolic receipts and factor selectors.');
