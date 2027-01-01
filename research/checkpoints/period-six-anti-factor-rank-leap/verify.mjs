import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const p=JSON.parse(readFileSync(new URL('./packet.json',import.meta.url),'utf8'));
for(const [source,receipt] of [['mitm','mitmReceipt'],['verify','verifyReceipt'],['denom91Source','denom91'],['polySource','poly']]) assert.deepStrictEqual(eval(p[source]),p[receipt]);
let hits=[],checks=0;for(const x of p.poly.trace.slice(5)){const r=x.Rmin,s=6*r+1,N=BigInt(x.R.map(([q,a,b])=>q.repeat(a*r+b)).join(''));for(let m=3*s+1;m<String(N).length;m++){checks++;if(N%(10n**BigInt(m)-1n)===0n)hits.push([x.t,r,m]);}}
assert.equal(checks,14714);assert.deepStrictEqual(hits,[]);
console.log('exact rank leap, four factor phases, 100-clock symbolic continuation, and finite contact selector replayed');
