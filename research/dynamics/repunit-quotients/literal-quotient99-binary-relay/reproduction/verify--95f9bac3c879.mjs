import fs from 'node:fs';
import assert from 'node:assert/strict';
const get=f=>JSON.parse(fs.readFileSync(new URL(f,import.meta.url),'utf8'));
const a=get('./relay.json'),b=get('./full-start-prefix.json');
const r0=eval(a.verify+'\ntest()');
assert.deepEqual(r0,a.receipt);
const r1=eval(b.source+'\nrun(6)');
assert.deepEqual(r1,b.result);
const r2=eval(b.source+'\n'+b.verify+'\nvalidate()');
assert.deepEqual(r2,b.literalValidation);
const R=n=>BigInt([...String(n)].reverse().join('')),counts=[0,0,0,0];let n0=0;
for(let w=1;w<=11;w++)for(let m=0;m<1<<(w-1);m++){
 let W=BigInt(w===1?'1':'1'+m.toString(2).padStart(w-1,'0')),N=99n*W;
 if(String(N).length!==w+2)continue;n0++;
 for(let t=0;t<4;t++){N+=R(N);if(/^[01]+$/.test(String(N/99n)))counts[t]++;}
}
assert.deepEqual({n0,counts},b.small);
console.log('PASS relay',r0,'prefix',r1.map(x=>[x.n,x.hit]),'literal',r2.checks,'small',n0,counts);
