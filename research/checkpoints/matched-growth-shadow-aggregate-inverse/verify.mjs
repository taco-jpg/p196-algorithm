import fs from 'node:fs';
import assert from 'node:assert/strict';
const p=JSON.parse(fs.readFileSync(new URL('./packet.json',import.meta.url),'utf8'));
for(const name of ['uniform','left','right']){
 const got=eval(p.sources[name]+'\nrun(15)');
 assert.deepEqual(got,p.receipts[name]);
 console.log(name,got.hist.map(x=>[x.n,x.im,x.inf,x.missInf]));
}
const literal=eval(p.sources.literal+'\nliteral(5)');
assert.deepEqual(literal,p.receipts.literal);
for(const [k,name] of [[0,'left'],[1,'right'],[2,'uniform']]){
 const got=eval(p.sources[name]+`\n(()=>{let D=image(L0).D,M=new Set();for(let m=2;m<=6;m++){let s=[1];function rec(){if(s.length<m){for(let a of s.length===1?[4,5]:[1,2,3,4,5,6,7,8]){if(!ai.has(a))continue;s.push(a);rec();s.pop()}return;}for(let w of m<=5?[null,0,1,2,3,4,5,6,7,8,9]:[null]){let tape=[...s,...(w===null?[]:[w+10])],u=D.s;if(tape.some(a=>!ai.has(a)))continue;for(let a of tape)u=D.t[u][ai.get(a)];if(D.F[u])M.add(tape.join(','));}}rec();}return [...M].sort();})()`);
 assert.deepEqual(got,literal.sets[k]);
 console.log(name,'literal target set size',got.length);
}
console.log('PASS',literal.total,literal.valid,literal.counts);
