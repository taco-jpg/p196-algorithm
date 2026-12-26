// Node.js reproduction for the unconditional 32-edge finite exclusions.
// Usage: node reproduce-nine53.mjs Spec.lean
// Pin Spec.lean to Git blob de7351243e4138128234e625253cd72c0a45e6e8.
// This is a diagnostic, not Lean kernel verification or a SAT solver.
import fs from 'node:fs';
import crypto from 'node:crypto';
const spec=fs.readFileSync(process.argv[2],'utf8');
const blob=crypto.createHash('sha1').update('blob '+Buffer.byteLength(spec)+'\0').update(spec).digest('hex');
if(blob!=='de7351243e4138128234e625253cd72c0a45e6e8') throw Error('wrong input blob '+blob);
const left=JSON.parse(spec.match(/def leftRows[^=]*:=\s*(\[[\s\S]*?\])\s*def leftRow/)[1]);
const ps=[[12,10,2,12,8,4],[12,10,2,16,13,18],[12,10,2,16,18,8],[12,10,2,18,11,4],[12,14,12,11,13,18],[12,14,12,11,18,8],[12,14,12,13,11,4],[12,14,12,16,8,4]];
function norm(a,c){let d=[];for(let x of a){d.push((x+c)%10);c=Math.floor((x+c)/10)}return [d,c]}
const cut=t=>Math.floor((t+3)/4),row=t=>left[t%8],lo=(t,j)=>norm(row(t).slice(0,j%20),norm([...row(t),...row(t)],0)[1])[1],hi=(t,j)=>norm(row(t).slice(j%20).reverse(),norm([...row(t),...row(t)].reverse(),0)[1])[1],hd=(t,j)=>(row(t)[j%20]+hi(t,j+1))%10,head=t=>({25:[6,8],26:[12,17],27:[9,14],45:[4,9]}[t%80]||[row(t)[cut(t)%20]]);
const port=Array.from({length:240},(_,t)=>({lo:lo(t,cut(t)),hi:hi(t,cut(t)),hd:hd(t,cut(t)+19),moving:t%4===0,even:t%2===0,consume:row((t+1)%240)[cut(t)%20],target:head((t+1)%240)}));
function next(t,a,c){if(!a.length)return null;const p=port[t],l=norm(a,p.lo)[0],h=norm([...a].reverse(),c);if(h[1]!==p.hi)return null;const d=h[0].reverse();let z=l.map((v,i)=>v+(p.even?(i?d[i-1]:p.hd):d[i]));if(p.moving){if(z[0]!==p.consume)return null;z=z.slice(1)}return p.target.includes(z[0]??0)?z:null}
function test(n,t,a,memo){if(!n)return true;const key=n+';'+t+';'+a.join(',');if(memo.has(key))return memo.get(key);let yes=false;for(let c=0;c<2;c++){const z=next(t,a,c);if(z&&test(n-1,(t+1)%240,z,memo)){yes=true;break}}memo.set(key,yes);return yes}
const range=Array.from({length:19},(_,i)=>i),results=[];
for(const phase of [53,133,213])for(const p of ps){let count=0,yes=0,memo=new Map();for(const a of range)for(const d of range)for(const e of range){count++;if(test(32,phase,[...p,a,d,e],memo))yes++}results.push({phase,p,count,yes})}
console.log(JSON.stringify(results,null,2));if(results.some(x=>x.count!==6859||x.yes!==0))process.exitCode=1;
