'use strict';
const assert=require('node:assert/strict');
const D=s=>Array.from({length:Math.floor(s.length/2)},(_,i)=>Number(s[i])-Number(s.at(-1-i)));
const y=d=>d.map(x=>Math.max(x,0)).join('')+d.slice().reverse().map(x=>Math.max(-x,0)).join('');
const reverse=s=>BigInt([...s].reverse().join(''));
const pow10=n=>10n**BigInt(n);
function step(s,g){
 const p=pow10(s.length),d=BigInt(s)-reverse(s);
 if(!d)return null;
 const ell=d<0n?1:0;
 let u=String((ell?p-1n:0n)+d).padStart(s.length,'0');
 if(g)u=(ell?'9':'0')+u;
 let tr=0;
 while(u.length>1&&u[0]===u.at(-1)){u=u.slice(1,-1);tr++}
 return u.length>=2?{s:u,tr,ell}:null;
}
const V=[],E=[];
for(let d=-9;d<=9;d++)if(d)for(let e=-9;e<=9;e++)V.push([d,e].join(','));
for(let k of V){
 const x=y(k.split(',').map(Number));
 for(let a=0;a<=4;a++)for(let b=0;b<=4;b++){
  const cal=[1,...Array(a).fill(0),1,...Array(b).fill(0)];
  let s=x,n=0,ok=true;
  for(let g of cal){const t=step(s,g);if(!t){ok=false;break}n+=t.tr;s=t.s}
  if(ok&&s.length===4&&n===1)E.push([k,D(s).join(','),a,b]);
 }
}
let live=new Set(V),sizes=[live.size];
for(;;){
 let n=new Set(E.filter(e=>live.has(e[1])).map(e=>e[0]));
 sizes.push(n.size);
 if(n.size===live.size)break;
 live=n;
}
assert.equal(V.length,342);assert.equal(E.length,1056);assert.equal(live.size,0);
// Exact arbitrary-width local eraser example, before trimming:
let q='50';
const eraser=[];
for(let g of [1,1,0]){
 const P=pow10(q.length),delta=BigInt(q)-reverse(q),ell=delta<0n?1:0;
 q=String((ell?P-1n:0n)+delta).padStart(q.length,'0');
 if(g)q=(ell?'9':'0')+q;
 eraser.push(q);
}
assert.deepEqual(eraser,['045','9504','5445']);
console.log(JSON.stringify({vertices:V.length,edges:E.length,gfp:sizes,eraser,scope:'exact rank-two same-Opp two-G one-trim return only'}));
