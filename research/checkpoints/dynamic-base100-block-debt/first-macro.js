'use strict';
const assert=require('node:assert/strict');
const r=x=>10*(x%10)+Math.floor(x/10);
const all=k=>Array.from({length:2**k},(_,w)=>Array.from({length:k},(_,j)=>(w>>j)&1));
const e=x=>x%10-Math.floor(x/10), p=x=>x%10+Math.floor(x/10);
const z1=(a,b)=>88-78*b+a;
const z2=(a,b)=>77-47*b-8*a;
const z3=(a,b,c)=>55+15*b-16*a-10*c;
function test(raw,carry){for(let c=0;c<=10;c++)assert.equal(Math.floor((raw+c)/100),carry)}
for(const [a,b,c] of all(3)){
 let q=z1(a,b)+10*r(z1(c,b)),C=9-9*b+c;test(q,C);
 assert.equal(q%100+(9-9*a+b),z2(a,b));
 q=z2(a,b)+10*r(z2(c,b));C=8-8*b+2*c;test(q,C);
 assert.equal(q%100+(8-8*a+2*b),z3(a,b,c));
}
const q4=(a,b,c)=>z3(a,b,c)+10*r(z3(c,b,a));
const C4=(...v)=>Math.floor(q4(...v)/100);
for(const w of all(3))test(q4(...w),C4(...w));
const z4=(x,a,b,c)=>q4(a,b,c)%100+C4(x,a,b);
const q5=(x,a,b,c,y)=>z4(x,a,b,c)+10*r(z4(y,c,b,a));
const C5=(...v)=>Math.floor(q5(...v)/100);
for(const w of all(5))test(q5(...w),C5(...w));
const z5=(x,y,a,b,c,d)=>q5(y,a,b,c,d)%100+C5(x,y,a,b,c);
let allowed=[];
for(const w of all(6)){
 let x=z5(...w),y=z5(...w.slice().reverse());
 let gate=w[1]===w[4]&&w[2]===w[3];
 assert.equal(e(x)===e(y),gate);
 if(gate){assert.equal(x,y);allowed.push({w:w.join(''),z:x,p:p(x)});}
}
assert.equal(allowed.length,16);
assert.deepEqual([...new Set(allowed.map(x=>x.p))].sort((a,b)=>a-b),[4,7,11,14]);
console.log(JSON.stringify({cases:64,allowed,scope:'Interior exact GFFFG; any equal-e target forces adjacent source bits equal away from boundary. No head/center closure or all-calendar exclusion.'}));
