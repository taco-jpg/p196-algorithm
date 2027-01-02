'use strict';
const assert=require('node:assert/strict');
const O0=[13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7],O1=[4,6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15],rot=w=>[...w.slice(10),...w.slice(0,10)],O=[O0,O1,rot(O0),rot(O1)];
const R0=[11,12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17],R1=[10,10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8],R=[R0,R1,rot(R0),rot(R1)];
const I=[[0,9,18,9],[1,1,17,17],[9,6,9,12],[5,13,13,5]],J=[[10,10,8,8],[9,2,9,16],[2,16,16,2],[10,9,8,9]];
const carry=(w,c)=>w.reduce((a,x)=>Math.floor((a+x)/10),c);
function norm(w){let c=carry(w,0),d=[];assert.equal(c,carry(w,1));for(let x of w){let v=x+c;d.push(v%10);c=Math.floor(v/10)}return d;}
function step(w,g){let l=norm(w),r=norm([...w].reverse()).reverse();return l.map((x,i)=>x+r[(i+w.length-g)%w.length])}
const pairs=w=>w.map((x,i)=>[x,w[(i+1)%w.length]]);
for(let t=0;t<4;t++){assert.deepEqual(step(O[t],1),R[t]);assert.deepEqual(step(R[t],0),O[(t+1)%4]);assert.deepEqual(step(I[t],1),J[t]);assert.deepEqual(step(J[t],0),I[(t+1)%4]);}
for(let w of [...O,...R,...I,...J])assert.ok(pairs(w).every(([a,b])=>!(a===9&&b===9)));
let Oset=new Set(O.flatMap(pairs).map(p=>p.join(','))),Iset=new Set(I.flatMap(pairs).map(p=>p.join(',')));for(let p of Oset)assert.ok(!Iset.has(p));
const sum=w=>w.reduce((a,b)=>a+b,0),alt=w=>w.reduce((a,b,i)=>a+((i%2)?-b:b),0);
for(let w of O){assert.equal(sum(w),180);assert.equal(alt(w),-44)}
for(let w of I){assert.equal(sum(w),36);assert.equal(alt(w),0)}
const phase=[[0,1,0],[1,0,null],[1,1,3],[2,0,null],[2,1,9],[3,0,null],[3,1,6],[0,0,null],[0,1,0]];
for(let t=0;t<8;t++){const [m,e]=phase[t],[k,f]=phase[t+1];assert.equal((m+e)%4,k);assert.equal(1-e,f);}
console.log('PASS 16 exact cyclic q/r transitions, tie-run1, disjoint pair alphabets, raw/alternating charges, eight-epoch center-index ledger');
