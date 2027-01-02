'use strict';
const assert=require('node:assert/strict');
const W=[[0,9,18,9],[1,1,17,17],[9,6,9,12],[5,13,13,5]],D=[[5,4,4,5],[0,10,9,11],[1,1,8,8],[11,6,10,3]];
const O0=[13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7],O1=[4,6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15],rot=(w,k)=>[...w.slice(k),...w.slice(0,k)],O=[O0,O1,rot(O0,10),rot(O1,10)];
function out(q,c){let r=[];for(let x of q){c=Math.floor((x+c)/10);r.push(c)}return r;}
function cyc(q){let a=out(q,0).at(-1),b=out(q,1).at(-1);assert.equal(a,b);return out(q,a);}
function red(w){let q=w.map(x=>18-x),l=cyc(q),h=cyc([...q].reverse()).reverse();return q.map((x,i)=>{let a=x-9*h[i],b=x-9*l[i];assert.ok(a>=0&&a<=9&&b>=0&&b<=9);assert.ok(a===b||a===0&&b===9||a===9&&b===0);return a===b?a:a===0?10:11})}
const pairs=w=>w.map((x,i)=>[x,w[(i+1)%w.length]]);
for(let i=0;i<4;i++)assert.deepEqual(red(W[i]),rot(D[(i+1)%4],2));
const expect=[[5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,6,3,10,2],[5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3]];
expect.push(rot(expect[0],10),rot(expect[1],10));for(let i=0;i<4;i++)assert.deepEqual(red(O[i]),expect[i]);
let a=new Set(expect.flatMap(pairs).map(x=>x.join(','))),b=new Set(D.flatMap(pairs).map(x=>x.join(',')));for(let p of a)assert.ok(!b.has(p));
for(let w of [...W,...O])assert.ok(pairs(w).every(([x,y])=>!(x===9&&y===9)));
console.log('PASS four exact physical-complement cyclic phase maps, four exterior reduced tiles, zero shared adjacent pairs, strict-reset halos; no trajectory tests');
