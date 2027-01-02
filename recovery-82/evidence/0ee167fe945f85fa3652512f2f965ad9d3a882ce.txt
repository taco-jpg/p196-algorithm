"use strict";
const assert=require("node:assert/strict");
const rev=n=>BigInt(String(n).split("").reverse().join(""));
const step=n=>n+rev(n);
function raw(q,c=null){let L=2*q.length+(c===null?0:1),a=Array(L).fill(0);for(let i=0;i<q.length;i++){a[i]=Math.min(9,q[i]);a[L-1-i]=q[i]-a[i]}if(c!==null)a[q.length]=c/2;return BigInt(a.join(""))}
function fold(n){let s=String(n),m=Math.floor(s.length/2);return {q:Array.from({length:m},(_,i)=>+s[i]+ +s[s.length-1-i]),c:s.length%2?2*+s[m]:null}}
let cases=0;
for(let x of [7,8])for(let b of [7,8])for(let t of [7,8,17,18])for(let k of [1,2,4,11,31,100,301]){
 const d=+(t>=10),P=[2*x+1,2*b+d,2*t-20*d+1,2*b+d,2*x+1],Z=P.map(v=>v-9),H=[Z[0],...Z.slice(1).map((v,i)=>v+Z[i]),Z.at(-1)];
 assert.deepEqual(H,[...H].reverse());assert.ok(H.some(v=>v>=10));assert.ok(H[0]>=1&&H[0]<=8);
 let n0=raw([x,b+10,t,b,x,...Array(k).fill(9),14]),n1=step(n0),n2=step(n1);
 assert.equal(String(n1).length,String(n0).length);assert.equal(String(n2).length,String(n1).length+1);
 assert.deepEqual(fold(n1),{q:[...P,...Array(k+1).fill(9)],c:null});
 assert.deepEqual(fold(n2),{q:[...H,...Array(k).fill(0)],c:0});
 for(let n of [n0,n1,n2])assert.notEqual(n,rev(n));
 // A fixed finite seed m with folded head H. The next value of n2
 // equals the next value of the genuine duplicate-cap insertion m|0^(2k+1)|m.
 let m=raw(H.slice(0,3)),s=String(m),dup=BigInt(s+"0".repeat(2*k+1)+s);
 assert.deepEqual(fold(dup),fold(n2));assert.equal(step(dup),step(n2));
 cases++;
}
console.log(JSON.stringify({cases,allTrueFG:true,all3Nonpal:true,allPalHead:true,allExactDuplicateAlias:true}));
