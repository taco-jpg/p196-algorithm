"use strict";
const assert=require("node:assert/strict");
const G=[1,0,1,1],P=[13,5,9,5,9],A=[1,3,7,7,3,1,9,5,9],B=[1,3,3,1,9,5,9,5,9];
const seam=[9,3,20,2],init=[40,4,40,40];
const fields=(g,s)=>s===(g?40:4)?[0,g,g?1:-1,false]:g?[Math.floor(s/20),Math.floor(s/10)%2,s%10,true]:[Math.floor(s/2),s%2,-1,true];
const next=(g,s,q,b)=>{let[l,v,d,st]=fields(g,s);if(q<0||q>18||(!st&&!q)||Math.floor((q+b)/10)!==v)return null;let u=Math.floor((q+l)/10);return [g?20*u+10*b+(q+b)%10:2*u+b,(q+l)%10+(g?d:(q+b)%10)]};
const portsP=[[23,1,10,20],[5,1,10,29],[9,3,10,29],[5,3,31,0],[9,3,20,2]];
const dec3=s=>[s%40,Math.floor(s/40)%4,Math.floor(s/160)];
const portsA=[2001,3243,2047,3327,2003,3241,2049,5085,3329].map(s=>[...dec3(s),2]);
const portsB=[2001,1603,3523,4681,2049,5085,5089,5085,3329].map((s,i)=>[...dec3(s),[13,21,2,13,21,2,2,2,2][i]]);
function walk(word,p,ports){let rows=[[],[],[],[]];for(let i=0;i<word.length;i++){let q=word[i],P1=ports[i];for(let j=0;j<4;j++){let z=[0,1].map(b=>next(G[j],p[j],q,b)).find(z=>z&&z[0]===P1[j]);assert(z);q=z[1];rows[j].push(q)}p=P1}return {p,rows}}
let a=walk(A,seam,portsA),b=walk(B,seam,portsB),p=walk(P,init,portsP);
for(let x of [a,b,p])assert.deepEqual(x.p,seam);assert.deepEqual(a.rows[3],Array(9).fill(4));assert.deepEqual(b.rows[3],a.rows[3]);assert.deepEqual(p.rows[3],[1,0,9,10,2]);
// Real terminal c0=0: across first G creates extra9/no center; F emits0/no center;
// third G emits1 with center0; fourth G emits [3,1] and no center. The last
// ordinary cut pairs are (l,h): (0,0), (1,1), (1,1), (0,0) before epilogue.
function term(g,s,c){let[l,v,d,st]=fields(g,s);return(st||c>0)&&(c===null?l===v:c<=18&&c%2===0&&Math.floor((c+l)/10)===v)}
function end(g,s,c){assert(term(g,s,c));let[l,v,d]=fields(g,s);return {extra:g&&c!==null?(c+l)%10+d:null,center:g?(c===null?2*d:null):(c===null?null:2*((c+l)%10))}}
let E=[[],[9],[0],[1]],C=[0,null,null,0],out=[];
for(let j=0;j<4;j++){let s=seam[j],raw=[];for(let q of E[j]){let z=[0,1].map(b=>next(G[j],s,q,b)).find(z=>z&&term(G[j],z[0],C[j]));assert(z);s=z[0];raw.push(z[1])}let v=end(G[j],s,C[j]);if(v.extra!==null)raw.push(v.extra);out.push([raw,v.center]);if(j<3){assert.deepEqual(raw,E[j+1]);assert.equal(v.center,C[j+1]);}}
assert.deepEqual(out[3],[[3,1],null]);
// Numeric representative, all k≥0 are proved by exact port concatenation above.
// finite independent smoke checks enumerate every 2^k tape k≤7.
const mk=(q,c)=>BigInt(q.map(x=>Math.min(x,9)).join("")+String(c/2)+q.map(x=>Math.max(0,x-9)).reverse().join(""));
const rev=n=>BigInt([...n.toString()].reverse().join("")),f=n=>n+rev(n),fold=n=>{let x=[...n.toString()].map(Number),m=Math.floor(x.length/2);return [x.slice(0,m).map((d,i)=>d+x[x.length-1-i]),x.length%2?2*x[m]:null]};
let cases=0;
for(let k=0;k<=7;k++){let target=null;for(let mask=0;mask<(1<<k);mask++){
 let n=mk(P.concat(...Array.from({length:k},(_,i)=>mask>>i&1?B:A)),0),G0=[];
 for(let t=0;t<4;t++){assert(n!==rev(n));let z=f(n);G0.push(+(z.toString().length>n.toString().length));n=z}
 assert.deepEqual(G0,G);assert.deepEqual(fold(n),[[1,0,9,10,2,...Array(9*k).fill(4),3,1],null]);assert(n!==rev(n));let z=f(n);assert(z!==rev(z));if(target!==null)assert.equal(z,target);target=z;cases++;
}}
console.log(JSON.stringify({cases,seam,source:P,tiles:[A,B],rows:[p.rows,a.rows,b.rows],terminal:out,final:"[1,0,9,10,2] 4^(9k) [3,1]; even",numericCommonFuture:5}));