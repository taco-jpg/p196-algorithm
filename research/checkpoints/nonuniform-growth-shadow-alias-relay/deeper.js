"use strict";
const assert=require("node:assert/strict");
const G=[1,0,1,0,1,1],P=[15,6,5,7,2,2,0,9],C=[1,9,13,9,1,9,0,2,2],D=[8,3,0,3,8,2,2,0,9],A=[1,3,7,7,3,1,9,5,9],B=[1,3,3,1,9,5,9,5,9];
const seam=[9,1,9,3,20,2],mid=[2,1,9,3,20,2],init=[40,4,40,4,40,40];
const fields=(g,s)=>s===(g?40:4)?[0,g,g?1:-1,false]:g?[Math.floor(s/20),Math.floor(s/10)%2,s%10,true]:[Math.floor(s/2),s%2,-1,true];
const next=(g,s,q,b)=>{let[l,v,d,st]=fields(g,s);if(q<0||q>18||(!st&&!q)||Math.floor((q+b)/10)!==v)return null;let u=Math.floor((q+l)/10);return [g?20*u+10*b+(q+b)%10:2*u+b,(q+l)%10+(g?d:(q+b)%10)]};
const portsP=[[25,1,23,1,10,20],[6,3,5,1,10,29],[5,3,4,1,10,29],[7,2,5,1,10,29],[2,2,9,3,10,29],[2,0,9,3,39,19],[0,1,5,3,31,20],[9,1,9,3,20,2]];
const portsC=[[12,3,1,2,12,2],[10,2,3,1,20,2],[23,0,7,3,12,2],[29,1,7,3,20,2],[1,3,3,2,12,2],[9,2,1,1,20,2],[0,2,9,3,12,2],[2,0,5,3,31,2],[2,1,9,3,20,2]];
const portsD=[[8,3,1,2,12,2],[3,2,3,1,20,2],[0,0,7,3,12,2],[3,1,7,3,20,2],[8,3,3,2,12,2],[2,2,1,1,20,2],[2,0,9,3,12,2],[0,1,5,3,31,2],[9,1,9,3,20,2]];
function walk(word,p,ports){let rows=G.map(()=>[]);for(let i=0;i<word.length;i++){let q=word[i],P1=ports[i];for(let j=0;j<G.length;j++){let z=[0,1].map(b=>next(G[j],p[j],q,b)).find(z=>z&&z[0]===P1[j]);assert(z);q=z[1];rows[j].push(q)}p=P1}return {p,rows}}
let p=walk(P,init,portsP),a=walk(C,seam,portsC),b=walk(D,mid,portsD);
assert.deepEqual(p.p,seam);assert.deepEqual(a.p,mid);assert.deepEqual(b.p,seam);
for(let x of [a,b]){assert.deepEqual(x.rows[1],A);assert.deepEqual(x.rows[5],Array(9).fill(4))}
assert.deepEqual(p.rows[1],[13,5,4,5,9,9,5,9]);assert.deepEqual(p.rows[5],[1,0,9,9,9,18,9,3]);
function term(g,s,c){let[l,v,d,st]=fields(g,s);return(st||c>0)&&(c===null?l===v:c<=18&&c%2===0&&Math.floor((c+l)/10)===v)}
function finish(j,qs,c,rows){if(j===G.length)return rows;let g=G[j],p=seam[j];function go(i,s,q){if(i===qs.length){if(!term(g,s,c))return null;let[l,v,d]=fields(g,s),X=g&&c!==null?(c+l)%10+d:null,z=g?(c===null?2*d:null):(c===null?null:2*((c+l)%10)),Q=X===null?q:[...q,X];return finish(j+1,Q,z,[...rows,[Q,z]])}for(let b=0;b<2;b++){let a=next(g,s,qs[i],b);if(a){let Z=go(i+1,a[0],[...q,a[1]]);if(Z)return Z}}return null}return go(0,p,[])}
const terminal=finish(0,[],2,[]);assert.deepEqual(terminal,[[[11],null],[[3],null],[[12],6],[[5],14],[[6,10],null],[[8,7],2]]);
const rev=n=>BigInt([...n.toString()].reverse().join("")),f=n=>n+rev(n),mk=(q,c)=>BigInt(q.map(x=>Math.min(x,9)).join("")+(c===null?"":String(c/2))+q.map(x=>Math.max(0,x-9)).reverse().join(""));
const fold=n=>{let x=[...n.toString()].map(Number),m=Math.floor(x.length/2);return [x.slice(0,m).map((d,i)=>d+x[x.length-1-i]),x.length%2?2*x[m]:null]};
let cases=0;
for(let k=0;k<=5;k++){
 let n=mk(P.concat(...Array.from({length:k},()=>[...C,...D])),2),g0=[],age2=null;
 for(let t=0;t<6;t++){assert(n!==rev(n));let s=f(n);g0.push(+(s.toString().length>n.toString().length));n=s;if(t===1)age2=n}
 assert.deepEqual(g0,G);assert.deepEqual(fold(n),[[1,0,9,9,9,18,9,3,...Array(18*k).fill(4),8,7],2]);assert(n!==rev(n));let common=f(n);assert(common!==rev(common));
 assert.deepEqual(fold(age2),[[13,5,4,5,9,9,5,9,...Array.from({length:2*k},()=>A).flat(),3],null]);
 for(let mask=0;mask<(1<<(2*k));mask++){
  let N=mk([13,5,4,5,9,9,5,9,...Array.from({length:2*k},(_,j)=>mask>>j&1?B:A).flat(),3],null);
  for(let t=0;t<5;t++){assert(N!==rev(N));N=f(N)}assert.equal(N,common);cases++;
 }
}
console.log(JSON.stringify({cases,source:P,tiles:[C,D],seam,mid,calendar:G,prefixRows:p.rows,bodyRows:[a.rows,b.rows],terminal,final:"[1,0,9,9,9,18,9,3] 4^(18k) [8,7]; c2",commonFuture:7}));