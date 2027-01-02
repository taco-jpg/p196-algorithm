'use strict';
const assert=require('node:assert/strict');
const P=[[10,4,0],[0,4,0],[4,10,0],[3,1,0],[3,11,0],[3,10,1],[4,10,0]],U=[[4,9,1],[4,10,0],[4,0,0],[4,10,0]],V=[[4,9,1],[4,10,0],[3,1,0],[10,4,0],[9,4,1],[11,3,0],[10,3,1],[10,4,0],[9,4,1],[10,4,0],[10,3,1],[10,4,0],[10,3,1]];
const table=[{"Cs":[[10,0,4,3,3,3,4],[4,4,3,10,9,11,10,10,9,10,10,10,10,7,3,4,3,4,4,4,3,3,4,4,1,10,9],[10,10,11,1,10,4,4,4,14,4,4,14,10,5,14,13,13,13],[14,5,7,14,12,14,14,14,13,13,14,13,17]],"Ws":[[4,4,4,4],[10,0,10,9],[14,4,14,13]],"center":null,"flag":1},{"Cs":[[1,1,4,7,6,6,7],[8,8,7,4,1,2,3,2,1,1,2,2,2,8,10,7,7,7,8,8,7,6,7,8,5,2,1],[1,2,3,3,2,5,8,8,9,9,8,9,6,6,10,9,8,8],[9,10,12,12,8,8,10,10,9,8,9,9,12]],"Ws":[[8,8,8,8],[1,1,1,1],[9,9,9,9]],"center":16,"flag":0},{"Cs":[[2,2,8,14,12,12,14],[16,16,14,8,2,4,6,4,2,2,4,4,4,17,0,15,14,14,16,16,14,12,14,16,10,4,2],[2,4,6,6,4,10,16,16,18,18,16,18,12,13,0,9,17,17],[9,1,6,5,17,17,1,1,9,18,9,9,5]],"Ws":[[16,16,16,16],[2,2,2,2],[9,9,9,9]],"center":14,"flag":0},{"Cs":[[4,4,17,9,6,6,10],[14,14,9,17,4,8,12,8,4,4,8,8,9,14,2,11,10,10,14,14,10,6,10,14,1,9,4],[4,8,12,12,9,1,14,14,18,18,14,18,6,7,2,9,15,15],[9,3,12,11,15,15,3,3,9,16,9,9,12]],"Ws":[[14,14,14,14],[4,4,4,4],[9,9,9,9]],"center":8,"flag":null}];
const rev=n=>BigInt([...String(n)].reverse().join(''));
function source(k){let path=[...P,...Array.from({length:k},()=>U).flat(),...V],h=path.length,s=2*h+4,u=s+1,L=3*s-2,A=[...path.map(x=>x[0]),7,...path.map(x=>x[1]).reverse()],p=[...A,4,14,4,...[...A].reverse()],q=Array(L).fill(0);for(let i=0;i<p.length;i++){q[i]+=p[i];q[i+u]+=p[i]}assert.deepEqual(q,[...q].reverse());assert.ok(q.every(x=>x>=0&&x<=18));return q.slice(0,L/2)}
function emit(q,c=0){let d=[];for(let x of q){let a=x+c;d.push(a%10);c=Math.floor(a/10)}return[d,c]}
function qword(t,k){let {Cs,Ws}=table[t],q=[];for(let j=0;j<3;j++){q.push(...Cs[j]);for(let z=0;z<k;z++)q.push(...Ws[j])}q.push(...Cs[3]);return q;}
function port(q,center,i){let l=emit(q.slice(0,i))[1],end=emit(q)[1];if(center!==null)end=Math.floor((center+end)/10);let h=emit(q.slice(i).reverse(),end)[1];return[l,h,(q[i-1]+h)%10]}
function pump(q,l,h,d,g){let [a,L]=emit(q,l),[b,H]=emit([...q].reverse(),h);b.reverse();let c=g?[d,...b]:b;return [a.map((x,i)=>x+c[i]),L,H,b.at(-1)]}
const expectPorts=[[[0,0,4],[1,1,0],[1,1,4]],[[0,0,7],[0,0,1],[0,1,9]],[[1,1,5],[0,0,2],[1,0,7]]];
for(let t=0;t<3;t++){let ports=[7,34,52].map(i=>port(qword(t,0),table[t].center,i));assert.deepEqual(ports,expectPorts[t]);for(let j=0;j<3;j++){let [l,h,d]=ports[j],[out,L,H,D]=pump(table[t].Ws[j],l,h,d,table[t].flag);assert.deepEqual(out,table[t+1].Ws[j]);assert.equal(L,l);assert.equal(H,h);if(table[t].flag)assert.equal(D,d);}}
let rows=0,steps=0;
for(let k=0;k<=2;k++){let q=source(k);assert.deepEqual(q,qword(0,k));let n=BigInt(q.map(x=>Math.min(9,x)).join('')+q.map(x=>x-Math.min(9,x)).reverse().join(''));
for(let t=0;t<=3;t++){let d=[...String(n)].map(Number),N=d.length,fold=d.slice(0,N>>1).map((x,i)=>x+d[N-1-i]),center=N%2?2*d[N>>1]:null;
 assert.deepEqual(fold,qword(t,k));assert.equal(center,table[t].center);assert.equal(N,130+24*k+(t===0?0:1));assert.notEqual(n,rev(n));rows++;if(t<3){let a=n+rev(n);assert.equal(String(a).length-N,table[t].flag);steps++;n=a;}
}}
console.log('PASS',rows,'safe literal rows',steps,'GFF original clocks; exact three stock port loops; no steps past Vnext');
