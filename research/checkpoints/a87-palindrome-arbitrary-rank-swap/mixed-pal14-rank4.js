'use strict';
const assert=require('node:assert/strict');
const rs=s=>s.toString().split('').reverse().join(''),rev=n=>BigInt(rs(n)),f=n=>n+rev(n);
function raw(n){let s=n.toString();return [...s].map((a,i)=>+a+ +s.at(-1-i))}
function sym(q,c=null){return q.concat(c===null?[]:[c],q.slice().reverse())}
function rep(x,n){return Array(n).fill(x)}
function even(q){return sym(q)}
let cases=[];
for(let [h,k] of [[0,0],[0,1],[1,0],[2,3],[5,2],[20,30]]){
 let j=2*h+1,t=2*k,A="54".repeat(2*j+1)+"99"+"4499".repeat(t)+"45".repeat(2*j+1),N=BigInt(A+"0");
 let P="10998900".repeat(h)+"109989"+"98988989".repeat(k)+"989901"+"00989901".repeat(h),V=BigInt(P+"0000");
 let B="43995600".repeat(h)+"43995665"+"98895665".repeat(k)+"9934"+"00659934".repeat(h),M=BigInt(B+"0000");
 assert.equal(A,rs(A));assert.equal(P,rs(P));assert.equal(B,rs(B));
 let nq=[5,...rep(9,4*j+1),13,18,...Array.from({length:t},()=>[13,8,13,18]).flat(),13,...rep(9,4*j+1),5];
 let wq=[11,...rep(9,4*j+1),...Array.from({length:2*t+1},()=>[7,18]).flat(),7,...rep(9,4*j+1),11];
 let yq=[2,1,...rep(9,4*j),17,...rep(16,2*t+1)],vq=[1,0,...rep(9,4*j),18,...rep(17,2*t+1)],mq=[4,3,...rep(9,4*j),15,...rep(14,2*t+1)];
 assert.deepEqual(raw(N),nq);assert.deepEqual(raw(f(N)),wq);assert.deepEqual(raw(f(f(N))),even(yq));
 assert.deepEqual(raw(V),even(vq));assert.deepEqual(raw(f(V)),even(yq));assert.deepEqual(raw(f(f(V))),even(mq));assert.deepEqual(raw(M),even(mq));
 assert.equal(f(f(f(N))),f(f(V)));assert.equal(f(f(f(f(N)))),f(M));assert.equal(f(f(f(V))),f(M));
 assert.equal(V.toString().length,N.toString().length+1);assert.equal(M.toString().length,V.toString().length);
 for(let [n,len,cc] of [[N,4,"0100"],[V,2,"00"],[M,1,"0"]]){let cal="";for(let t=0;t<len;t++){assert.notEqual(n,rev(n));let m=f(n);cal+=m.toString().length-n.toString().length;n=m}assert.equal(cal,cc);assert.notEqual(n,rev(n))}
 cases.push({h,k,widths:[N,V,M].map(n=>n.toString().length)});
}
console.log(JSON.stringify({cases,scope:"exact independent mixed Pal1/Pal4 rank4 coalescent role; no recurrence"}))
