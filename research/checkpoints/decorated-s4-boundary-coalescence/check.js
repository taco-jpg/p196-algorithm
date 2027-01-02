'use strict';
const assert=require('node:assert/strict');
const f=n=>n+BigInt(n.toString().split('').reverse().join(''));
const raw=n=>[...n.toString()].map((a,i,s)=>+a+ +s.at(-1-i));
const sym=(q,c=null)=>q.concat(c===null?[]:[c],q.slice().reverse());
const rep=(x,n)=>Array(n).fill(x);
const pal=n=>n.toString()===n.toString().split('').reverse().join('');
function real(q,c=null){let l=q.map(x=>Math.min(x,9)),r=q.map(x=>x-Math.min(x,9));return BigInt(l.concat(c===null?[]:[c/2],r.reverse()).join(''))}
function actual(n,t,calendar,expected){let cc='';for(let i=0;i<t;i++){assert(!pal(n));let y=f(n);cc+=y.toString().length-n.toString().length;n=y;}assert.equal(cc,calendar);if(expected)assert.deepEqual(raw(n),expected);assert(!pal(n));return n}
let cases=[];
for(let [a,b,tiles] of [[0,0,[]],[1,2,[]],[7,0,[[0,0]]],[0,5,[[3,1],[0,4]]],[9,11,[[5,4],[0,0],[100,33]]],[300,100,[[0,1],[200,50],[4,5]]]]){
 let m=a+b+3+tiles.reduce((s,[u,v])=>s+4+u+v,0);
 let B=[4,...rep(9,a),...tiles.flatMap(([u,v])=>[14,14,...rep(9,u),4,4,...rep(9,v)]),14,14,...rep(9,b),4,9];
 let A=[14,...rep(9,m),4],C=sym([10,...rep(9,m),8],18);
 assert.equal(A.length,B.length);
 let x=real(A),y=real(B);
 assert.deepEqual(raw(x),sym(A));assert.deepEqual(raw(y),sym(B));
 let Y1=actual(y,1,'0',sym([...rep(9,m+1),18]));
 let X2=actual(x,2,'10',C),Y2=actual(y,2,'01',C);
 assert.equal(f(X2),f(Y2));assert.equal(f(Y1),Y2);
 assert(!pal(f(X2)));cases.push({a,b,tiles,m,width:x.toString().length})
}
for(let k of [1,2,8,50]){
 let m=2*k,A=[14,...rep(9,m),4],D=[18,...Array.from({length:k},()=>[9,18]).flat()];
 let x=real(A),z=real(D,18);
 assert.equal(x.toString().length,z.toString().length+1);
 let Y1=actual(z,1,'1',sym([...rep(9,m+1),18]));
 let X2=actual(x,2,'10',sym([10,...rep(9,m),8],18)),Z2=actual(z,2,'11',sym([10,...rep(9,m),8],18));
 assert.equal(f(X2),f(Z2));assert.equal(f(Y1),Z2);assert(!pal(f(X2)));
}
console.log(JSON.stringify({cases,scope:'exact decorated zero-high-stock S4 boundary and shorter alternating G ancestry, same common future; no recurrence'}))
