'use strict';
const assert=require('node:assert/strict');
const B=[0,1],ports=B.flatMap(l=>B.map(h=>[l,h])),mod=x=>((x%11)+11)%11,eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
function reducedEdge(s,t,p){let q=p[0]+9*s[1];return q<=18&&p[1]===q-9*t[0]&&0<=q+s[0]-10*t[0]&&q+s[0]-10*t[0]<=9&&0<=q+t[1]-10*s[1]&&q+t[1]-10*s[1]<=9}
function flatEdge(s,t,q,v){return 0<=q+s[0]-10*t[0]&&q+s[0]-10*t[0]<=9&&0<=q+t[1]-10*s[1]&&q+t[1]-10*s[1]<=9&&v===2*q+s[0]+t[1]-10*(t[0]+s[1]);}
const allowed18=[],allowed0=[],allowed9Diag=[];
for(let s of ports)for(let t of ports)for(let q=0;q<=18;q++){
 if(flatEdge(s,t,q,18))allowed18.push([s.join(''),t.join(''),q]);
 if(flatEdge(s,t,q,0))allowed0.push([s.join(''),t.join(''),q]);
 if(s[0]===s[1]&&flatEdge(s,t,q,9))allowed9Diag.push([s.join(''),t.join(''),q]);
}
assert.deepEqual(allowed18,[['00','00',9],['10','01',8],['11','11',18]]);
assert.deepEqual(allowed0,[['00','00',0],['01','10',10],['11','11',9]]);
assert.deepEqual(allowed9Diag,[['00','01',4],['11','10',14]]);
let live=ports;for(let v of [18,18,9,0,0])live=ports.filter(t=>live.some(s=>Array.from({length:19},(_,q)=>q).some(q=>flatEdge(s,t,q,v))));
assert.equal(live.length,0);
function connector(s,t,a,b){let [l,h]=s,[L,H]=t;return {p:[[a,a],[9,9],[9,9],[9,0],[0,0],[0,0],[b,b]],cuts:[s,[h,1],[1,1],[1,0],[1,0],[0,0],[0,L],t]};}
function prefix(t,r,d){let [L,H]=t;return {p:[[r,r],[9,9],[d,d]],cuts:[[0,1],[1,1],[1,L],t]};}
function rawPath(path){let z=[];for(let i=0;i<path.p.length;i++){assert.ok(reducedEdge(path.cuts[i],path.cuts[i+1],path.p[i]));z.push(path.p[i][0]+9*path.cuts[i][1]);}return z}
let connCount=0;
for(let s of ports)for(let t of ports)for(let a=1;a<=8;a++)for(let b=1;b<=8;b++){
 const q=rawPath(connector(s,t,a,b));assert.deepEqual(q,[a+9*s[1],18,18,9,0,0,b+9*t[0]]);connCount++;
}
// Independently check all accepting carry paths through the internal blocker.
let blockerPaths=0;function dfs(p,i,c,qs){if(i===p.length){assert.deepEqual(qs,[18,18,9,0,0]);blockerPaths++;return;}
 for(let t of ports)if(reducedEdge(c,t,p[i]))dfs(p,i+1,t,[...qs,p[i][0]+9*c[1]])}
for(let s of ports)dfs([[9,9],[9,9],[9,0],[0,0],[0,0]],0,s,[]);
assert.ok(blockerPaths>0);
for(let t of ports)for(let r of [2,4,6,8])for(let d=1;d<=8;d++)assert.deepEqual(rawPath(prefix(t,r,d)),[r+9,18,d+9*t[0]]);
function rng(seed){let x=seed>>>0;return ()=>{x=(1664525*x+1013904223)>>>0;return x}}
const next=rng(20270102),rev=n=>BigInt(String(n).split('').reverse().join('')),num=d=>BigInt(d.slice().reverse().join(''));
function tape(d){let M=d.length,q=d.map((x,i)=>x+d[M-1-i]),e=[0];for(let x of q)e.push(Math.floor((x+e.at(-1))/10));return{q,e,R:q.map((x,i)=>x-9*e[M-i])}}
function alt(d,start,len){let M=d.length,s=0;for(let k=0;k<len;k++){let i=start+k,l=d[i],h=d[M-1-i];s+=(k%2?-1:1)*(M%2?l+h:l-h)}return mod(s)}
function replace(d,start,len){let M=d.length,T=tape(d),s=[T.e[start],T.e[M-start]],t=[T.e[start+len],T.e[M-start-len]],R=alt(d,start,len),path;
 if(M%2){
  if(len===3){outer:for(let r of [2,4,6,8])for(let b=1;b<=8;b++){let z=prefix(t,r,b),q=rawPath(z);if(mod(q.reduce((p,x,i)=>p+(i%2?-x:x),0))===R){path=z;break outer}}}
  else {outer:for(let a=1;a<=8;a++)for(let b=1;b<=8;b++){let z=connector(s,t,a,b),q=rawPath(z);if(mod(q.reduce((p,x,i)=>p+(i%2?-x:x),0))===R){path=z;break outer}}}
 }else path=len===3?prefix(t,2,5):connector(s,t,1,1);
 assert.ok(path);
 let q=rawPath(path),out=d.slice();
 function put(k,lo){let i=start+k;out[i]=lo;out[M-1-i]=q[k]-lo;}
 for(let k=0;k<len;k++)put(k,Math.max(0,q[k]-9));
 if(!(M%2)){
  let A=0,B=len===3?2:3,found=false;
  outer:for(let x=Math.max(0,q[A]-9);x<=Math.min(9,q[A]);x++)for(let y=Math.max(0,q[B]-9);y<=Math.min(9,q[B]);y++){
    put(A,x);put(B,y);if(alt(out,start,len)===R){found=true;break outer}
  }assert.ok(found);
 }
 assert.equal(alt(out,start,len),R);let U=tape(out);assert.equal(U.e[M],1);
 assert.equal(U.e[start],s[0]);assert.equal(U.e[M-start],s[1]);assert.equal(U.e[start+len],t[0]);assert.equal(U.e[M-start-len],t[1]);
 for(let i=0;i<M;i++)if(!((i>=start&&i<start+len)||(M-1-i>=start&&M-1-i<start+len))){assert.equal(U.q[i],T.q[i]);assert.equal(U.R[i],T.R[i]);}
 let N=num(out),Y=N+rev(N),W=Y+rev(Y);assert.equal(String(N).length,M);assert.equal(String(Y).length,M+1);assert.equal(W,11n*num(U.R));assert.equal(N%11n,num(d)%11n);
 for(let x of [N,Y,W])assert.notEqual(x,rev(x));
 if(len===3){assert.ok([11,13,15,17].includes(U.q[0]));assert.equal(U.q[1],18)}
 else {assert.ok(U.q[0]>=11);assert.deepEqual(U.q.slice(start+1,start+6),[18,18,9,0,0]);}
 return true;
}
let literal=0;
for(let m of [10,12,17,31,80])for(let odd of [0,1])for(let j=0;j<8;j++){
 let M=2*m+odd,d=Array.from({length:M},()=>next()%10);d[M-1]=9;d[0]=3+j%7;
 replace(d,0,3);replace(d,1+(j%(m-7)),7);literal+=2;
}
console.log(JSON.stringify({result:'PASS',connCount,blockerPaths,literal,flat18:allowed18,flat0:allowed0,flat9Diag:allowed9Diag}));
