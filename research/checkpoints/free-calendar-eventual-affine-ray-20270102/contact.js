"use strict";
function run(trials=24000,horizon=160){
let rng=19620270102>>>0;function rand(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n}
function add(out,q,a,b=0){if(!a&&!b)return;if(b<0||(!b&&a<1))throw Error("empty eventually");let x=out.at(-1);if(x&&x[0]===q){x[1]+=a;x[2]+=b}else out.push([q,a,b])}
function need(a,b){if(b<0||(!b&&a<=0))throw Error("not eventually positive");return b?Math.max(0,Math.floor(-a/b)+1):0}
function norm(Q){let D=[],c=0,K=0;if(Q.at(-1)[0]===0)throw Error("noncanonical input");for(let [q,a,b] of Q){K=Math.max(K,need(a,b));let u=+(q+c>=10);add(D,(q+c)%10,1);if(a!==1||b){K=Math.max(K,need(a-1,b));add(D,(q+u)%10,a-1,b)}c=u}if(c)add(D,1,1);return {D,K}}
function next(Q){let {D,K}=norm(Q),R=[],i=0,j=D.length-1,A=D[0][1],B=D[0][2],C=D[j][1],E=D[j][2],pal=true;while(i<D.length&&j>=0){let x=A-C,y=B-E,s=Math.sign(y||x);if(s)K=Math.max(K,need(s*x,s*y));let a=s<=0?A:C,b=s<=0?B:E;K=Math.max(K,need(a,b));add(R,D[i][0]+D[j][0],a,b);if(D[i][0]!==D[j][0])pal=false;A-=a;B-=b;C-=a;E-=b;if(!A&&!B){i++;if(i<D.length)[,A,B]=D[i]}if(!C&&!E){j--;if(j>=0)[,C,E]=D[j]}}
if(i!==D.length||j!==-1)throw Error("zip length");return {R,D,K,pal}}
function expand(Q,k){return Q.flatMap(([q,a,b])=>Array(a+b*k).fill(q))}
function val(D,k){return BigInt(expand(D,k).reverse().join(""))}
function key(Q){return Q.map(([q,a,b])=>q+":"+b).join(",")}
function sk(Q){return Q.map(([q,a,b])=>q+":"+b+":"+(b?"*":a)).join(",")}
function shift(Q,d){return Q.map(([q,a,b])=>[q,a+b*d,b])}
function equal(A,B){return JSON.stringify(A)===JSON.stringify(B)}
function slope(Q){return Q.reduce((s,x)=>s+x[2],0)}
function intercept(Q){return Q.reduce((s,x)=>s+x[1],0)}
function validate(Q,T){let start=Q,K=0;for(let t=0;t<T;t++){let s=next(Q);K=Math.max(K,s.K);if(s.pal)return null;Q=s.R}if(!equal(Q,shift(start,1)))return null;return {Q:start,K,T,seed:val(norm(start).D,K).toString()}}
let results=[],controls=0,witness=null;
for(let cap of [false,true])for(let b=1;b<=30;b++){let Q=cap?[[10,1,0],[9,2,1],[8,1,0],[18,b,0],[8,1,0],[9,2,1],[10,1,0]]:[[9,2,1],[18,b,0],[9,2,1]],initial=Q,K=0,seen=new Map(),returns=[],status="horizon",steps=0;
for(let t=0;t<240;t++){if(Q.length>220){status="run limit";break}let s=next(Q);K=Math.max(K,s.K);steps++;if(t%17===0){for(let k of [K,K+3]){let n=val(s.D,k),rv=BigInt(n.toString().split("").reverse().join(""));let z=norm(s.R);if(k>=z.K){if(n+rv!==val(z.D,k)||s.pal!==(n===rv))throw Error("physical mismatch");controls++}}}if(s.pal){status="palindrome";break}
if(t&&Q.map(x=>x[0]).join(",")===initial.map(x=>x[0]).join(",")){returns.push({t,K,Q})}
let id=key(Q),o=seen.get(id);if(o){let v=Q.map((x,i)=>x[1]-o.Q[i][1]);if(v.every(x=>x>=0)&&v.some(x=>x>0)){let z=validate(o.Q.map(([q,a,c],i)=>[q,a+c*K,v[i]]),t-o.t);if(z){witness=z;status="witness";break}}}else seen.set(id,{Q,t});Q=s.R}
results.push({cap,b,K,steps,status,returns});
}
let exact=[];for(let cap of [false,true]){let Q=cap?[[10,1,0],[9,2,1],[8,1,0],[18,10,2],[8,1,0],[9,2,1],[10,1,0]]:[[9,2,1],[18,10,2],[9,2,1]];let K=0,start=Q,rows=[];for(let t=0;t<12;t++){let s=next(Q);if(s.pal)throw Error("unsafe");K=Math.max(K,s.K);rows.push({Q,K});Q=s.R}exact.push({cap,start,Q,K,rows});}
return {results,controls,witness,exact}
}
console.log(JSON.stringify(run(),null,2));