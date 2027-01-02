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
let stat={trials:0,edges:0,controls:0,repeatSkeletons:0,repeatExactFiniteRuns:0,integralShift:0,rayReturns:0,nonnegativeDrifts:0,driftRejected:0,pal:0,runLimit:0,horizon:0,maxK:0,repeatExamples:[]},witness=null;
const domain=[0,1,4,5,8,9,9,9,10,11,14,18];
outer:for(let trial=0;trial<trials;trial++){let H=[],Q=[],w=1+rand(6),mode=trial%6;
for(let i=0;i<w;i++){let q=mode===0?rand(19):domain[rand(domain.length)];if(i===0&&!q)q=1+rand(18);let b=mode===1?1:mode===2?(i===w-1?1:0):rand(4);let a=b?rand(21)-10:1+rand(8);if(trial>=12000){q=i===w-1?(mode<3?9:2*rand(10)):(i===0?1+rand(18):rand(19));b=i===w-1?1:0;a=b?rand(21)-10:1+rand(4)}if(i===0&&q===0)q=2;add(H,q,a,b)}
for(let z of H)add(Q,...z);if(rand(2))add(Q,2*rand(10),1+2*rand(5),mode===3?2*rand(3):0);for(let z of H.slice().reverse())add(Q,...z);
if(!slope(Q))continue;stat.trials++;let K=0,seen=new Map();
for(let t=0;t<horizon;t++){if(Q.length>180){stat.runLimit++;break}let s=next(Q);stat.edges++;K=Math.max(K,s.K);stat.maxK=Math.max(stat.maxK,K);
if(stat.edges%113===0){for(let k of [K,K+1,K+5]){let n=val(s.D,k),rev=BigInt(n.toString().split("").reverse().join(""));let z=norm(s.R);if(k<z.K)continue;let m=val(z.D,k);if(n+rev!==m||s.pal!==(n===rev))throw Error("integer disagreement "+JSON.stringify({Q,k}));let a=expand(s.R,k);if(a.some((q,i)=>q!==a[a.length-1-i])||(a.length%2&&a[a.length>>1]%2))throw Error("center");stat.controls++}}
if(s.pal){stat.pal++;break}
let id=key(Q),old=seen.get(id);if(old){stat.repeatSkeletons++;for(let o of old){if(sk(o.Q)===sk(Q))stat.repeatExactFiniteRuns++;let d=(intercept(Q)-intercept(o.Q))/slope(Q);if(d>0&&Number.isInteger(d))stat.integralShift++;
let v=Q.map((z,i)=>z[1]-o.Q[i][1]);if(stat.repeatExamples.length<12)stat.repeatExamples.push({T:t-o.t,K,v,from:o.Q,to:Q});if(v.every(x=>x>=0)&&v.some(x=>x>0)){stat.nonnegativeDrifts++;let A=o.Q.map(([q,a,b],i)=>[q,a+b*K,v[i]]);let z=validate(A,t-o.t);if(z){stat.rayReturns++;witness=z;break outer}stat.driftRejected++}
}if(old.length<16)old.push({Q,t})}else seen.set(id,[{Q,t}]);Q=s.R;if(t===horizon-1)stat.horizon++;
}}
return {stat,witness,trials,horizon}
}
console.log(JSON.stringify(run(),null,2));
