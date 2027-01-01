'use strict';
const assert=require('node:assert/strict'),pow=n=>10n**BigInt(n),mod=(a,m)=>((a%m)+m)%m,rv=(a,p)=>p===0?0n:BigInt(a.toString().padStart(p,'0').split('').reverse().join(''));
function acyclic(states,edges){
 const adj=new Map;for(let e of edges){if(!adj.has(e.from))adj.set(e.from,[]);adj.get(e.from).push(e.to)}
 const color=new Map,memo=new Map;
 function visit(x){if(color.get(x)===1)throw Error('cycle');if(color.get(x)===2)return memo.get(x);color.set(x,1);let h=0;for(let y of adj.get(x)||[])h=Math.max(h,1+visit(y));color.set(x,2);memo.set(x,h);return h;}
 let max=0;for(let x of states.keys())max=Math.max(max,visit(x));return max;
}
// Canonical h2 symbolic graph.
const den=9999n*10000n;
function sym(M,A,r){let a=BigInt(A),C=100n-rv(a-1n,2),R=pow(r),ap=mod(a+(M==='F'?1n:-1n)*C*R,101n);if(ap===0n)return null;let t=C*R/101n,b=C*R%101n,Dc=M==='F'?a-ap:ap-a,e=(b+Dc)/101n;assert(b>0n&&(e===0n||e===1n));let T=99n*b,H=rv(T+e,4),V=rv(T,4),w=rv(t,r);if(H<1000n)return null;return{M,A,r,ap:Number(ap),v:[(e*9999n-T)*10000n,(t*9999n+T)*10000n],B:[-V*10000n*R+w*den,(H*9999n+V)*R]};}
const key=(M,A,r)=>M+'/'+A+'/'+r, cmp=(v,th)=>v[1]>th||(v[1]===th&&v[0]>=0n);
let ss=new Map,se=[];
for(let M of ['F','P'])for(let A=1;A<=100;A++)for(let r=0;r<4;r++){
 let s=sym(M,A,r);if(!s)continue;ss.set(key(M,A,r),s);
 for(let sw=0;sw<2;sw++){
   let y=M==='F'?s.B.map((x,i)=>x+s.v[i]):[s.B[0]-s.v[0],s.B[1]-s.v[1]+pow(r)*den],a2=sw?101-s.ap:s.ap,M2=sw?(M==='F'?'P':'F'):M,kappa=sw?1-a2:0;
   y[0]+=BigInt(kappa)*den;if(y[1]*10n<pow(r)*den||y[1]*10n===pow(r)*den&&y[0]<0n||cmp(y,pow(r+1)*den))continue;
   let g=cmp(y,pow(r)*den)?1:0,rr=r+g-2*sw,r2=Number(mod(BigInt(rr),4n)),dk=(rr-r2)/4,t=sym(M2,a2,r2),mul=sw?100n:1n;if(!t)continue;
   if(y[0]===mul*t.B[0]&&(dk>=0?y[1]===mul*t.B[1]*pow(4*dk):y[1]*pow(-4*dk)===mul*t.B[1]))se.push({from:key(M,A,r),to:key(M2,a2,r2),sw,g});
 }
}
let max=acyclic(ss,se);assert.equal(ss.size,704);assert.equal(se.length,348);assert.equal(max,4);
// Exact finite cap graph, including short widths.
function lit(M,A,d){let a=BigInt(A),C=100n-rv(a-1n,2),K=pow(d),ap=mod(a+(M==='F'?1n:-1n)*C*K,101n);if(ap===0n)return null;let v=(C*K+(M==='F'?a-ap:ap-a))/101n;if(v<=0n||v>=K||v%10n===0n)return null;let B=rv(v,d);return{M,A,d,ap:Number(ap),v,B,K};}
let fs=new Map,fe=[],physical=0,nonpal=0;
for(let M of ['F','P'])for(let A=1;A<=100;A++)for(let d=1;d<=24;d++){
 let s=lit(M,A,d);if(!s)continue;fs.set(key(M,A,d),s);
 for(let sw=0;sw<2;sw++){
   let H=M==='F'?s.B+s.v:s.B-s.v+s.K,a2=sw?101-s.ap:s.ap,M2=sw?(M==='F'?'P':'F'):M;H+=BigInt(sw?1-a2:0);
   if(H<=0n||sw&&H%100n!==0n)continue;let B2=sw?H/100n:H,d2=B2.toString().length;if(d2>24)continue;let t=lit(M2,a2,d2);if(!t||t.B!==B2)continue;
   let g=d2-d+2*sw;assert(g===0||g===1);fe.push({from:key(M,A,d),to:key(M2,a2,d2)});
   for(let m of M==='F'?[4,8]:[2,6]){
     let S=pow(m),tail=M==='F'?BigInt(A)*(S-1n)/101n:BigInt(A)*(S+1n)/101n-1n,S2=pow(m+2*sw),tail2=M2==='F'?BigInt(a2)*(S2-1n)/101n:BigInt(a2)*(S2+1n)/101n-1n,n=s.B*S+tail,n2=t.B*S2+tail2,R=rv(n,n.toString().length);
     assert.equal(n+R,n2);physical++;if(n!==R)nonpal++;
   }
 }
}
acyclic(fs,fe);assert.equal(fs.size,4224);assert.equal(fe.length,2001);
// Fixed tail length-two single-leading-digit correction.
const rev=n=>n%10*10+Math.floor(n/10),mod99=n=>((n%99)+99)%99;
function bval(u,r){let C=rev(u);return C===99?99:mod99(C*(r?10:1));}
function lead(u,j,e,r){let t=u+j;if(t<0||t>99||j< -9||j>9)return null;let C=rev(u);if(C!==rev(t)-10*j)return null;let b=bval(u,r),l=b%10+e;if(l<1||l>9)return null;return{u,j,e,r,t,C,b,alpha:10*rev(b)+99*e};}
let ls=new Map,le=[],actual=0,safe=0,lkey=s=>[s.u,s.j,s.e,s.r].join(',');
for(let u=0;u<=99;u++)for(let j=-9;j<=9;j++)for(let e=-9;e<=9;e++)for(let r=0;r<2;r++){let s=lead(u,j,e,r);if(s)ls.set(lkey(s),s)}
for(let s of ls.values()){
 let sum=s.u+s.b,rr=mod99(sum),us=rr===0?[0,99]:[rr],a=s.alpha+10*s.C+99*s.j;
 for(let u2 of us){
   if(a<99||a===99&&u2>0||a>=9900)continue;let g=a>990||a===990&&u2===0?1:0;if(a%(g?10:1))continue;
   let ap=a/(g?10:1),r2=(s.r+g)%2,h=(sum-u2)/99,k=h-s.e,j2=s.j-k,b2=bval(u2,r2),e2=(ap-10*rev(b2))/99;if(!Number.isInteger(e2))continue;
   let t=lead(u2,j2,e2,r2);if(!t)continue;le.push({from:lkey(s),to:lkey(t)});
   for(let d of [6+s.r,10+s.r]){
     let K=pow(d),B=(BigInt(s.alpha)*K-10n*BigInt(s.u))/990n,v=(BigInt(s.C)*K+BigInt(99*s.e-s.b))/99n,Bp=(BigInt(t.alpha)*K*pow(g)-10n*BigInt(t.u))/990n,n=B*100n+BigInt(s.t);
     assert.equal(v,rv(B,d));assert.equal(n+rv(n,n.toString().length),Bp*100n+BigInt(t.t));actual++;if(n!==rv(n,n.toString().length))safe++;
   }
 }
}
acyclic(ls,le);assert.equal(ls.size,18000);assert.equal(le.length,5035);
console.log(JSON.stringify({h2SymbolicStates:ss.size,h2SymbolicEdges:se.length,h2Switches:se.filter(e=>e.sw).length,h2Growth:se.filter(e=>e.g).length,h2Longest:max,h2FiniteStates:fs.size,h2FiniteEdges:fe.length,h2Literal:physical,h2Nonpal:nonpal,leadStates:ls.size,leadEdges:le.length,leadLiteral:actual,leadNonpal:safe}));
