'use strict';
const assert=(p,s)=>{if(!p)throw Error(s)};
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){if(m===1n)return 0n;let r=m,s=mod(a,m),x=0n,y=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}assert(r===1n,'inverse');return mod(x,m)}
function solve(a,b,m){if(m===1n)return 0n;const g=gcd(a,m);assert(b%g===0n,'solvability');return mod(b/g*inv(a/g,m/g),m/g)}
function layout(m){
 const slots=[];let len=0;
 function append(w,label='',variant=''){slots.push({w,label,variant,p:len});len+=w.split('').reduce((s,c)=>s+({C:7,A:2,B:3,D:4,H:6})[c],0)}
 function pad(r){r=((r%m)+m)%m;if(r===1)r+=m;if(r%2){append('B');r-=3}assert(r>=0&&r%2===0,'pad');if(r)append('A'.repeat(r/2))}
 function slot(r,w,label,variant){pad(r-len);append(w,label,variant);append('B')}
 append('CB');
 slot(m-2,'AA','d','D');
 slot(m-3,'H','pairedH','BB');
 slot(m-3,'AAA','a','BB');
 slot(m-3,'H','h','BB');
 slot(0,'AB','ab','BA');
 slot(m-3,'H','crtH','BB');
 pad(-len-7);append('C');
 assert(len%m===0,'block length');
 for(const s of slots.filter(s=>s.label))assert(s.p%m===(s.label==='d'?m-2:s.label==='ab'?0:m-3),'slot residue');
 return{slots,len};
}
function plan(m){
 const Q=10n**BigInt(m)-1n,R=Q/gcd(Q,99n);
 let P=1n,Qp=Q;for(const p of [7n,13n])while(Qp%p===0n){P*=p;Qp/=p}
 const Rp=R/P, t=10n;
 const pow=e=>10n**BigInt(((e%m)+m)%m);
 const pair=(p,l)=>mod(pow(p)+pow(-p-l),Q);
 const A=pair(m-3,6), Zpair=pair(m-2,4), k=(R-1n)/2n,Z=mod(k*Zpair,Q);
 const qT0=mod(1n-910n*Z,Q);
 const dT=-1010100n*A;
 const lambda=P*solve(dT*P,-(qT0+1n),Rp);
 const T1=mod(qT0+dT*lambda,Q);
 const da=-990n*(pow(0)-pow(-5)), h=-1100n*A, ht=1000n*A;
 const beta=P===1n?0n:Qp*solve((ht+11n*h)*Qp,-(T1+1n),P);
 const alpha=P===1n?0n:Qp*solve(da*Qp,-h*beta,P);
 const T=mod(T1-11n*da*alpha+ht*beta,Q);
 assert(mod(1n+100n*Z,R)===0n,'six retention');
 assert(mod(T+1n,R)===0n,'seven retention');
 assert(mod(da*alpha+h*beta,Q)===0n,'old charge CRT');
 assert(mod(110n*pair(m-2,4)*k-1100n*A*k,Q)===0n,'paired old cancellation');
 assert(mod((10010n*10n-1100n*91n)*A*lambda,Q)===0n,'independent old cancellation');
 const count={d:k,pairedH:k,a:10n*lambda,h:91n*lambda,ab:alpha,crtH:beta};
 let max=Q;for(const v of Object.values(count))if(v>max)max=v;
 const N=Q*((max+Q-1n)/Q);
 const L=layout(m);
 const W=2n*N*BigInt(L.len);
 assert(W%BigInt(m)===0n&&N%Q===0n,'width and stock');
 return{m,Q,R,P,Qp,Rp,A,Z,k,lambda,alpha,beta,T,N,W,count,L};
}
const tile={
 C:{q:[1,2,1,9,18,9,0],r:[11,11,10,8,8,10,0],u:'1219801',v:'0980221'},
 A:{q:[1,1],r:[11,0],u:'11',v:'11'},
 B:{q:[1,2,1],r:[11,11,0],u:'121',v:'121'},
 D:{q:[1,2,2,1],r:[11,11,11,0],u:'1221',v:'1221'},
 H:{q:[1,2,2,2,2,1],r:[11,11,11,11,11,0],u:'122221',v:'122221'}
};
const reverse=s=>s.split('').reverse().join('');
function addRev(s){
 const n=s.length,a=new Uint8Array(n+1);let c=0;
 for(let i=0;i<n;i++){const x=s.charCodeAt(i)+s.charCodeAt(n-1-i)-96+c;a[n-i]=48+x%10;c=Math.floor(x/10)}
 let k=c?0:1;a[0]=48+c;let out=[];for(;k<a.length;k+=16000)out.push(String.fromCharCode(...a.subarray(k,Math.min(k+16000,a.length))));return out.join('');
}
function pal(s){for(let i=0,j=s.length-1;i<j;i++,j--)if(s[i]!==s[j])return false;return true}
function residue(s,Q){let z=0;for(let i=0;i<s.length;i++)z=(10*z+s.charCodeAt(i)-48)%Q;return z}
function literal(pl){
 const N=Number(pl.N),W=Number(pl.W),m=pl.m,Q=Number(pl.Q);
 let words=[];
 for(let j=0;j<N;j++){let w='';for(const s of pl.L.slots)w+=s.label&&BigInt(j)<pl.count[s.label]?s.variant:s.w;words.push(w)}
 const P=words.join('');assert(P[0]==='C'&&P.at(-1)==='C','true center C');
 let lo=[],hi=[],ql=[],qh=[],rl=[],rh=[];
 for(const t of P){const b=tile[t];lo.push(b.u);hi.push(b.v);
 ql.push(b.q.map(x=>Math.floor(x/2)).join(''));qh.push(b.q.map(x=>Math.ceil(x/2)).join(''));
 rl.push(b.r.map(x=>Math.floor(x/2)).join(''));rh.push(b.r.map(x=>Math.ceil(x/2)).join(''))}
 const M0=reverse(hi.reverse().join(''))+reverse(lo.join(''));
 const long=qh.join('')+reverse(ql.join(''));
 const short=rh.join('').slice(0,-1)+'0'+reverse(rl.join('').slice(0,-1));
 assert(long.length===W&&short.length===W-1&&!pal(long)&&!pal(short),'both source widths safe');
 assert(addRev(long)===M0&&addRev(short)===M0,'literal unequal-width common target');
 let X=M0, widths=[];
 for(let t=0;t<=7;t++){assert(!pal(X)&&residue(X,Q)===0,'actual rank and safety at '+t);widths.push(X.length);if(t<7)X=addRev(X)}
 assert(widths.join(',')===[W,W,W,W,W+1,W+1,W+2,W+2].join(','),'actual width calendar');
 return{m,W,N,widths,endpoint:X[0]+'/'+X.at(-1)};
}
const show=pl=>({m:pl.m,Q:String(pl.Q),R:String(pl.R),P:String(pl.P),lambda:String(pl.lambda),alpha:String(pl.alpha),beta:String(pl.beta),k:String(pl.k),N:String(pl.N),W:String(pl.W),T:String(pl.T),L:pl.L.len});
const selected=[3,4,6,9,12,42].map(plan);
const summary=selected.map(show);
const actual=[literal(selected[0]),literal(selected[1])];
// One exact local physical slot adapter at m=6, no rank sweep.
function slotPhysical(){
 const pl=selected[2],L=pl.L.len,W=2*L;
 function row(label){
  const Wd=pl.L.slots.map(s=>s.label&&s.label===label?s.variant:s.w).join('');
  let lo='',hi='';for(const t of Wd){lo+=tile[t].u;hi=tile[t].v+hi}
  const xs=[BigInt(reverse(hi)+reverse(lo))];
  for(let i=0;i<7;i++){let n=xs.at(-1);xs.push(n+BigInt(reverse(String(n))))}
  assert(xs.every(n=>!pal(String(n))),'local exact safe');
  const X=(xs[4]-10n**BigInt(W)+1n),T=(11n*xs[6]-xs[7])/99n-1n;
  assert(xs[7]===11n*xs[6]-99n*(T+1n),'local exact T');
  return {xs,X,T};
 }
 const base=row('');
 const data={d:[110n,671n,-1010n],pairedH:[-1100n,-6710n,1000n],a:[10010n,61061n,-110110n],h:[-1100n,-6710n,1000n],ab:[-990n,-6039n,10890n],crtH:[-1100n,-6710n,1000n]};
 for(const sl of pl.L.slots.filter(s=>s.label)){
  const dest=row(sl.label),p=sl.p,ell=sl.w==='AA'?4:sl.w==='AB'?5:6;
  const a=10n**BigInt(p),b=10n**BigInt(W-p-ell),weight=sl.label==='ab'?a-b:a+b;
  const [u,x,T]=data[sl.label];
  assert(dest.xs.slice(0,4).every((n,i)=>n-base.xs[i]===u*(2n**BigInt(i))*weight),'local M0..3');
  assert(dest.X-base.X===x*weight&&dest.T-base.T===T*weight,'local X and seventh charge');
 }
 return {m:6,W,slots:6,exact:true};
}
const local=slotPhysical();
if(typeof console!=='undefined')console.log(JSON.stringify({summary,actual,local}));
