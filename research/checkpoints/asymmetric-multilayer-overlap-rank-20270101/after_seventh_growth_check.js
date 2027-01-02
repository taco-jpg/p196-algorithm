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
const Xword={C:'8420095',c:'5900248',A:'77',B:'838',D:'8448',H:'845548'};
const vint={C:[5,4,4,1,9,9],c:[9,9,1,4,4,5],A:[1],B:[4,4],D:[5,9,5],H:[6,0,2,0,6]};
const mir=t=>t==='C'?'c':t==='c'?'C':t;
const boundary=(p,t)=>{let sum=Number(Xword[p].at(-1))+Number(Xword[t][0]),q=2*sum-18;return q-9*Number(q>=10)};
function tape(U){
 const types=[...U,...[...U].reverse().map(mir)],V=[];
 for(let j=0;j<types.length;j++){let t=types[j];V.push(j===0?8:boundary(types[j-1],t));V.push(...vint[t]);}
 V.push(8);V[1]=V[V.length-2]=4;
 const W=V.length-1,M=W+2,r=Array.from({length:M},(_,i)=>(V[i]||0)+(V[i-1]||0));
 const carry=q=>{let c=[],b=0;for(let x of q){b=Number(x+b>=10);c.push(b)}return c};
 const c=carry(r),s=r.map((x,i)=>2*x+(c[i-1]||0)+(c[M-2-i]||0)-10*(c[i]+c[M-1-i]));
 const g=carry(s),D=s.map((x,i)=>x-9*g[M-1-i]);
 return {W,V,r,c,s,g,D};
}
const num=a=>BigInt(a.join('')), rev=s=>s.split('').reverse().join('');
function vals(U){
 const {W,V,r,c,s,g,D}=tape(U);
 const VV=num(V.slice().reverse()),DD=num(D.slice().reverse()),M7=11n*VV,M8=M7+BigInt(rev(String(M7))),M9=M8+BigInt(rev(String(M8)));
 const C=num(c.slice(0,-1)),G=num(g);
 if(M8!==2n*M7-99n*C||M9!==11n*M8-99n*G||M9!==11n*DD||g.at(-1)!==1)throw Error('formula');
 return {W,V,r,c,s,g,D,C,G,M7,M8,M9};
}

const tab={
 A:{d:[1111,11100,110990,11100],H:[-11,-1000000,110110,10110000],a:[0,0,11111100,11111100],ab:[0,0,1098900,-1098900]},
 B:{d:[11111,11111,10990,10990],H:[-1000011,-1000011,10110110,10110110],a:[0,0,11111100,11111100],ab:[0,0,1098900,-1098900]}
};
function predicted(pl){
 const {m,Q,L,count}=pl,t=10n,pow=e=>10n**BigInt(((e%m)+m)%m);
 let C10=mod(-pow(-1),Q),G10=1n,prev='',guards=[];
 for(const slot of L.slots){
   if(slot.label){const k=slot.label==='d'?'d':slot.label==='a'?'a':slot.label==='ab'?'ab':'H',v=tab[prev][k],len=k==='d'?4:k==='ab'?5:6,a=pow(slot.p),b=pow(-slot.p-len),n=count[slot.label];guards.push(prev);
   C10=mod(C10+n*(BigInt(v[0])*b+BigInt(v[1])*a),Q);
   G10=mod(G10+n*(BigInt(v[2])*b+BigInt(v[3])*a),Q);
   }
   prev=slot.w.at(-1);
 }
 const C=mod(C10*inv(10n,Q),Q),G=mod(G10*inv(10n,Q),Q);
 return {C,G,guards,R8:mod(-99n*C,Q),R9:mod(-99n*(11n*C+G),Q)};
}
function actual(pl){
 let words=[],N=Number(pl.N),W=Number(pl.W),Q=Number(pl.Q);
 for(let j=0;j<N;j++){let w='';for(const s of pl.L.slots)w+=s.label&&BigInt(j)<pl.count[s.label]?s.variant:s.w;words.push(w)}
 const U=words.join(''),P=tape(U);
 const res=(a)=>{let v=0;for(const d of a)v=(v*10+d)%Q;return v};
 const resStr=s=>{let v=0;for(let d of s)v=(v*10+Number(d))%Q;return v}
 let z=[],carry=0;for(let i=0;i<P.r.length;i++){let n=P.r[i]+carry;z.push(n%10);carry=Math.floor(n/10)}if(carry)z.push(carry);
 const M7=z.reverse().join(''),M8=add(M7),M9=add(M8);
 let prod=[],c=0;for(let i=0;i<=P.D.length;i++){let n=(P.D[i]||0)+(P.D[i-1]||0)+c;prod.push(n%10);c=Math.floor(n/10)}if(c)prod.push(c);
 if(prod.reverse().join('')!==M9)throw Error('growth reset');
 let slips=0,asym=0;
 for(let i=0;i<P.D.length;i++){
   const j=P.D.length-1-i, unequal=P.D[i]!==P.D[j], asymR=P.r[i]===9&&P.c[i]!==P.c[j];
   if(unequal!==asymR)throw Error('exact D slip grammar');
   if(asymR)asym++;
   if(P.D[i]===9&&P.D[j]===0)slips++;
   if(i>=2&&((P.r[i]===9&&P.r[i-1]===9&&P.r[i-2]===9)||(P.s[i]===9&&P.s[i-1]===9&&P.s[i-2]===9)))throw Error('tie length');
 }
 if(asym!==2*slips)throw Error('asym pair count');
 if(slips<N-1||!P.D.every(d=>d>=0&&d<=9))throw Error('slips');
 return{m:pl.m,W,slips,C:res(P.c.slice(0,-1)),G:res(P.g),R8:resStr(M8),R9:resStr(M9),widths:[M7.length,M8.length,M9.length],ends:[M7[0]+M7.at(-1),M8[0]+M8.at(-1),M9[0]+M9.at(-1)]}
}
function add(s){const N=s.length,a=new Uint8Array(N+1);let c=0;for(let i=0;i<N;i++){let x=s.charCodeAt(i)+s.charCodeAt(N-1-i)-96+c;a[N-i]=48+x%10;c=Math.floor(x/10)}let k=c?0:1;a[0]=48+c;let out=[];for(;k<a.length;k+=16000)out.push(String.fromCharCode(...a.subarray(k,Math.min(k+16000,a.length))));return out.join('')}
const out=[];
for(let m of [3,4,16,18,42]){let pl=plan(m),pred=predicted(pl);let row={m,guards:pred.guards,C:String(pred.C),G:String(pred.G),R8:String(pred.R8),R9:String(pred.R9)};
if(m<=4){row.actual=actual(pl);if(row.actual.C!==Number(pred.C)||row.actual.G!==Number(pred.G)||row.actual.R8!==Number(pred.R8)||row.actual.R9!==Number(pred.R9))throw Error('whole charge predictions');}
if(m>=16){if(pred.guards.some(x=>x!=='A'))throw Error('A guards');let R=pl.Rp;const c=mod(20000n*pred.C,R),g=mod(20000n*(11n*pred.C+pred.G),R);if(mod(20202n*c,R)!==mod(-2470906620n,R)||mod(20202n*g,R)!==mod(-2470906620n,R))throw Error('elimination');}
out.push(row)}
// Physical A-left/B-right slot windows, isolated using their true strict guards.
function windowTable(w){
 const types=['A',...[...w],'B'];let V=[1];
 for(let j=1;j<types.length;j++){V.push(boundary(types[j-1],types[j]));V.push(...vint[types[j]])}
 const r=V.slice(1,-1).map((v,i)=>v+V[i]), carry=(a,b)=>a.map(x=>b=Number(x+b>=10));
 const c=carry(r,0),ch=carry([...r].reverse(),0),cr=[...ch].reverse();
 const ss=r.map((x,i)=>2*x+(c[i-1]||0)+(cr[i+1]||0)-10*(c[i]+cr[i])),g=carry(ss,0),gh=carry([...ss].reverse(),1);
 return{c:num(c),ch:num(ch),g:num(g),gh:num(gh)};
}
const local=[];
for(const [name,w,v] of [['d','AA','D'],['H','H','BB'],['a','AAA','BB'],['ab','AB','BA']]){
 const x=windowTable(w),y=windowTable(v),delta=[y.c-x.c,y.ch-x.ch,10n*(y.g-x.g),10n*(y.gh-x.gh)];
 assert(delta.every((z,i)=>z===BigInt(tab.A[name][i])),'local exact coefficient table');
 local.push({name,delta:delta.map(String)})
}
function cyclic(types){
 const V=[];for(let j=0;j<types.length;j++){let t=types[j];V.push(boundary(types[(j+types.length-1)%types.length],t));V.push(...vint[t])}
 const n=V.length,r=V.map((x,i)=>x+V[(i+n-1)%n]);
 const carry=(q,dir)=>{let c=Array(n),start=q.findIndex(x=>x!==9),b=Number(q[start]>=10);c[start]=b;for(let k=1;k<n;k++){let i=(start+dir*k+n)%n;b=Number(q[i]+b>=10);c[i]=b}return c};
 const c=carry(r,1),ch=carry(r,-1),ss=r.map((x,i)=>2*x+c[(i+n-1)%n]+ch[(i+1)%n]-10*(c[i]+ch[i]));
 return{c,g:carry(ss,1)}
}
const baseline=[];
for(const m of [3,16]){
 const U=layout(m).slots.map(s=>s.w).join(''),L=layout(m).len,P=tape(U.repeat(3)),h=P.W/2,W=P.W;
 const low=cyclic([...U]),high=cyclic([...U].reverse().map(mir));
 for(const name of ['c','g']){
  const diff=[];for(let i=0;i<W;i++){const d=P[name][i]-(i<h?low[name][i%L]:high[name][(i-h)%L]);if(d)diff.push([i,d])}
  const expect=name==='c'?[[0,-1],[2,-1]]:[[2,1],[h+1,-1]],extra=name==='c'?[1,0]:[0,1];
  assert(JSON.stringify(diff)===JSON.stringify(expect)&&JSON.stringify(P[name].slice(W))===JSON.stringify(extra),'finite baseline exact');
  baseline.push({m,name,diff,extra})
 }
}
if(typeof console!=='undefined')console.log(JSON.stringify({out,local,baseline}));
