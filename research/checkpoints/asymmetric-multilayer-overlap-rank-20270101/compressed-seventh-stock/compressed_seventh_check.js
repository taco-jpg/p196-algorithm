'use strict';

const ok=(x,s)=>{if(!x)throw Error(s)};
const mod=(a,m)=>((a%m)+m)%m;
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function inv(a,m){if(m===1n)return 0n;let r=m,s=mod(a,m),x=0n,y=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}ok(r===1n,'inverse');return mod(x,m)}
function solve(a,b,m){if(m===1n)return 0n;let g=gcd(a,m);ok(b%g===0n,'solvability');return mod(b/g*inv(a/g,m/g),m/g)}
const imod=(i,m)=>((i%m)+m)%m;
function oldPlan(m){const Q=10n**BigInt(m)-1n,R=Q/gcd(Q,99n);let P=1n,Qp=Q;for(let p of [7n,13n])while(Qp%p===0n){P*=p;Qp/=p}let Rp=R/P,pow=i=>10n**BigInt(imod(i,m)),a=2n*pow(-3),d=2n*pow(-2),b=-990n*(1n-pow(-5)),k=(R-1n)/2n,Z=mod(k*d,Q),T0=mod(1n-910n*Z,Q),lambda=P*solve(-1010100n*a*P,-(T0+1n),Rp),T1=mod(T0-1010100n*a*lambda,Q),beta=P===1n?0n:Qp*solve(-11100n*a*Qp,-(T1+1n),P),alpha=P===1n?0n:Qp*solve(b*Qp,1100n*a*beta,P);
ok(mod(1n+100n*Z,R)===0n,'old six');ok(mod(T1-11n*b*alpha+1000n*a*beta+1n,R)===0n,'old seven');ok(mod(b*alpha-1100n*a*beta,Q)===0n,'old old');
return{m,Q,R,P,Qp,Rp,pow,a,d,b,k,Z,lambda,beta,alpha}}
function expandSym(mult,pl){let {m,Q,pow}=pl,g=gcd(Q,99n),c0=mod(mult,g),goal=mod(2n*mult,Q),N=solve(99n,goal-2n*c0,Q),c=Array(m).fill(0);c[0]=Number(c0);
for(let i=0;i<m;i++){let digit=Number(N%10n);N/=10n;c[imod(-i-1,m)]+=10*digit;c[imod(-i,m)]-=digit}
ok(N===0n,'digit length');
let off=Math.min(...c)<0?9:0;ok(off<=9,'sym offset');c=c.map(x=>x+off);ok(c.every(x=>x>=0&&x<=197),'sym bound');
let actual=mod(c.reduce((v,x,r)=>v+BigInt(x)*(pow(r)+pow(-r)),0n),Q);ok(actual===goal,'sym target');return c}
function expandAnti(mult,pl){let {m,Q,pow}=pl,g=gcd(Q,99n),c0=mod(mult,g),v0=1n-pow(-5),goal=mod(mult*v0,Q),N=solve(99n,goal-c0*v0,Q),c=Array(m).fill(0);c[0]=Number(c0);
for(let i=0;i<m;i++){let digit=Number(N%10n);N/=10n;c[imod(-i-5,m)]+=digit;c[imod(-i-6,m)]-=10*digit}
ok(N===0n,'digit length');let off=Math.max(0,-Math.min(...c));ok(off<=90,'anti offset');c=c.map(x=>x+off);ok(c.every(x=>x>=0&&x<=197),'anti bound');
let actual=mod(c.reduce((v,x,p)=>v+BigInt(x)*(pow(p)-pow(-p-5)),0n),Q);ok(actual===goal,'anti target');return c}
function layout(m){let slots=[],len=0,sizes={C:7,A:2,B:3,D:4,H:6};
function append(w,label='',variant=''){slots.push({w,label,variant,p:len});len+=Array.from(w).reduce((v,c)=>v+sizes[c],0)}
append('CB');append('AA','d','D');append('B');append('H','pairedH','BB');append('B');append('AAA','a','BB');append('B');append('H','h','BB');append('B');append('AB','ab','BA');append('B');append('H','crtH','BB');append('B');
let pad=imod(1-len-7,m);if(pad===1)pad+=m;let extra=pad;if(pad%2){append('B');pad-=3}if(pad)append('A'.repeat(pad/2));append('C');ok(len===68+extra&&len%m===1%m&&len<=m+69,'layout bound');return{slots,len}}
function compress(m){let p=oldPlan(m),{Q,R,pow}=p,K=expandSym(p.k,p),L=expandSym(p.lambda,p),Beta=expandSym(p.beta,p),Alpha=expandAnti(p.alpha,p),count={d:K,pairedH:K,a:L.map(x=>10*x),h:L.map(x=>91*x),ab:Alpha,crtH:Beta},cap=Math.max(1,...Object.values(count).flat()),N=m*9*Math.ceil(cap/9),lay=layout(m),W=2*N*lay.len;
let Z=mod(K.reduce((v,x,r)=>v+BigInt(x)*(pow(r-2)+pow(-r-2)),0n),Q);
let aLambda=mod(L.reduce((v,x,r)=>v+BigInt(x)*(pow(r-3)+pow(-r-3)),0n),Q);
let aBeta=mod(Beta.reduce((v,x,r)=>v+BigInt(x)*(pow(r-3)+pow(-r-3)),0n),Q);
let bAlpha=mod(Alpha.reduce((v,x,r)=>v-990n*BigInt(x)*(pow(r)-pow(-r-5)),0n),Q);
let T=mod(1n-910n*Z-1010100n*aLambda-11n*bAlpha+1000n*aBeta,Q);
ok(mod(1n+100n*Z,R)===0n,'new six');ok(mod(T+1n,R)===0n,'new seven');ok(mod(bAlpha-1100n*aBeta,Q)===0n,'new old');
ok(Z===p.Z&&aLambda===mod(p.a*p.lambda,Q)&&aBeta===mod(p.a*p.beta,Q)&&bAlpha===mod(p.b*p.alpha,Q),'all weighted original residues');
ok(N<=17928*m&&W<=35856*m*(m+69),'poly bound');return{...p,K,L,Beta,Alpha,count,N,W,lay,T,cap}}

const tiles={C:{q:[1,2,1,9,18,9,0],r:[11,11,10,8,8,10,0],u:'1219801',v:'0980221'},A:{q:[1,1],r:[11,0],u:'11',v:'11'},B:{q:[1,2,1],r:[11,11,0],u:'121',v:'121'},D:{q:[1,2,2,1],r:[11,11,11,0],u:'1221',v:'1221'},H:{q:[1,2,2,2,2,1],r:[11,11,11,11,11,0],u:'122221',v:'122221'}};
const reverse=s=>s.split('').reverse().join('');
function addRev(s){let n=s.length,out=new Uint8Array(n+1),c=0;for(let i=0;i<n;i++){let v=s.charCodeAt(i)+s.charCodeAt(n-i-1)-96+c;out[n-i]=48+v%10;c=Math.floor(v/10)}out[0]=48+c;let start=c?0:1,parts=[];for(let i=start;i<=n;i+=16000)parts.push(String.fromCharCode(...out.subarray(i,Math.min(i+16000,n+1))));return parts.join('')}
const pal=s=>{for(let i=0,j=s.length-1;i<j;i++,j--)if(s[i]!==s[j])return false;return true}
function residue(s,Q){let z=0;for(let i=0;i<s.length;i++)z=(10*z+s.charCodeAt(i)-48)%Q;return z}
function literal(pl){let {N,W,m,lay,count,Q}=pl,used={};for(let label of Object.keys(count))used[label]=Array(m).fill(0);let words=[];for(let block=0;block<N;block++){let w='';for(let sl of lay.slots){let label=sl.label;if(!label){w+=sl.w;continue}let p=imod(block*lay.len+sl.p,m),r=imod(p+(label==='d'?2:label==='ab'?0:3),m);if(used[label][r]<count[label][r]){w+=sl.variant;used[label][r]++}else w+=sl.w}words.push(w)}for(let label of Object.keys(count))ok(used[label].every((x,r)=>x===count[label][r]),'all slots');
let word=words.join('');ok(word[0]==='C'&&word.at(-1)==='C','true center exterior C');
let lo=[],hi=[],ql=[],qh=[],rl=[],rh=[];for(let t of word){let b=tiles[t];lo.push(b.u);hi.push(b.v);ql.push(b.q.map(x=>Math.floor(x/2)).join(''));qh.push(b.q.map(x=>Math.ceil(x/2)).join(''));rl.push(b.r.map(x=>Math.floor(x/2)).join(''));rh.push(b.r.map(x=>Math.ceil(x/2)).join(''))}
let M0=reverse(hi.reverse().join(''))+reverse(lo.join('')),long=qh.join('')+reverse(ql.join('')),short=rh.join('').slice(0,-1)+'0'+reverse(rl.join('').slice(0,-1));ok(long.length===W&&short.length===W-1&&!pal(long)&&!pal(short),'both physical source widths safe');ok(addRev(long)===M0&&addRev(short)===M0,'both source literal equal target');
let widths=[],X=M0;for(let t=0;t<=7;t++){widths.push(X.length);ok(!pal(X)&&residue(X,Number(Q))===0,'actual safe rank '+t);if(t<7)X=addRev(X)}ok(widths.join() ===[W,W,W,W,W+1,W+1,W+2,W+2].join(),'actual calendar');return{m,N,W,L:lay.len,widths,endpoint:X[0]+'/'+X.at(-1),cap:pl.cap}}

const selected=[3,4,6].map(compress);
const results=selected.map(literal);
if(typeof console!=='undefined')console.log(JSON.stringify(results));
