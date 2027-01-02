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
let widths=[],X=M0;for(let t=0;t<=7;t++){widths.push(X.length);ok(!pal(X)&&residue(X,Number(Q))===0,'actual safe rank '+t);if(t<7)X=addRev(X)}ok(widths.join() ===[W,W,W,W,W+1,W+1,W+2,W+2].join(),'actual calendar');return{M9:addRev(addRev(X)),W,N,L:lay.len,m,cap:pl.cap}}



/* One selected physical nonlinear three-rank chart, no horizon sweep. */
function str(a){let out=[];for(let i=a.length;i>0;i-=16000){let lo=Math.max(0,i-16000),p=new Uint8Array(i-lo);for(let j=lo;j<i;j++)p[i-1-j]=48+a[j];out.push(String.fromCharCode(...p));}return out.join('')}
const arr=s=>Uint8Array.from(s.split('').reverse().map(Number));
function rawA(a){let q=new Uint8Array(a.length);for(let i=0;i<a.length;i++)q[i]=a[i]+a[a.length-1-i];return q}
function red(a){let q=rawA(a),c=new Uint8Array(q.length),D=new Uint8Array(q.length),b=0;for(let i=0;i<q.length;i++){b=+(q[i]+b>=10);c[i]=b}ok(b===1,'actual G');for(let i=0;i<q.length;i++)D[i]=q[i]-9*c[q.length-1-i];ok(D.every(x=>x<=9),'literal D');return D}
function mul11A(a){let d=new Uint8Array(a.length+2),c=0,p=0;for(let i=0;i<=a.length;i++){let v=(a[i]??0)+p+c;d[i]=v%10;c=Math.floor(v/10);p=a[i]??0}d[a.length+1]=c;let n=d.length;while(n>1&&!d[n-1])n--;return d.slice(0,n)}
function setraw(a,i,t){let j=a.length-1-i;if(a[i]+t>=0&&a[i]+t<=9)a[i]+=t;else {ok(a[j]+t>=0&&a[j]+t<=9,'raw cap');a[j]+=t}}
function split(a,i,t){let j=a.length-1-i;ok(a[i]+t>=0&&a[i]+t<=9&&a[j]-t>=0&&a[j]-t<=9,'split capacity');a[i]+=t;a[j]-=t}
function resA(a,e){let Q=10**e-1,z=0;for(let i=a.length-1;i>=0;i--)z=(z*10+a[i])%Q;return BigInt(z)}
function repairDigits(K,e){let kd=[];for(let i=0;i<e;i++){kd.push(Number(K%10n));K/=10n}ok(!K,'digits');return kd}
function groupIndices(start,count,e,L,off=0){let gs=Array.from({length:e},()=>[]);for(let j=start;j<start+count*e;j++){let p=j*L+off;gs[p%e].push(p)}ok(gs.every(g=>g.length===count),'phase stock');return gs}
function repairForward(a,start,L,f){let groups=groupIndices(start,90,f,L,2),Q=10n**BigInt(f)-1n,axis=(a.length-1)%f,D=red(a),r=resA(D,f);ok(r%9n===0n,'D divisible9 before repair');
let K=solve(99n,r,Q),kd=repairDigits(K,f);
for(let j=0;j<f;j++){let need=kd[imod(axis-j,f)]-10*kd[imod(axis-j-1,f)];for(let i of groups[j]){let t=Math.sign(need);if(t)setraw(a,i,t);need-=t;}ok(need===0,'rank f repair demand')}
ok(resA(red(a),f)===0n,'actual D rank f');
}
function repairSource(a,start,L,e){let gs=groupIndices(start,45,e,L),Q=10n**BigInt(e)-1n,axis=(a.length-1)%e;
for(let g of gs)for(let i of g){let j=a.length-1-i,q=a[i]+a[j];ok(q===13||q===14,'split site');a[i]=Math.floor(q/2);a[j]=q-a[i]}
let rem=resA(a,e);ok(rem%9n===0n,'source mod9');let K=solve(99n,-rem,Q),kd=repairDigits(K,e);
for(let j=0;j<e;j++){let need=kd[imod(axis-j,e)]-10*kd[imod(axis-j-1,e)];for(let i of gs[j]){let t=Math.sign(need)*Math.min(2,Math.abs(need));if(t)split(a,i,t);need-=t}ok(!need,'rank e demand')}
ok(resA(a,e)===0n,'source rank e')
}
function chain(a){let s=str(a),rows=[s];for(let i=0;i<4;i++)rows.push(addRev(rows.at(-1)));ok(rows.every(x=>!pal(x)),'nonpal rows');ok(rows.map(x=>x.length).join() === [s.length,s.length+1,s.length+1,s.length+2,s.length+2].join(),'true widths');ok(rows[2]===str(mul11A(red(a))),'actual growth reset identity');return rows}
function model(){let pl=compress(4),e=5,f=7,g=11,L=pl.lay.len,baseN=pl.N,main=baseN+1,first=main+135*f+1,T=180*g,lcm=f*g,sep=lcm*Math.ceil(T/lcm),needed=first+sep+T+10,N=36*Math.ceil(needed/36);ok(gcd(BigInt(L),BigInt(e*f*g))===1n,'phase gcd');pl.N=N;pl.W=2*N*L;let {M9,W}=literal(pl),a=arr(M9),U=a.length-1;
let q0=rawA(a);let pools=Array.from({length:g},()=>[]),counts=Array(g).fill(0);
for(let j=first;j<first+T;j++){let p=j*L,q=(j+sep)*L,r=(p+3)%g;ok((p-q)%f===0&&(p-q)%g===0,'matched phase');for(let b of [p,q])ok([q0[b],...q0.slice(b+1,b+6)].slice(1).join()==='10,15,16,0,8'&&(q0[b]===13||q0[b]===14),'guard actual original M9');let both=counts[r]++<90;setraw(a,p+2,1);if(both)setraw(a,p+3,1);else setraw(a,q+3,1);pools[r].push({p,q,both})}
ok(counts.every(x=>x===180),'two reservoirs');
repairForward(a,main,L,f);
let before=chain(a),rem13=BigInt(residue(before[4],10**g-1)),Q=10n**BigInt(g)-1n;ok(rem13%9n===0n,'target g mod9');
let K=solve(9801n,-rem13,Q),kd=repairDigits(K,g),axis=(U+1)%g,mu=[];
for(let j=0;j<g;j++)mu[j]=kd[imod(axis-j,g)]-10*kd[imod(axis-j-1,g)];
let used=0;for(let j=0;j<g;j++){let need=mu[j];for(let pair of pools[j]){if(need>0&&!pair.both){setraw(a,pair.p+3,1);setraw(a,pair.q+3,-1);need--;used++}else if(need<0&&pair.both){setraw(a,pair.p+3,-1);setraw(a,pair.q+3,1);need++;used++}if(!need)break}ok(!need,'nonlinear swap demand')}
let after=chain(a);ok(BigInt(residue(after[2],10**f-1))===0n,'kept actual rank f');ok(BigInt(residue(after[4],10**g-1))===0n,'new actual rank g');
repairSource(a,1,L,e);let final=chain(a);ok(final.slice(1).every((x,i)=>x===after[i+1]),'same actual after source rank repair');
let actual={e,f,g,L,N,W,sourceWidth:M9.length,allWidths:final.map(x=>x.length),endpoints:final.map(x=>x[0]+'/'+x.at(-1)),rem13:String(rem13),K:String(K),swapCount:used,mu,finalRanks:[String(resA(a,e)),String(residue(final[2],10**f-1)),String(residue(final[4],10**g-1))]};
// one reserved untouched join: literal inclusion-exclusion check with four independent physical seeds,
// on the known previous M9 baseline (not extra horizon).
let p=baseN*L;let variants=[];for(let [t,s] of [[0,0],[1,0],[0,1],[1,1]]){let z=arr(M9);if(t)setraw(z,p+2,t);if(s)setraw(z,p+3,s);variants.push(chain(z))}
let i=p+2,ax=variants[0][2].length-1,k=p+3;
function numericDiff(others,expected){let as=others.map(x=>arr(x[0])),coeff=others.map(x=>x[1]),n=as[0].length,carry=0;for(let j=0;j<n;j++){let v=carry-(expected.get(j)??0);for(let h=0;h<4;h++)v+=coeff[h]*as[h][j];ok(v%10===0,'literal numeric identity at '+j);carry=v/10}ok(carry===0,'numeric end')}
function four(age){return [[variants[3][age],1],[variants[0][age],1],[variants[1][age],-1],[variants[2][age],-1]]}
numericDiff(four(2),new Map());numericDiff(four(3),new Map());numericDiff(four(4),new Map([[k,-99],[ax-k,-99]]));
let qbase=rawA(arr(variants[0][4])),qboth=rawA(arr(variants[3][4]));actual.heads=variants[0].map(x=>[...rawA(arr(x)).slice(0,18)]);actual.centers=variants[0].map(x=>{let q=rawA(arr(x)),h=Math.floor(q.length/2);return [...q.slice(h-8,h+9)]});actual.local={p,m13base:[...qbase.slice(p,p+7)],m13both:[...qboth.slice(p,p+7)],inclusionExclusion:'exact literal -99 at middle reflected pair',widths:variants[0].map(x=>x.length)};
return actual}
const report=model(); if(typeof console!=='undefined')console.log(JSON.stringify(report)); report
