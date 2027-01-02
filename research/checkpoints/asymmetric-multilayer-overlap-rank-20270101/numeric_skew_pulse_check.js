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



function divide(s,e){const X=10n**BigInt(e),Q=X-1n;let r=0n,parts=[],f=s.length%e||e;for(let i=0;i<s.length;){let l=i===0?f:e;let t=r*10n**BigInt(l)+BigInt(s.slice(i,i+l)),q=t/Q;r=t%Q;parts.push(q.toString().padStart(l,'0'));i+=l;}ok(r===0n,'divide exactly');return parts.join('').replace(/^0+/,'')}
function rw(s){return s.length===0?'0':s}
function experiment(){
let pl=compress(3),e=11,L=pl.lay.len,initialN=pl.N;ok(gcd(BigInt(e),BigInt(L))===1n,'coprime');
let N=27*Math.ceil((initialN+45*e+121*(e+2)+20)/27);while(imod(2*N*L+2,e)===0||imod(2*N*L+2,e)===e-1)N+=27;
pl.N=N;pl.W=2*N*L;let {M9:s,W}=literal(pl);let U=s.length-1,u=imod(U,e),H=Math.floor(U/e),V=U-e;let a=Array.from(reverse(s),Number),original=a.slice();
const Q=10n**BigInt(e)-1n,pow=k=>10n**BigInt(imod(k,e));let rem=BigInt(residue(s,Number(Q)));
let g=gcd(Q,99n),D=solve(99n,-rem,Q),need=Array(e).fill(0);
for(let i=0;i<e;i++){let d=Number(D%10n);D/=10n;let r=imod(U-i-1,e);need[imod(r+1,e)]+=d;need[r]-=10*d}
ok(D===0n,'repair base digits');let check=mod(rem+need.reduce((z,x,r)=>z+BigInt(x)*(pow(r)-pow(U-r)),0n),Q);ok(check===0n,'repair modular check');
let used=new Set();for(let j=initialN+1;j<N && need.some(x=>x!==0);j++){let p=j*L,r=p%e,d=Math.sign(need[r])*Math.min(2,Math.abs(need[r]));if(!d)continue;ok(a[p]+d>=0&&a[p]+d<=9&&a[U-p]-d>=0&&a[U-p]-d<=9,'capacity old repair');a[p]+=d;a[U-p]-=d;need[r]-=d;used.add(j)}
ok(need.every(x=>x===0),'repair complete');let s0=reverse(a.join('')),P0=divide(s0,e);ok(P0.length===V+1,'quotient true width');let start=Math.max(...Array.from(used),initialN)+1;
let operations=[];for(let i=0;i<10;i++){operations.push(['A',e-1,1]);for(let k=0;k<5;k++)operations.push(['B',0,-1]);operations.push(['C',1,1]);for(let k=0;k<(i===9?6:5);k++)operations.push(['B',0,-1])}
let last=0,events=[];for(let [cat,res,d] of operations){while(start<N&&(used.has(start)||start*L%e!==res))start++;ok(start<N,'pulse stock');let p=start*L,j=(p+(cat==='A'?1:cat==='C'?-1:0))/e;ok(Number.isInteger(j)&&j>last,'increasing block');last=j;events.push({j,cat});ok(a[p]+d>=0&&a[p]+d<=9&&a[U-p]-d>=0&&a[U-p]-d<=9,'pulse capacity');a[p]+=d;a[U-p]-=d;used.add(start);start++}
let s1=reverse(a.join('')),P1=divide(s1,e);ok(P1.length===V+1,'true width again');ok(addRev(s1)===addRev(s)&&addRev(s0)===addRev(s),'raw literal equal');let lo=Array.from(reverse(P0),Number),hi=Array.from(reverse(P1),Number);
let A=10,B=101,C=10,idx=0,bad=0,maxBad=0,all=0,marginMin=1000,margins=[],sample=[];
function block(ar,p){return ar[p]+10*ar[p+1]+100*ar[p+2]}
let lower=events[0].j,upper=events.at(-1).j;let expected=lo.slice();
for(let j=lower;j<=upper;j++){while(idx<events.length&&events[idx].j<=j){let cat=events[idx++].cat;if(cat==='A')A--;else if(cat==='B')B--;else C--}
let l=A-10*B+100*C,h=100*A-10*B+C;if(!l&&!h)continue;let p=e*j-1,q=e*(H-1-j)+u-1,bl=block(lo,p),bh=block(lo,q),x=bl+l,y=bh+h;ok(p+2<q,'disjoint');all++;marginMin=Math.min(marginMin,x,y,999-x,999-y);
if(x<0||x>999||y<0||y>999){bad++;maxBad=Math.max(maxBad,Math.max(-x,-y,x-999,y-999));if(sample.length<12)sample.push({j,l,h,bl,bh,x,y,act:[block(hi,p),block(hi,q)]})}
else{for(let k=0;k<3;k++){expected[p+k]=Math.floor(x/10**k)%10;expected[q+k]=Math.floor(y/10**k)%10;}}}
let diff=0;for(let i=0;i<lo.length;i++)if(lo[i]!==hi[i])diff++;
// exact original numeric quotient correction checked by long-division and chunk residue of the closed formula in a safe bounded modulus
const chk=1000000007n,mp=new Map();function modpow(exp){let b=10n,x=1n,k=BigInt(exp);while(k){if(k%2n)x=x*b%chk;b=b*b%chk;k/=2n}return x}
let cmod=0n;A=10;B=101;C=10;idx=0;for(let j=lower;j<=upper;j++){while(idx<events.length&&events[idx].j<=j){let cat=events[idx++].cat;if(cat==='A')A--;else if(cat==='B')B--;else C--;}let l=A-10*B+100*C,h=100*A-10*B+C;cmod=mod(cmod+BigInt(l)*modpow(e*j-1)+BigInt(h)*modpow(e*(H-1-j)+u-1),chk)}
let res0=BigInt(residue(P0,Number(chk))),res1=BigInt(residue(P1,Number(chk)));ok(mod(res1-res0,chk)===cmod,'closed correction congruence diagnostic');
let out={m:3,e,L,N,W,u,Pwidth:P0.length,repair:used.size-121,all,bad,maxBad,marginMin,diff,sample,p0head:P0.slice(0,32),p1head:P1.slice(0,32),p0tail:P0.slice(-32),p1tail:P1.slice(-32)};

let cuts=new Set([lower,upper+1]);for(let k=1;k<N;k++){let p=k*L,res=p%e,j=res===e-1?(p+1)/e:res===0?p/e:res===1?(p-1)/e:null;if(j!==null&&j>=lower&&j<=upper+1)cuts.add(j)}
let cc=Array.from(cuts).sort((x,y)=>x-y),segmentFail=0,segmentExample=null,segPairs=0;
A=10;B=101;C=10;idx=0;
for(let i=0;i<cc.length-1;i++){let from=cc[i],to=cc[i+1]-1;if(to<from)continue;while(idx<events.length&&events[idx].j<=from){let cat=events[idx++].cat;if(cat==='A')A--;else if(cat==='B')B--;else C--}
let l=A-10*B+100*C,h=100*A-10*B+C;if(!l&&!h)continue;let mnL=1000,mxL=-1,mnH=1000,mxH=-1,wl={},wh={};
for(let j=from;j<=to;j++){let p=e*j-1,q=e*(H-1-j)+u-1,bl=block(lo,p),bh=block(lo,q);if(bl<mnL){mnL=bl;wl.min=j}if(bl>mxL){mxL=bl;wl.max=j}if(bh<mnH){mnH=bh;wh.min=j}if(bh>mxH){mxH=bh;wh.max=j}}
let ll=-mnL-Math.min(0,l),lh=999-mxL-Math.max(0,l),hl=-mnH-Math.min(0,h),hh=999-mxH-Math.max(0,h);
segPairs++;if(ll>lh||hl>hh){segmentFail++;if(!segmentExample)segmentExample={from,to,l,h,mnL,mxL,mnH,mxH,ll,lh,hl,hh,wl,wh}}}
out.segments={segPairs,segmentFail,segmentExample};


let z=new Int16Array(lo.length),starts=[];A=10;B=101;C=10;idx=0;for(let j=lower;j<=upper;j++){while(idx<events.length&&events[idx].j<=j){let cat=events[idx++].cat;if(cat==='A')A--;else if(cat==='B')B--;else C--;}let l=A-10*B+100*C,h=100*A-10*B+C,p=e*j-1,q=e*(H-1-j)+u-1;if(l){z[p]+=l;starts.push(p)}if(h){z[q]+=h;starts.push(q)}}
let c=0,maxExtra=0,prev=-100,carryExtra=0;for(let i=0;i<lo.length;i++){if(z[i]){if(i-prev>=3)ok(c===0,'carry does not cross next pulse block');prev=i}let v=lo[i]+z[i]+c,d=imod(v,10);c=Math.floor(v/10);ok(d===hi[i],'exact normalization digit');if(c!==0&&i-prev>=2){maxExtra=Math.max(maxExtra,i-prev-1);carryExtra++}}
ok(c===0,'true quotient end carry');
let cap=3+2*maxExtra,minGap=e-cap;
let reversalCheck=false;
if(minGap>=0){
let expected=Array.from(reverse(P0),Number);let zstarts=new Set(starts);A=10;B=101;C=10;idx=0;for(let j=lower;j<=upper;j++){while(idx<events.length&&events[idx].j<=j){let cat=events[idx++].cat;if(cat==='A')A--;else if(cat==='B')B--;else C--;}let l=A-10*B+100*C,h=100*A-10*B+C;if(!l&&!h)continue;let p=e*j-1-maxExtra,q=e*(H-1-j)+u-1-maxExtra;let max=10**cap;let get=(ar,p)=>ar.slice(p,p+cap).reduceRight((v,x)=>10*v+x,0);
let a0=get(lo,p),b0=get(lo,q),a1=a0+l*10**maxExtra,b1=b0+h*10**maxExtra;ok(a1>=0&&a1<max&&b1>=0&&b1<max,'larger guard');ok(a1===get(hi,p)&&b1===get(hi,q),'exact expanded normalization');
for(let k=0;k<cap;k++){expected[p+k]=Math.floor(a1/10**k)%10;expected[q+k]=Math.floor(b1/10**k)%10;}}
ok(expected.every((x,i)=>x===hi[i]),'all literal quotient edits localized');reversalCheck=true;
}
let skewCount=0,firstSkew=null;for(let i=0;i<lo.length/2;i++){let a0=lo[i]-lo[V-i],a1=hi[i]-hi[V-i];if(a0!==a1){skewCount++;if(firstSkew===null)firstSkew={i,old:[lo[i],lo[V-i]],new:[hi[i],hi[V-i]],a0,a1}}}
ok(skewCount>0,'literal skew changes');out.normalization={maxExtra,cap,minGap,carryExtra,reversalCheck,normalizedExact:true,skewCount,firstSkew}


/* Exact constructive uniform offset guard on the SAME literal source. */
let pad=4,capG=3+2*pad;ok(capG<=e,'guard width');let X=10**e;
let eventsBad=[],active=[];A=10;B=101;C=10;idx=0;
const getE=(ar,p)=>ar.slice(p,p+e).reduceRight((x,d)=>10*x+d,0);
function addBad(v,lambda,mirror){if(!lambda)return;let len=Math.abs(lambda)*10**pad,base=lambda>0?X-len:0;
for(let c0 of [0,1]){let st=imod(base-v-c0,X),end=st+len-1;if(end<X)eventsBad.push({l:st,r:end,mirror});else{eventsBad.push({l:st,r:X-1,mirror});eventsBad.push({l:0,r:end-X,mirror})}}}
for(let j=lower;j<=upper;j++){while(idx<events.length&&events[idx].j<=j){let cat=events[idx++].cat;if(cat==='A')A--;else if(cat==='B')B--;else C--;}let l=A-10*B+100*C,h=100*A-10*B+C;if(!l&&!h)continue;let p=e*j-1-pad,q=e*(H-1-j)+u-1-pad,bl=getE(lo,p),bh=getE(lo,q);active.push({p,q,l,h});addBad(bl,l,false);addBad(bh,h,true)}
ok(436*active.length<10**(3+pad),'strict union bound');
function countBad(prefix,k){let scale=10**(e-k),step=10**k,loA=prefix*scale,hiA=loA+scale-1,revPrefix=Number(reverse(String(prefix).padStart(k,'0'))),sum=0;for(let b of eventsBad){if(b.mirror){sum+=Math.floor((b.r-revPrefix)/step)-Math.floor((b.l-1-revPrefix)/step)}else sum+=Math.max(0,Math.min(hiA,b.r)-Math.max(loA,b.l)+1)}return sum}
let prefix=0;for(let k=1;k<=e;k++){let good=false,scale=10**(e-k);for(let digit=(k===1?5:0);digit<=9;digit++){let p=10*prefix+digit;if(countBad(p,k)<scale){prefix=p;good=true;break}}ok(good,'conditional expectation')}
let offset=prefix,offsetDigits=Array.from(String(offset).padStart(e,'0')).reverse().map(Number);ok(countBad(prefix,e)===0,'all cap carry options excluded');
let leftBound=active[0].p,rightBound=active.at(-1).p+e-1,lowPhase=imod(active[0].p,e);
let left=Array.from({length:e},()=>[]),right=Array.from({length:e},()=>[]);
for(let j=1;j<N;j++){if(used.has(j))continue;let p=j*L,r=p%e;if(p<=leftBound)left[r].push(j);if(p>rightBound)right[r].push(j)}
let aa=Array.from(reverse(s0),Number),bb=Array.from(reverse(s1),Number),paired=0;
function change(ar,j,d){let p=j*L;ok(ar[p]+d>=0&&ar[p]+d<=9&&ar[U-p]-d>=0&&ar[U-p]-d<=9,'offset physical capacity');ar[p]+=d;ar[U-p]-=d;}
for(let t=0;t<e;t++){let r=imod(lowPhase+t,e),d=offsetDigits[t];let k=0;while(d){let v=Math.min(2,d);ok(k<left[r].length&&k<right[r].length,'guard stock phase');let j1=left[r][k],j2=right[r][k];change(aa,j1,-v);change(aa,j2,v);change(bb,j1,-v);change(bb,j2,v);d-=v;k++;paired++;}}
let ss0=reverse(aa.join('')),ss1=reverse(bb.join(''));ok(addRev(ss0)===addRev(s)&&addRev(ss1)===addRev(s),'guard aliases actual same next');
let PA=divide(ss0,e),PB=divide(ss1,e),xa=Array.from(reverse(PA),Number),xb=Array.from(reverse(PB),Number);ok(PA.length===P0.length&&PB.length===P0.length,'guard true quotient width');
let expect=xa.slice(),margin=1000;
for(let {p,q,l,h} of active){let a0=getE(xa,p),b0=getE(xa,q),a1=a0+l*10**pad,b1=b0+h*10**pad;ok(a1>=0&&a1<X&&b1>=0&&b1<X,'guard cap range');ok(a1===getE(xb,p)&&b1===getE(xb,q),'guard exact cap changes');for(let k=0;k<e;k++){expect[p+k]=Math.floor(a1/10**k)%10;expect[q+k]=Math.floor(b1/10**k)%10;}}
ok(expect.every((d,i)=>d===xb[i]),'guard exact outside unchanged');
let sk=0;for(let i=0;i<xa.length/2;i++)if(xa[i]-xa[V-i]!==xb[i]-xb[V-i])sk++;
out.uniformGuard={offset:String(offset).padStart(e,'0'),paired,eventsBad:eventsBad.length,J:active.length,cap:capG,pad,allCarryOptionsExcluded:true,actualRankAndSameNext:true,actualLiteralCapChanges:true,skewChanged:sk};

return out}
const report=experiment(); if(typeof console!=='undefined')console.log(JSON.stringify(report)); report
