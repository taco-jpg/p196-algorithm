'use strict';
const assert=require('node:assert/strict'),pow=n=>10n**BigInt(n),R=(x,p=x.toString().length)=>BigInt(x.toString().padStart(p,'0').split('').reverse().join('')),Phi=x=>pow(x.toString().length)+x-R(x),F=x=>x+R(x);
const raw=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q=[...raw].map(x=>x.charCodeAt(0)-48).concat([9,9,9,9]),ds=q.map(x=>x-9);
const d0=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join(''));
assert.equal(d0.toString().length,110);
const aux=[d0];for(let i=0;i<12;i++)aux.push(Phi(aux[i]));
let r=aux[12].toString();assert.equal(r.length,113);for(let i=0;i<q.length;i++)assert.equal(9+ +r[i]- +r[r.length-1-i],q[i]);for(let i=q.length;i<(r.length>>1);i++)assert.equal(+r[i],+r[r.length-1-i]);
const p=117,Q=pow(p),M=aux[11]+1n,Mplus=aux[12]+1n,j=M.toString().length,w=p+j,A=BigInt("31122843930134649664649539413117527420124213675353324999555500110013558320100017049000010020000010360000061293058549998885156634678393067712479050282688525875814335276705000100000000000000000000000000000000000000000000000000000000"),Dnew=BigInt("52334698860159409329297978925334065840148338339706650055005329295726615895043867646912920706609614892119366674"),Mnew=Dnew+1n,L=M*(Q-1n)-A,Q2=10n*Q;
assert.equal(j,113);assert.equal(A.toString().length,w);assert(L>=0n&&L<Q*Q);assert.equal(Phi(Dnew),Phi(d0));for(let i=0;i<q.length;i++){let s=Dnew.toString();assert.equal(+s[i]- +s[s.length-1-i],ds[i]);}
let W=0n,c=0n,T=M*(Q-1n);for(let i=0;i<w;i++){let a=A/pow(i)%10n,l=L/pow(i)%10n,t=a+l+c;c=t/10n;assert.equal(t%10n,T/pow(i)%10n);if(i<w-1)W+=c*pow(w-2-i);}
assert.equal(c,0n);assert.equal(R(A,w)+R(L,w),(Mplus-M)*(Q-1n)+99n*W);
assert.equal(99n*(A-R(A,w)-W),(Mplus+99n*M)*(Q-1n)-100n*Mnew*(10n*Q-1n));
const H=A+R(L,w),Lo=L+R(A,w),At=H/100n,Lt=Mnew*(Q2-1n)-At,n=A*Q*Q+L,target=At*Q2*Q2+Lt;
assert.equal(H%100n,0n);assert.equal(Lo,Lt);assert.equal(F(n),target);assert.equal(n.toString().length,464);assert.equal(target.toString().length,464);assert.notEqual(n,R(n));assert.notEqual(target,R(target));

let n2=target,out=[],st=[0,1,2,3],lo=x=>x>>1,hi=x=>x&1;
for(let tm=0;tm<=12;tm++){
 let s=n2.toString(),len=s.length,m=s.length>>1,q=Array.from({length:m},(_,i)=>+s[i]+ +s[len-1-i]),last=q.findLastIndex(x=>x!==0),viable=[];
 assert(len%2===0||+s[m]===0);
 for(let p2=Math.floor(len/4)+1;p2<=Math.floor((len-last-1)/2);p2++){
  let w2=len-2*p2,mid=w2>>1;for(let top=0;top<=1;top++){let j2=w2+top-p2,k=j2-top;if(j2<=0||j2>p2)continue;
   let states=new Set(),T=(i,a,b)=>q[i]+q[w2-1-i]+lo(a)+hi(b)-10*(lo(b)+hi(a));
   if(w2%2){let tmid=j2<p2?9:top?8:9;for(let a of st)if(q[mid]+lo(a)===tmid+10*hi(a))states.add(a)}else for(let a of st)if(lo(a)===hi(a))states.add(a);
   for(let i=mid-1;i>=k&&states.size;i--){let desired=(top&&i===k)?17:18,ns=new Set();for(let a of st)for(let b of states)if(T(i,a,b)===desired)ns.add(a);states=ns}
   if(!states.size)continue;
   let dp=new Set();for(let b of states)dp.add(4*top+b);
   for(let i=0;i<k>>1&&dp.size;i++){let jj=k-1-i,nd=new Set();for(let key of dp){let a=key>>2,d=key&3;for(let b of st)for(let c of st){let x=T(i,a,b),y=T(jj,c,d);if(x<0||x>18||y<0||y>18||x+y!==18)continue;nd.add(4*b+c)}}dp=nd}
   let sols=0;for(let key of dp){let a=key>>2,b=key&3;if(k%2?T(k>>1,a,b)===9:a===b)sols++}
   if(sols)viable.push({p:p2,w:w2,j:j2,top,sols});
 }}
 if(tm===0){assert.equal(viable.length,1);assert.equal(viable[0].p,118);assert.equal(viable[0].top,0)}else assert.equal(viable.length,0);
 out.push({tm,len,last,viable});n2=F(n2)
}
console.log(JSON.stringify(out));