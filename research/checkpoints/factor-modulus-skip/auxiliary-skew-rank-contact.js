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
let t1=F(target),a1=t1/(Q2*Q2),l1=t1%(Q2*Q2);assert.notEqual((a1+l1)%(Q2-1n),0n);
let t12=target;for(let i=0;i<12;i++)t12=F(t12);let Q3=10n*Q2,a12=t12/(Q3*Q3),l12=t12%(Q3*Q3);assert.notEqual((a12+l12)%(Q3-1n),0n);
let s12=t12.toString(),q12=Array.from({length:s12.length>>1},(_,i)=>+s12[i]+ +s12[s12.length-1-i]),w3=a12.toString().length;assert.equal(w3,229);assert.equal(q12[0],10);assert.equal(q12[w3-1],0);
// Correct orientation: first T pair sum is 9+high-minus-low=10, not8.
assert.equal(9+ds[0],10);
let ports=new Set(["0,0"]),failure=-1;
for(let i=0;i<(w3>>1);i++){let j2=w3-1-i,required=i<ds.length*2?9+(i<ds.length?ds[i]:-ds[2*ds.length-1-i]):18,next=new Set();
 for(let k of ports){let [l,h]=k.split(',').map(Number);for(let ln=0;ln<=1;ln++)for(let hn=0;hn<=1;hn++)if(q12[i]+q12[j2]+l+hn===required+10*(ln+h))next.add(ln+','+hn)}
 ports=next;if(!ports.size){failure=i;assert.equal(q12[i],17);assert.equal(q12[j2],1);assert.equal(required,12);break}assert.equal(ports.size,1);
}
assert.equal(failure,50);
// More general ANY length110 M at rank119 gives T middle digit9, impossible with actual q_middle12.
assert.equal(q12[114],12);for(let cin=0;cin<=1;cin++)for(let cout=0;cout<=1;cout++)assert.notEqual(12+cin,9+10*cout);
// Exact unique carry-free inverse skew peeling for the actual witness.
let Tprev=(aux[10]+1n)*(Q-1n),E=A-R(Tprev),td=[...Tprev.toString()].map(Number),fail=-1;
assert.equal(td.length,w);
for(let i=0;i<(w>>1);i++){
 let j2=w-1-i,base=pow(j2)-pow(i),bound=0n;for(let k=i+1;k<(w>>1);k++)bound+=9n*(pow(w-1-k)-pow(k));let choices=[];
 for(let delta=-td[j2];delta<=td[i];delta++){let rr=E-BigInt(delta)*base;if(rr%pow(i+1)===0n&&rr>=-bound&&rr<=bound)choices.push(rr)}
 if(choices.length!==1){fail=i;break}E=choices[0]
}
assert.equal(fail,56);
console.log(JSON.stringify({sourceWidth:n.toString().length,targetWidth:target.toString().length,carryColumns:w,auxClocks:12,rankGain:1,exactOriginal:true,safeEndpoints:true,sameAuxiliarySkew:true,priorFailureIndex:fail,forwardFactorLoss:1,forwardLiteralRank119:false,forwardSameFoldFailurePair:50,forwardAnyLength110Middle:false}));
