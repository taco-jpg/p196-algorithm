'use strict';
const assert=require('node:assert/strict'),pow=n=>10n**BigInt(n),R=(x,p=x.toString().length)=>BigInt(x.toString().padStart(p,'0').split('').reverse().join('')),Phi=x=>pow(x.toString().length)+x-R(x),F=x=>x+R(x);
const raw=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q=[...raw].map(x=>x.charCodeAt(0)-48).concat([9,9,9,9]),ds=q.map(x=>x-9),D0=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join(''));
const aux=[D0];for(let i=0;i<12;i++)aux.push(Phi(aux[i]));
const Q=pow(117),M=aux[11]+1n,Mf=aux[12]+1n,A=BigInt("31122843930134649664649539413117527420124213675353324999555500110013558320100017049004100020000010360000061293058549998885156634678393067712478090282688525875814335276705000100000000000000000000000000000000000000000000000000000000"),Dnew=BigInt("52334698860159409329297978925334065840148338339706650055005329295726615895043867646912920706609614892119366674"),n0=BigInt("12002850000034700000000040020020008420105004670000000055080800000060000700600100470337000052043143070130006000080800795800048000879000007040005004500099008080757070500700303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000291943955939499939794499458996196459494166599964799476999966969465597219939599999299441299989972921945973759135534969699942335349991191999992569129989984646694999003939991191"),L=M*(Q-1n)-A,w=A.toString().length;
assert.equal(w,230);assert.equal(Phi(Dnew),Phi(D0));assert.equal(Dnew-R(Dnew),D0-R(D0));
let W=0n,c=0n,T=M*(Q-1n);for(let i=0;i<w;i++){let r=A/pow(i)%10n+L/pow(i)%10n+c;c=r/10n;assert.equal(r%10n,T/pow(i)%10n);if(i<w-1)W+=c*pow(w-2-i)}
assert.equal(c,0n);assert.equal(R(A,w)+R(L,w),(Mf-M)*(Q-1n)+99n*W);
assert.equal(99n*(A-R(A,w)-W),(Mf+99n*M)*(Q-1n)-100n*(Dnew+1n)*(10n*Q-1n));
const H=A+R(L,w),At=H/100n,Q2=10n*Q,contact=A*Q*Q+L,n1=F(n0),target=At*(Q2*Q2-1n)+(Dnew+1n)*(Q2-1n);
assert.equal(H%100n,0n);assert.equal(F(contact),target);assert.equal(F(n1),target);assert.notEqual(n1,contact);
function fold(n){let s=n.toString(),h=s.length>>1;return {pairs:Array.from({length:h},(_,i)=>+s[i]+ +s[s.length-1-i]),center:s.length%2?2*+s[h]:null}}
assert.deepEqual(fold(n1),fold(contact));
for(let n of [n0,n1,contact,target]){assert.equal(n.toString().length,464);assert.notEqual(n,R(n));}
assert(fold(n0).pairs.slice(230).every(q=>q===0));
console.log(JSON.stringify({sourceWidth:n0.toString().length,middleWidth:n1.toString().length,targetWidth:target.toString().length,rankGain:1,actualSafeSteps:2,contactCarryColumns:w,auxClocks:12,distinctMiddle:true,exactSameFold:true,exactOriginalCommonFuture:true,allShownNonpal:true,priorGapRaw:fold(n0).pairs.slice(230)}));
