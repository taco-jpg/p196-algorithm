const rev=n=>BigInt([...String(n)].reverse().join(""));
function make(s,k){const Q=10n**BigInt(s),K=Q*Q-1n,L=(16*k+20)*s,T=10n**BigInt(L)-1n;let S=0n,Sr=0n,D=0n,P=0n,starts=[];for(let i=0;i<k;i++){let p=(6+8*i)*s,q=i%2===0?p:L-2*s-p,qr=L-2*s-q;starts.push(q);S+=10n**BigInt(q);Sr+=10n**BigInt(qr);D+=10n**BigInt(qr-1)+10n**BigInt(qr+2*s);P+=10n**BigInt(qr-1)}
const N=2n*T-K*S-D,Y=N+rev(N),Y0=11n*(T-Q*Q*(S+Sr))+99n*P; if(Y!==Y0||N===rev(N)||Y===rev(Y))throw Error("forward identity");
let digits=[...String(N)].reverse().map(Number),qs=[],l=0,h=1; if(digits.length!==L+1||digits[L]!==1)throw Error("wrong width");
for(let i=0;i<L/2;i++){let u=digits[i],v=digits[L-1-i],cand=[];for(let q=1*(i===0);q<=18;q++)for(let b=0;b<2;b++)if(Number(q+b>=10)===h&&(q+l)%10===u&&(q+b)%10===v)cand.push([q,Number(q+l>=10),b]);
if(cand.length!==1)throw Error("not unique ordinary transition "+JSON.stringify({i,u,v,l,h,cand}));let[q,a,b]=cand[0];qs.push(q);l=a;h=b}
if(l!==h)throw Error("true even center mismatch");let hi=qs.map(q=>Math.min(9,q)),lo=qs.map((q,i)=>q-hi[i]).reverse(),A=BigInt(hi.concat(lo).join(""));if(A+rev(A)!==N||A===rev(A))throw Error("actual inverse replay mismatch");
return {s,k,L,ancestor:A,source:N,target:Y,ports:qs.length}}
let ok=0;for(let s=2;s<=8;s++)for(let k=1;k<=5;k++){make(s,k);ok++}console.log(ok);