
const pow10=w=>10n**BigInt(w);
function R(n,w){if(w===0){if(n!==0n)throw Error("zero width");return 0n}return BigInt([...n.toString().padStart(w,"0")].reverse().join(""))}
function nvalue(J,r,p,U,k,W,m){let S=pow10(p),B=pow10(k),P=S*B,Q=pow10(m),A=J*B+U,V=(B-1n-U)*S+r;return A*P*Q+W*P+(P-1n-V)}
function step(J,r,p,U,k,W,m){let S=pow10(p),B=pow10(k),Q=pow10(m),P=S*B,A=J*B+U,V=(B-1n-U)*S+r,T=U+R(U,k)+1n-B,D=R(V,p+k)-A,E=V-R(A,p+k),l=Number(E<0n),Wsum=W+R(W,m)+BigInt(l),h=Number(Wsum/Q);
if(D!==R(r,p)*B-J*B-T||E!==-T*S+r-R(J,p))throw Error("D/E");
if(h!==Number(r<R(J,p)))return null;
let JJ=J+S-R(r,p)-BigInt(1-l),rr=r-R(J,p)+BigInt(h)*S,UU=U+R(U,k)+BigInt(h)-BigInt(l)*B,WW=Wsum-BigInt(h)*Q,g=Number(JJ>=S);
if(rr<0n||rr>=S||UU<0n||UU>=B)throw Error("range");
if(g&&k===0)return{boundary:true};
let kap=0n,pp=p,kk=k,mm=m;if(g){kap=UU%10n;UU/=10n;rr+=(9n-kap)*S;WW+=kap*Q;pp++;kk--;mm++}
let old=nvalue(J,r,p,U,k,W,m),nw=nvalue(JJ,rr,pp,UU,kk,WW,mm),actual=old+R(old,2*(p+k)+m);
if(nw!==actual)throw Error("original step");
let peel=false,BB=pow10(kk);
if(mm>=2&&pp>=2){let a=JJ%10n,b=rr/pow10(pp-1),u=9n-b,v=a;if(WW/pow10(mm-1)===u&&WW%10n===v){peel=true;JJ/=10n;rr%=pow10(pp-1);UU=a*BB*10n+UU*10n+u;WW=(WW%pow10(mm-1))/10n;pp--;kk+=2;mm-=2;if(nvalue(JJ,rr,pp,UU,kk,WW,mm)!==actual)throw Error("peel");}}
return{g,l,h,kap,peel,JJ,rr,pp,UU,kk,WW,mm,safe:actual!==R(actual,actual.toString().length)}
}
function test(){let s=8372n,N=0,admissible=0,flats=0,growths=0,peels=0,safe=0,matched=0,opposite=0,boundary=0;function rand(m){s=(s*48271n)%2147483647n;return s%m}
for(let i=0;i<100000;i++){let p=1+Number(rand(6n)),k=Number(rand(5n)),m=Number(rand(5n)),S=pow10(p),B=pow10(k),Q=pow10(m),J=S/10n+rand(S-S/10n),r=rand(S),U=rand(B),W=rand(Q);if(k+m===0)continue;N++;let z=step(J,r,p,U,k,W,m);if(!z)continue;if(z.boundary){boundary++;continue}admissible++;if(z.g)growths++;else flats++;if(z.l===z.h)matched++;else opposite++;if(z.safe)safe++;if(z.peel)peels++}
return{N,admissible,flats,growths,peels,matched,opposite,safe,boundary}}
console.log(test());
