
const pow10=w=>10n**BigInt(w);
function R(n,w){if(w===0){if(n!==0n)throw Error("nonempty zero width");return 0n}let s=n.toString().padStart(w,"0");if(s.length!==w)throw Error("width");return BigInt([...s].reverse().join(""))}
function nvalue(J,r,p,U,k,W,m){let S=pow10(p),B=pow10(k),P=S*B,Q=pow10(m),A=J*B+U,V=U*S+r;return A*P*Q+W*P+(P-1n-V)}
function step(J,r,p,U,k,W,m){let S=pow10(p),B=pow10(k),Q=pow10(m),P=S*B,A=J*B+U,V=U*S+r,T=U-R(U,k),D=R(V,p+k)-A,E=V-R(A,p+k),l=Number(E<0n),Wsum=W+R(W,m)+BigInt(l),h=Number(Wsum/Q);if(D!==R(r,p)*B-J*B-T||E!==T*S+r-R(J,p))throw Error("D/E");
let desired=Number(r>=R(J,p));if(h!==desired)return null;
let JJ=J+S-R(r,p)-BigInt(l),rr=r-R(J,p)+BigInt(1-h)*S,UU=T-1n+BigInt(h)+BigInt(l)*B,WW=Wsum-BigInt(h)*Q,g=Number(JJ>=S);if(rr<0n||rr>=S||UU<0n||UU>=B)throw Error("range");if(g&&k===0)return {boundary:true};
let kap=0n,pp=p,kk=k,mm=m;if(g){kap=UU%10n;UU/=10n;rr+=kap*S;WW+=kap*Q;pp++;kk--;mm++}
let old=nvalue(J,r,p,U,k,W,m),nw=nvalue(JJ,rr,pp,UU,kk,WW,mm),actual=old+R(old,2*(p+k)+m);
if(nw!==actual)throw Error("literal step "+JSON.stringify({J:String(J),r:String(r),p,U:String(U),k,W:String(W),m}));
if(k>0&&actual.toString()===[...actual.toString()].reverse().join(""))throw Error("safe");
let peel=false,PP=pow10(pp),BB=pow10(kk),QQ=pow10(mm);
if(mm>=2&&pp>=2){let a=JJ%10n,u=rr/pow10(pp-1),v=9n-a;if(WW/pow10(mm-1)===u&&WW%10n===v){peel=true;JJ/=10n;rr%=pow10(pp-1);UU=a*BB*10n+UU*10n+u;WW=(WW%pow10(mm-1))/10n;pp--;kk+=2;mm-=2;if(nvalue(JJ,rr,pp,UU,kk,WW,mm)!==actual)throw Error("peel");}}
return{g,l,h,kap,peel,JJ,rr,pp,UU,kk,WW,mm}
}
function test(){let s=8372n,N=0,admissible=0,flats=0,growths=0,peels=0,nonneutral=0,matched=0,opposite=0,emptyW=0,emptyU=0,boundary=0;function rand(m){s=(s*48271n)%2147483647n;return s%m}
for(let i=0;i<100000;i++){let p=1+Number(rand(6n)),k=Number(rand(5n)),m=Number(rand(5n)),S=pow10(p),B=pow10(k),Q=pow10(m),J=S/10n+rand(S-S/10n),r=rand(S),U=rand(B),W=rand(Q);if(k+m===0)continue;N++;let z=step(J,r,p,U,k,W,m);if(!z)continue;if(z.boundary){boundary++;continue}admissible++;if(z.g)growths++;else flats++;if(z.l===z.h)matched++;else opposite++;if(m===0)emptyW++;if(k===0)emptyU++;if(z.peel){peels++;let a=z.UU/pow10(z.kk-1),u=z.UU%10n;if(a!==u)nonneutral++;}}
return{N,admissible,flats,growths,peels,nonneutral,matched,opposite,emptyW,emptyU,boundary}}
console.log(test());
