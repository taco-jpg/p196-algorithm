function rev(n,m){return BigInt([...n.toString().padStart(m,"0")].reverse().join("")||"0")}
function eg(a,l,x,y){let b=a===0?(l===0?x-y:x+y+1n):(l===0?x+y:x-y-1n);if(b<0n||(a===0?b%10n===0n:b%10n===9n))return null;let d=Math.max(x.toString().length,y.toString().length,b.toString().length),B=10n**BigInt(d),delta=a===0?rev(x,d)-rev(b,d):rev(b,d)-rev(x,d),g=l===0?Number(delta<=0n):Number(delta<0n),r=l===0?rev(B-delta,d+g):rev(delta+BigInt(9*g)*B,d+g),E=l===0?y-r:r-y,L=Number(E<0n),z=L?-1n-E:E;return{a:l,l:L,x:y,y:z,g,d,same:L===l,r,delta}}

function check(){let cases=0,phys=0,peels=0,sameF=0,sameG=0,flipF=0,flipG=0,guarded=0;
for(let a=0;a<=1;a++)for(let l=0;l<=1;l++)for(let x=0n;x<51n;x++)for(let y=0n;y<51n;y++){
let v=eg(a,l,x,y);if(!v)continue;cases++;let b=a===0?(l===0?x-y:x+y+1n):(l===0?x+y:x-y-1n), k0=v.d+3,P0=10n**BigInt(k0),A0=a===0?rev(b,k0):P0-1n-rev(b,k0),V0=a===0?x:P0-1n-x,Z0=P0-1n-V0,E0=V0-rev(A0,k0),D0=rev(V0,k0)-A0;
if(E0!==(l?-1n-y:y))throw Error("state");if(D0!==P0/10n**BigInt(v.d)*v.delta)throw Error("D");
let X=P0-BigInt(l)-D0,T=Z0+rev(A0,k0),g=Number(X>=P0),A1=g?X/10n:X,Z1=T%P0,V1=P0-1n-Z1,E1=V1-rev(A1,k0),D1=rev(V1,k0)-A1;
if(A0<P0/10n||A1<P0/10n||g!==v.g||E1!==(v.l?-1n-v.y:v.y)||rev(A1,k0)!==(l?P0-1n-v.r:v.r)||g&&X%10n!==BigInt(9*l))throw Error("outer");let v1=eg(v.a,v.l,v.x,v.y);if(!v1)throw Error("next admissible");if(v.same){if(v.y>=y)throw Error("same sign descent");if(g)sameG++;else sameF++;}else if(g)flipG++;else flipF++;
for(let m0 of [1,2,3,4,5,8])for(let K0 of new Set([0n,1n,2n,3n,4n,5n,7n,8n,9n,12n,17n,33n,123n,203n,444n,1111n,BigInt("3".repeat(m0)),BigInt("4".repeat(m0)),BigInt("9"+"0".repeat(m0-1))])){
let Q0=10n**BigInt(m0);if(K0>=Q0)continue;let S=K0+rev(K0,m0)+1n;if(S>=Q0)continue;let W0=l?K0:Q0-1n-K0,n=A0*P0*Q0+W0*P0+Z0,z=n+rev(n,2*k0+m0);
let k=k0,P=P0,m=m0+g,Q=10n**BigInt(m),K=v.same?S+BigInt(9*g)*Q0:Q0-1n-S,W=v.l?K:Q-1n-K,A=A1,Z=Z1,V=V1,E=E1,D=D1;
if(z!==A*P*Q+W*P+Z||z.toString()===([...z.toString()].reverse().join("")))throw Error("original step or safety");phys++;
while(m>=3){let s=K.toString().padStart(m,"0");if(+s[0]+ +s.at(-1)!==9)break;let w=W.toString().padStart(m,"0");A=A*10n+BigInt(w[0]);Z=BigInt(w.at(-1))*P+Z;P*=10n;k++;Q/=100n;m-=2;K=BigInt(s.slice(1,-1));W=BigInt(w.slice(1,-1));V=P-1n-Z;D*=10n;peels++;if(V-rev(A,k)!==E||rev(V,k)-A!==D||z!==A*P*Q+W*P+Z)throw Error("peel");
}
if(k>=v1.d+1){let D2=P/10n**BigInt(v1.d)*v1.delta;if(D!==D2)throw Error("moving state");}if(K+rev(K,m)+1n<Q)guarded++;if(v.same&&g&&K+rev(K,m)+1n<Q)throw Error("same G guard");
}}
return{cases,phys,peels,sameF,sameG,flipF,flipG,guarded}}
console.log(check());
