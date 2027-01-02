'use strict';
const R=(x,p=x.toString().length)=>BigInt(x.toString().padStart(p,"0").split("").reverse().join(""));
const chk=(c,m)=>{if(!c)throw Error(m)};
const L=(Q,A,B)=>A*Q*Q+(Q-1n-B)*Q+B;
const H=(Q,A,B)=>A*Q*Q+(Q-1n-A)*Q+B;
let exhaustive=0,flatL=0,flatH=0,switchBorrow=0,construct=0,low=0,mid=0,growth=0;
for(let p=1;p<=2;p++){const Q=10n**BigInt(p);for(let A=Q/10n;A<Q;A++)for(let B=0n;B<Q;B++){
 const n=L(Q,A,B),f=n+R(n),a=f/(Q*Q),b=f%Q,m=f/Q%Q,fflat=a<Q;
 const actualL=fflat&&m===Q-1n-b,actualH=fflat&&m===Q-1n-a;
 const ra=R(A,p),rb=R(B,p),s=A+rb,t=B+ra;
 const expectedL=A===B+Q/10n&&s+1n<Q;
 const expectedH=(A===B&&s+1n<Q)||(B===A+1n&&t>=Q&&s+1n<Q);
 chk(actualL===expectedL,"L");chk(actualH===expectedH,"H");
 if(actualL)flatL++;if(actualH)flatH++;if(actualH&&B===A+1n)switchBorrow++;exhaustive++;
}}
for(let j=1;j<=30;j++){const J=10n**BigInt(j),h=J/10n;
const as=new Set([h+1n,2n*h+1n,4n*h+1n,5n*h-1n,5n*h+1n,6n*h+1n,9n*h+1n,J-1n,...(j===1?[2n,3n,4n,5n,6n,7n,8n,9n]:[])]);
for(const a of as)if(a>h&&a<J&&a%10n!==0n)for(const k of [j+1,j+2,j+9,2*j+7,100+j]){
 const K=10n**BigInt(k),Q=J*K,p=j+k,b=R(a,j),D=11n*h,A=a*K-1n,B=a*K,X=a*K+b,Y=X-D;
 const n=L(Q,A,B),n1=H(Q,X,Y),S=X+Y,M=2n*(Q-1n-X),n2=S*(Q*Q+1n)+M*Q;
 chk(n.toString().length===3*p&&n1.toString().length===3*p,"width");chk(n+R(n)===n1,"first");
 chk(R(X,p)===X&&R(Y,p)===Y,"pal blocks");chk(n1+R(n1)===n2,"second");chk([n,n1,n2].every(x=>x!==R(x)),"safe");
 if(S<Q&&M>=Q){chk(n2===L(Q,S+1n,S)+(M-Q-(Q-1n-S))*Q,"low");low++;}
 else if(S<Q){chk(j===1&&a===5n&&n2===Q**3n-11n*Q-1n,"middle");mid++;}
 else{chk(n2.toString().length===3*p+1,"grow");growth++;}
 construct++;
}}
console.log(JSON.stringify({exhaustive,flatL,flatH,switchBorrow,construct,low,mid,growth}));
