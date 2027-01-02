// Exact literal audit of the corrected BOTH-orientation count gauge.
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const rev=(x,e)=>BigInt(String(x).padStart(e,"0").split("").reverse().join(""));
const R=x=>rev(x,String(x).length);
const f=x=>x+R(x);
const geo=(Y,m)=>(Y**BigInt(m)-1n)/(Y-1n);
let count=0,safeCommon=0,columns=0;
for(let r=1;r<=12;r++)for(let extra=0;extra<=3;extra++)for(let delta=1;delta<=8;delta++)
for(let b=0;b+delta<=8;b++)for(let m=1;m<=7;m++){
 const X=10n**BigInt(r),e=r+1,Y=10n**BigInt(e+extra),a=BigInt(10-b-delta)*X-BigInt(b+1),E=BigInt(b+1)*X-BigInt(10-b-delta),B=a+E;
 assert(a>=X&&a<10n*X&&E>=0n&&E<10n*X&&B>=X&&B<10n*X,"caps");
 assert(rev(a,e)-a===rev(B,e)&&rev(E,e)-E===rev(B,e),"both orientations");
 const D=a*Y+E,N=D*geo(Y,m),M=B*geo(Y,m+1);
 assert(String(N).length===m*(e+extra)+e&&String(M).length===String(N).length,"width");
 assert(N!==R(N)&&M!==R(M),"unsafe source");
 assert(f(N)===f(M),"same next");
 assert(f(M)===11n*(X-1n)*geo(Y,m+1),"literal shared");
 if(r>=2){assert(f(M)!==R(f(M)),"shared palindrome");safeCommon++}
 count++;columns+=String(N).length+String(M).length+String(f(M)).length;
}
console.log("PASS",count,"gauges",safeCommon,"nonpal common successors r>=2",columns,"digits");
console.log("Conditional renewal requires an ACTUAL independent B*R_m <-> D*R_m component edge for every m; not asserted by this audit.");
