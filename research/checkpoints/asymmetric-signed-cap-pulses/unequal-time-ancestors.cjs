
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const pow=k=>10n**BigInt(k),rev=(n,d)=>BigInt([...String(n).padStart(d||0,"0")].reverse().join(""));
let first=0,second=0,clocks=0,safeRows=0;
for(let k of [10,11,19,28,40,61]){
 let X=pow(k),Q=100n*X,P=10n*Q,Y=100000n*X*X,R=Q*Y,W=X/10n+1n;
 if(k>=28)W+=pow(9)+pow(k-10);
 if(k>=47)W+=pow(18)+pow(k-19);
 let target=(R-1n)*((407n*X-2893n)*Y+(2882n*X/10n+407n)+83952n*W*Q);
 let d=k+3,X1=407n*X-2894n,X2=7118n*X/10n-407n;
 const rr=rev(X1,d),carryWord=(pow(k+1)-1n)/9n;
 assert(X2-rr===99n*carryWord,"exact dual carry word");
 let e=[...String(X1).padStart(d,"0")].reverse().map(Number),L=Array.from({length:d+1},(_,i)=>+(i>=2&&i<=d-1));
 let q=e.map((a,i)=>a-L[i]+10*L[i+1]);
 assert(q.every(x=>x>=0&&x<=18),"raw cap sums");
 for(let policy of [0,1,2,3])for(let c of [1058n,1458n,1958n]){
   let dig=q.map((z,i)=>i===0?6:i===d-1?1:policy===0?Math.max(0,z-9):policy===1?Math.min(9,z):policy===2?Math.floor(z/2):i%2===0?Math.min(9,z):Math.max(0,z-9));
   let A0=BigInt(dig.slice().reverse().join("")),b=BigInt(q.map((z,i)=>z-dig[i]).join("")),a=A0+1n,v=-c*W;
   assert(A0+rev(b,d)===X1&&b+rev(A0,d)===X2,"paired cap reconstruction");
   assert(Q<a&&a<2n*Q&&b<=Q-8n,"true internal contact guards");
   const C0=10n*b-v*P,M=Y-b*P-10n*a;
   assert(Y<=C0&&C0<2n*Y&&0n<M&&M+1n<Y&&M%10n===0n,"true outer carry");
   let n=(R-1n)*(a*Y-b+v*Q);
   assert(String(n).length===6*k+15&&n!==rev(n)&&n+rev(n)===target,"first actual ancestor");
   assert(target!==rev(target),"target safe");first++;clocks++;safeRows+=2;
 }
 let alpha=37n*X-263n,d0=k+2,ad=[...String(alpha)].map(Number),t=(R-1n)*((137n*X-263n)*Y-(738n*X/10n-38n)-1458n*W*Q);
 assert(rev(alpha,d0)===738n*X/10n-37n,"no-borrow target difference");
 assert(t+rev(t)===target&&t!==rev(t),"chosen first ancestor");
 for(let pol of [0,1,2,3])for(let c of [602n,712n,822n,932n]){
   let cr=ad.map((x,i)=>pol===0?0:pol===1?9-x:pol===2?Math.floor((9-x)/2):i%2===0?9-x:0);
   if(ad[0]+cr[0]===6)cr[0]=0;
   let a=BigInt(ad.map((x,i)=>x+cr[i]).join("")),C=BigInt(cr.slice().reverse().join("")),u=C+1n,b=-u,v=c*W;
   assert(a-rev(C,d0)===alpha&&rev(a,d0)-C===rev(alpha,d0),"signed no-borrow cap split");
   assert(a<Q&&u<Q&&v<P&&10n*a<P&&10n*u<P,"inside P guards");
   assert(10n*u+v*P<Y&&u*P-10n*a-1n>=0n&&u*P-10n*a-1n<Y,"inside Y guards");
   assert(10n*rev(c)-c===1458n,"payload reverse-difference");
   let n=(R-1n)*(a*Y-b+v*Q);
   assert(String(n).length===6*k+14&&String(t).length===6*k+15,"literal G/F widths");
   assert(n!==rev(n)&&n+rev(n)===t,"second actual ancestor");
   second++;clocks+=2;safeRows+=3;
 }
}
console.log(JSON.stringify({first,second,clocks,safeRows,calendar:"GF"}));
