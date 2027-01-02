
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const pow=k=>10n**BigInt(k), rev=(n,d)=>BigInt([...String(n).padStart(d||0,"0")].reverse().join(""));
const N=(a,b,v,Q,Y)=>(10n*a*Q+v)*Y*Y/10n-(b*Q+a)*Y+b-v*Q;
let cases=0,clocks=0,safeRows=0;
for(let k of [10,11,19,20,24,28,36,52,80])for(let pat of [0,1,2,3]){
 let X=pow(k),ds=Array(k).fill("0");ds[0]=ds[k-1]="1";
 if(pat>=1&&k>=19&&k%2===1)ds[(k-1)/2]="1";
 if(pat>=2&&k>=28){ds[9]=ds[k-10]="1";}
 if(pat>=3&&k>=47){ds[18]=ds[k-19]="1";}
 let ps=ds.map((v,i)=>v==="1"?i:-1).filter(i=>i>=0);
 if(ps.some((p,i)=>i>0&&p-ps[i-1]<9))continue;
 let W=BigInt(ds.join(""));assert(W===rev(W),"pal tape");
 let ap=Array.from({length:k},(_,i)=>String(1+(Math.min(i,k-1-i)+pat)%8)).join("");
 let a=BigInt(ap),b=X-1n-a,Q=100n*X,P=10n*Q,Y=100000n*X*X,R=Q*Y,m=2*k+5;
 assert(a===rev(a)&&b===rev(b),"pal cap complement");
 let rows=[[a,b,-5n*W],[X-1n,-X/10n-1n,45n*W],[2n*X-2n,9n*X/10n-2n,-9n*W],
 [11n*X-22n,-11n*X/10n-11n,891n*W],[110n*X-132n,869n*X/10n-110n,-1089n*W],
 [209n*X-1452n,-1441n*X/10n-209n,96921n*W],[407n*X-2893n,-2882n*X/10n-407n,83952n*W]];
 let ns=rows.map(r=>N(...r,Q,Y)),width=[0,0,1,2,3,3,3];
 for(let i=0;i<ns.length;i++){
  assert(String(ns[i]).length===6*k+12+width[i],"true width");
  assert(ns[i]!==rev(ns[i]),"safe");
  assert(ns[i]%(R-1n)===0n,"retained actual factor");
  safeRows++;
  if(i+1<ns.length){assert(ns[i]+rev(ns[i])===ns[i+1],"original clock");clocks++;}
 }
 // time4 +1 outer carry and exact reverse cancellation.
 let [A,B,V]=rows[4],c0=10n*B-V*P,c1=Y-B*P-10n*A;
 assert(c0>=Y&&c0<2n*Y&&c1>0n&&c1+1n<Y&&c1%10n===0n,"time4 spill");
 assert(rev(c1+1n,m)-rev(c1,m)===Y/10n,"mid low carry correction");
 // time5 97-borrow and +1 carry, all actual padded reversals.
 [A,B,V]=rows[5];
 c0=10n*B-V*P;c1=-B*P-10n*A-97n;
 let lo=c0+97n*Y,mid=c1-Y,hi=A*P+V+1n;
 assert(lo>=0n&&lo<Y&&mid>=0n&&mid<Y&&String(hi).length===m+1,"true contact blocks");
 assert(10n*ns[5]===hi*Y*Y+mid*Y+lo,"normalized contact equality");
 assert(rev(lo,m)===1980n*X*X-14410n*X-(12969n*W+31n)/100n,"low block reversal");
 assert(rev(mid,m)===32441n*X*X+19602n*X/10n+144n,"middle block reversal");
 assert(rev(hi,m+1)===1296900n*X*W+100000n*X*X-1441n*X/10n-198n,"high block reversal");
 cases++;
}
console.log(JSON.stringify({cases,clocks,safeRows,calendar:"FGGGFF"}));
