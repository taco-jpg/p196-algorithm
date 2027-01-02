
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const pow=k=>10n**BigInt(k), rev=n=>BigInt([...String(n)].reverse().join(""));
const N=(a,b,v,Q,Y)=>(10n*a*Q+v)*Y*Y/10n-(b*Q+a)*Y+b-v*Q;
let first=0, separated=0, outer=0, clocks=0,safeRows=0;
for(let kind of ["first","separated","outer"]){
 for(let k of (kind==="first"?[3,4,5,8,15,30,60]:kind==="separated"?[6,7,8,15,30]:[8,9,12,20,40]))for(let x of [1n,4n,8n]){
 let X=pow(k),R=(X-1n)/9n,Q=100n*X,P=10n*Q,Y=kind==="outer"?100000n*X*X:pow(4*k+30);
 let rows=[[x*R,(9n-x)*R,-5n*R],[9n*R,-X/10n-1n,45n*R],
 [2n*X-2n,9n*X/10n-2n,-(X-1n)],[11n*X-22n,-11n*X/10n-11n,99n*(X-1n)],
 [110n*X-132n,869n*X/10n-110n,-11n*(X-1n)],
 [209n*X-1452n,-1441n*X/10n-209n,9889n*(X-1n)]];
 let nums=rows.map(row=>N(...row,Q,Y));
 if(kind!=="first"){
   let f=N(407n*X-2893n,7018n*X/10n-407n,8778n*(X-1n),Q,Y)-990n*X;
   if(kind==="outer")f+=99n*Y*Y/100n;
   nums.push(f);
 }
 let m=String(Y).length-1,r=String(P).length-1,widths=[k,k,k+1,k+2,k+3,k+3,k+3];
 for(let i=0;i<nums.length;i++){
  const n=nums[i];
  assert(String(n).length===2*m+r+widths[i]-1,"true width");
  assert(n!==rev(n),"safe");safeRows++;
  if(i+1<nums.length){assert(n+rev(n)===nums[i+1],"literal contact");clocks++;}
 }
 let [a,b,v]=rows[4],d=k+3;
 const R_d=n=>rev(n)*pow(d-String(n).length);
 assert(R_d(b+1n)-R_d(b)===Q,"middle correction");
 assert(pow(d)-R_d(a-Q-1n)-(pow(d)-R_d(a-1n))===1n,"constant correction");
 assert(10n*a>P &&10n*b<P&&(-v)<P,"single contact");
 assert(rows[5][1]<0n &&10n*(-rows[5][1])>P&&rows[5][2]>P,"mixed next overlap");
 if(kind==="outer"){
  let Rrank=Q*Y;
  assert(Y===P*Q&&nums.every(n=>n%(Rrank-1n)===0n),"retained factor");
  assert(nums[6]===N(407n*X-2893n,-2882n*X/10n-407n,8778n*(X-1n),Q,Y),"exact mixed equivalent");
  let U=40700000n*X**3n-288422200n*X*X-8775118n*X/10n+407n;
  assert(nums[6]===(Rrank-1n)*U,"quotient polynomial");
  let [A,B,V]=rows[5], c0=10n*B-V*P, c1=-B*P-10n*A-99n, c2=A*P+V+1n;
  assert(c0+99n*Y>=0n&&c0+99n*Y<Y&&c1-Y>=0n&&c1-Y<Y,"99-borrow/+1 carry");
  assert(10n*nums[5]===c2*Y*Y+(c1-Y)*Y+(c0+99n*Y),"exact normalized outer blocks");
  outer++;
 }else if(kind==="first")first++;else separated++;
 }
}
console.log(JSON.stringify({first,separated,outer,clocks,safeRows,calendar:"FGGGFF"}));
