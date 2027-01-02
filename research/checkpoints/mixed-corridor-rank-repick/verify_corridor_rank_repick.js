// Exact independent decimal checker. Node >=18.
"use strict";
const check=(h,msg)=>{if(!h)throw Error(msg)};
const rev=n=>BigInt(n.toString().split("").reverse().join(""));
const step=n=>n+rev(n);
const asNum=(lo,mid,hi,d,a,n,s)=>{
  const pad=x=>String(x).padStart(s,"0");
  const text=(d?String(a):"")+hi.slice().reverse().map(pad).join("")+
    mid.slice().reverse().map(pad).join("").repeat(n)+lo.slice().reverse().map(pad).join("");
  return BigInt(text);
};
const rows=s=>{
  const X=10n**BigInt(s),J=X/10n;
  const M=X-1n;
  return [
    [[0n,M],[M,M,0n,M],[M,M],0,0],
    [[M,X-2n],[M,0n,0n,M],[M,0n],1,1],
    [[0n,X-11n],[M,10n,0n,X-11n],[M,M],2,10],
    [[X-99n,X-12n],[M,109n,0n,X-110n],[M,98n],2,11],
    [[X-88n,X-23n],[9n*J-1n,119n,J,X-120n],[M,87n],2,22],
    [[X-66n,X-45n],[8n*J-1n,228n,2n*J,X-229n],[M,65n],2,44],
    [[X-22n,X-89n],[6n*J-1n,446n,4n*J,X-447n],[M,21n],2,88],
    [[66n,X-176n],[2n*J-1n,882n,8n*J,X-883n],[M,X-67n],3,175]
  ];
};
let cases=0,clocks=0,columns=0;
const verify=(s,n,rank)=> {
 const X=10n**BigInt(s),R=rows(s);
 const path=R.map(r=>asNum(...r,n+n,s));
 const rootWidth=(8*n+4)*s;
 check(path.every((x,i)=>x.toString().length===rootWidth+R[i][3]),"width");
 for(let i=0;i<path.length;i++){
   check(path[i]!==rev(path[i]),"pal");
   if(i+1<path.length){check(step(path[i])===path[i+1],"exact");clocks++}
   columns+=path[i].toString().length
 }
 const z=path[7].toString().split("");
 for(let j=0;j<n;j++){
   const k=(4*j+3)*s,i=z.length-1-k;
   check(z[i]==="2"&&z[k]==="1","gauge digit");
   z[i]="3";z[k]="0";
 }
 const alias=BigInt(z.join(""));
 check(alias.toString().length===rootWidth+3,"alias width");
 check(alias!==rev(alias),"alias pal");
 const future=step(alias);
 check(future===step(path[7]),"same next");
 check(future!==rev(future),"common successor pal");
 check(future.toString()[0]==="8"&&future%10n===7n,"future guard");
 check(path[7]%(X*X-1n)===(X*X-1n-242n*(X-1n))%(X*X-1n),"residue");
 if(rank){
   check(99n*BigInt(n)===242n*(X-1n),"count");
   check(alias%(X*X-1n)===0n,"rank");
   console.log("full count",s,n,rootWidth,alias.toString().length,String(path[7]%(X*X-1n)),String(alias%(X*X-1n)));
 }
 cases++;clocks+=2;columns+=alias.toString().length+future.toString().length;
};
for(let s=3;s<=10;s++)for(let n=1;n<=8;n++)verify(s,n,false);
verify(3,2442,true);
console.log("PASS",cases,"cases",clocks,"clocks",columns,"literal digits");
