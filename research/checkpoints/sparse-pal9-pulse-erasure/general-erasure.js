
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const pow=k=>10n**BigInt(k),rev=n=>BigInt([...String(n)].reverse().join(""));
let cases=0,clocks=0,safeRows=0,palRoles=0;
function check(k,x,W) {
 const D=pow(k),Rk=(D-1n)/9n,Q=pow(2*k-1),P=10n*Q,Y=10n*Q*Q,R=Q*Y;
 const a=x*Rk,b=(9n-x)*Rk+D/10n;
 let caps=[[a,b],[D,-1n],[11n*D,0n],[11n*D,-99n],[22n*D,-88n]],vs=[-5n*W,45n*W,-495n*W,5445n*W,0n];
 const N=(a,b,v)=>(R-1n)*(a*Y-b+v*Q);
 let ns=caps.map(([a,b],i)=>N(a,b,vs[i])),ms=caps.map(([a,b])=>N(a,b,0n));
 let widths=[0,1,2,2,2];
 for(let i=0;i<5;i++){
  assert(String(ns[i]).length===11*k-3+widths[i]&&String(ms[i]).length===11*k-3+widths[i],"true widths");
  assert(ns[i]!==rev(ns[i])&&ms[i]!==rev(ms[i]),"all safe");
  assert(ns[i]%(R-1n)===0n&&ms[i]%(R-1n)===0n,"retained factor");
  if(i<4){assert(ns[i]+rev(ns[i])===ns[i+1]&&ms[i]+rev(ms[i])===ms[i+1],"actual clocks");clocks+=2;}
  safeRows+=2;
 }
 assert(ns[4]===ms[4],"erasure collision");
 return {ns,ms,D,Q,P,Y,R};
}
for(let k of [5,6,9,12,20,31,60])for(let x of [1n,4n,8n])for(let pat of [0,1,2]){
 let ds=Array(k).fill("0");ds[0]=ds[k-1]="1";
 if(pat>=1&&k>=9&&k%2===1)ds[(k-1)/2]="1";
 if(pat>=2&&k>=13)ds[4]=ds[k-5]="1";
 let ps=ds.map((z,i)=>z==="1"?i:-1).filter(i=>i>=0);if(ps.some((z,i)=>i&&z-ps[i-1]<4))continue;
 check(k,x,BigInt(ds.join("")));cases++;
}
for(let k of [11,20,29,38,47,83])for(let x of [1n,4n,8n]){
 let s=(5*k-1)/9,ii=(k-1-s)/2;
 assert(Number.isInteger(s)&&Number.isInteger(ii)&&s>=4&&ii>=0,"selector parameters");
 let W=pow(ii)+pow(ii+s),z=check(k,x,W),H=6*k-2,M=5*k-1,L=H+M;
 let dig=Array(H+8*s).fill(0);
 for(let j=0;j<9;j++)for(let i=0;i<H;i++)dig[j*s+i]+=j%2?-9:9;
 let p=4*s-1;dig[p]+=5;dig[p+1]-=5;dig[H+p]-=5;dig[H+p+1]+=5;
 assert(dig.every(x=>x>=0&&x<=9)&&dig[0]===9&&dig.at(-1)===9,"literal palindrome digits");
 assert(dig.every((x,i)=>x===dig[dig.length-1-i]),"palindromic quotient");
 let Ppal=BigInt(dig.slice().reverse().join("")),nPal=pow(s)*Ppal;
 assert(String(nPal).length===L&&nPal!==rev(nPal),"actual Pal9 source width");
 assert(nPal+rev(nPal)===z.ns[1],"same literal first future");
 palRoles++;cases++;clocks++;safeRows++;
}
console.log(JSON.stringify({cases,palRoles,clocks,safeRows,calendar:"GGFF"}));
