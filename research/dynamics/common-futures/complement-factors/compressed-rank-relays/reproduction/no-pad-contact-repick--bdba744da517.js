"use strict";
const x=n=>10n**BigInt(n),R=n=>BigInt([...String(n)].reverse().join(""));
const ck=(x,s)=>{if(!x)throw Error(s)};
let cases=0,distinct=0,cols=0;
function check(a,run,gap){
 let mask="";for(let i=0;i<run.length;i++){mask+="1".repeat(run[i]);if(i<gap.length)mask+="0".repeat(gap[i]);}
 const S=BigInt(mask),M=mask.length+1,H=x(M-1),Q=x(a),C=Q-1n,A=8n*(Q-1n)/9n,B=A+4n,D=C+B,T=10n*A+C-1n,Ca=Q+10n;
 const N=A*x(M)-B+9n*C*S,Na=Ca*9n*S+(T-Ca+1n)*H+Ca-D;
 ck(Na===N+11n*(9n*S-H+1n),"exact numeric repick");
 ck(String(N).length===M+a&&String(Na).length===M+a,"true widths");
 ck(N!==R(N)&&Na!==R(Na),"literal safety");
 ck(N+R(N)===Na+R(Na),"exact shared next");
 let l=String(N),r=String(Na);
 for(let i=0;i<l.length;i++)ck(+l[i]+ +l[l.length-1-i]===+r[i]+ +r[r.length-1-i],"same raw");
 ck(Ca%10n===0n,"amplitude zero");
 cases++;cols+=l.length;if(N!==Na)distinct++;
}
for(let a of [2,3,4,5,6,8,12])for(let extra of [0,3,10]){
 let h=a+3+extra,g=a+4+extra;
 check(a,[h],[]);check(a,[h,h],[g]);check(a,[h,h+2,h],[g,g]);check(a,[h,h+1,h+1,h],[g,g+3,g]);check(a,[h,h+1,h+4,h+1,h],[g,g+2,g+2,g]);
}
console.log("PASS cases="+cases+" distinct="+distinct+" mirrored_columns="+cols);
