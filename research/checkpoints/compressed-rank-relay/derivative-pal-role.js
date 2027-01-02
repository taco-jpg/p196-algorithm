"use strict";
const X=n=>10n**BigInt(n),rev=n=>BigInt([...String(n)].reverse().join("")),f=n=>n+rev(n);
const ck=(x,s)=>{if(!x)throw Error(s)};
let cases=0,columns=0;
for(let j of [6,7,8,12,20,40])for(let h of [8,10,12,20,42]){
 const a=j-5,t=(h-8)/2,m=2*j+h+1,S=X(j)*(X(h)-1n)/9n;
 const n=1727n*X(m)-5291n*X(m-j)+1391841n*S/10n+176n*X(j-1)-374n;
 const H7="7269"+"9".repeat(a)+"6255489"+"9".repeat(t),P7=BigInt(H7+[...H7].reverse().join(""));
 const H5="5982"+"9".repeat(a)+"2861067"+"9".repeat(t),P5=BigInt(H5+"9"+[...H5].reverse().join(""));
 let n8=f(n),n9=f(n8);
 ck(n!==rev(n)&&n8!==rev(n8)&&n9!==rev(n9),"original safety");
 ck(f(10n*P7)===n8&&n8===11n*P7,"Pal7 common next");
 ck(n8===BigInt("7996"+"9".repeat(a)+"5881038"+"9".repeat(2*t+1)+"8300796"+"9".repeat(a)+"5897"),"W8 exact");
 ck(n9===BigInt("15982"+"9".repeat(a)+"2851077"+"9".repeat(2*t+1)+"6602682"+"9".repeat(a)+"2894"),"W9 exact");
 ck(f(n9)===11n*P5&&f(10n*P5)===f(n9),"Pal5 common next");
 ck(10n*P7!==rev(10n*P7)&&10n*P5!==rev(10n*P5),"alias safety");
 ck(String(n8).length===String(n).length&&String(n9).length===String(n).length+1&&String(10n*P5).length===String(n9).length,"true width");
 cases++;columns+=String(n).length+String(n8).length;
}
console.log("PASS cases="+cases+" columns="+columns);