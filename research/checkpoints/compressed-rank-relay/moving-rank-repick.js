// Moving-a exact finite safe-component repicks. Original decimal reversal only.
"use strict";
const assert = require("node:assert/strict");
const pow = k=>10n**BigInt(k);
const rev = (n,k=String(n).length)=>BigInt(String(n).padStart(k,"0").split("").reverse().join(""));
const f=n=>n+rev(n);
const rows=[ [99n,0n,110n], [99n,99n,10010n], [198n,198n,20009n],
  [1089n,1089n,219989n], [10890n,10890n,1320869n],
  [20691n,20691n,14518559n], [40293n,40293n,28937018n] ];
const qs=[[10800n,19890n,11320870n],[20600n,39691n,24518560n]];
function val(row,a,b){
  const [A,B,C]=row,X=pow(a-2),R=pow(b),H=pow(2*a+b-1);
  return A*H+B+C*X*(R-1n);
}
function reverseLaw(row,a,b){
 const [A,B,C]=row,s=String(A).length,c=String(C-1n).length;
 const X=pow(a-2),R=pow(b),H=pow(2*a+b-1);
 assert(C>0n&&C<R&&C-1n<pow(a+1)&&B<X&&B<pow(s)&&c<=s+3);
 const phi=pow(c)-rev(C-1n,c);
 return rev(B,s)*H+rev(A,s)+pow(s+3-c)*phi*X*(R-1n);
}
let cases=0,safe=0,edges=0;
function test(a,b){
 const ns=rows.map(r=>val(r,a,b)), qq=qs.map(r=>val(r,a,b));
 for(const row of [...rows,...qs]){
   const n=val(row,a,b);
   assert.equal(rev(n),reverseLaw(row,a,b));
   assert.notEqual(n,rev(n));safe++;
   assert.equal(String(n).length,2*a+b-1+String(row[0]).length);
 }
 for(let i=0;i<ns.length-1;i++){assert.equal(f(ns[i]),ns[i+1]);edges++;}
 assert.equal(f(qq[0]),ns[5]);assert.equal(f(qq[1]),ns[6]);edges+=2;
 assert.equal(qq[0],val([108n,19890n,1132087n],a+1,b));
 assert.equal(qq[1],val([206n,39691n,2451856n],a+1,b));
 assert.equal(String(qq[0]).length,String(ns[0]).length+3);
 assert.equal(String(qq[1]).length,String(ns[0]).length+3);
 cases++;
}
for(let a=8;a<=16;a++)for(let b=8;b<=16;b++)test(a,b);
for(let i=0;i<100;i++)test(8+i%37,8+(i*73)%79);
console.log(JSON.stringify({cases,safe,edges,status:"PASS",scope:"finite moving-a repicks only"}));
