// Checks the 107 explicitly recorded new parametric formula assignments only.
// Usage: node FORMULA_CHECKER.js SCALAR_FORMULA_DIAGNOSTIC.json
// This is not Lean verification or a trajectory enumeration.
import fs from "node:fs";
const lr=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function norm(q,c){const a=[];for(const x of q){a.push((x+c)%10);c=Math.floor((x+c)/10);}return[a,c];}
function leftLow(t,j){const r=lr[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,j%20),c)[1];}
function leftHigh(t,j){const r=lr[t%8],c=norm([...r].reverse().concat([...r].reverse()),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function raw(t,q,c){const cut=Math.floor((t+3)/4),lo=norm(q,leftLow(t,cut))[0],hi=norm([...q].reverse(),c)[0].reverse();return q.map((_,i)=>lo[i]+(t%2?hi[i]:i===0?(lr[t%8][(cut+19)%20]+leftHigh(t,cut+20))%10:hi[i-1]));}
const report=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
let count=0;
for(const r of report.formula_records){
  const t=Number(r.lemma.match(/^phase(\d+)_/)[1]);
  let actual=raw(t,r.source,r.inward);
  if([24,28,32].includes(t))actual=actual.slice(1);
  if(t===26)actual=actual.slice(0,9);
  if(JSON.stringify(actual)!==JSON.stringify(r.expected)||JSON.stringify(actual)!==JSON.stringify(r.actual))throw Error(r.lemma);
  count++;
}
for(const r of report.selection_records){
  const w=(7+2*r.f+r.g)%10+(7+Math.floor((7+2*r.f+r.g+r.h)/10))%10;
  if(w!==r.w||!(Math.floor((w+r.j)/10)!==0||(r.f===1&&r.g===1&&w===8)))throw Error("selection");
  count++;
}
for(const r of report.zero_records){
  if((4*r.k+2*r.c+r.e===0)!==(r.k===0&&r.c===0&&r.e===0))throw Error("zero");
  count++;
}
if(count!==107)throw Error("count");
process.stdout.write(JSON.stringify({status:"FORMULA_DIAGNOSTIC_ONLY_NOT_LEAN",assignments:count,all_pass:true,trajectory_enumeration:false})+"\n");
