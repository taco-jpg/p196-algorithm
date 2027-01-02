"use strict";const assert=require("node:assert/strict");
const rows=[["649098","0198",0,"9945"],["11990","8712",0,"880891"],["31799","6930",0,"690802"],["52609","2970",0,"390515"],["1041186","0495",-1,"049681140"],["1453055","4554",-1,"456492541"],["2906002","0000",-1,"001996082"],["5712993","0000",-1,"004002174"],["10424997","0000",-1,"007994349"],["104774967","0000",-1,"087936750"]];
const rev=n=>BigInt([...String(n)].reverse().join(""));
function K(l,t){const [p,b,o,s]=rows[t];return BigInt(p+b.repeat(l-2+o)+s)}
let cases=0,clocks=0,safe=0;
for(const runs of [[6,6],[6,8,6],[7,9,6,9,7],[9,12,12,9]]){
 assert.equal(runs.join(),runs.slice().reverse().join());
 let ps=[0];for(let i=0;i<runs.length-1;i++)ps.push(ps.at(-1)+4*runs[i]+4);
 let n=runs.reduce((s,l,i)=>s+K(l,0)*10n**BigInt(ps[i]),0n);
 for(let t=0;t<=8;t++){assert.equal(n,runs.reduce((s,l,i)=>s+K(l,t)*10n**BigInt(ps[i]),0n));assert.notEqual(n,rev(n));n+=rev(n);clocks++;safe++;}
 const y=runs.reduce((s,l,i)=>s+K(l,9)*10n**BigInt(ps[i])-(i+1<runs.length?99n*10n**BigInt(ps[i+1]-1):0n),0n);
 assert.equal(n,y);assert.notEqual(n,rev(n));safe++;cases++;
}
console.log(JSON.stringify({cases,clocks,safe,status:"PASS"}));