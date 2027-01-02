"use strict";const assert=require("node:assert/strict");
const Q=10000n,rev=n=>BigInt([...String(n)].reverse().join("")),rv=s=>[...s].reverse().join(""),ten=k=>10n**BigInt(k),abs=x=>x<0n?-x:x;
const rows=[["649098","0198",0,"9945"],["11990","8712",0,"880891"],["31799","6930",0,"690802"],["52609","2970",0,"390515"],["1041186","0495",-1,"049681140"],["1453055","4554",-1,"456492541"],["2906002","0000",-1,"001996082"],["5712993","0000",-1,"004002174"],["10424997","0000",-1,"007994349"],["104774967","0000",-1,"087936750"],["162414747","0000",-1,"857414151"],["313829505","0000",-2,"0001604828412"],["5286579111","0000",-2,"002110756725"],["10563149223","0000",-2,"003230513550"]];
function pair([p,b,o,s]){return [((Q-1n)*BigInt(p)+BigInt(b))*Q**BigInt(o+2)*ten(s.length),(Q-1n)*BigInt(s)-BigInt(b)*ten(s.length)]}
const value=(row,j)=>BigInt(row[0]+row[1].repeat(j+row[2])+row[3]);
for(let t=0;t<rows.length;t++){
 const row=rows[t],a=pair(row),b=pair([rv(row[3]),rv(row[1]),row[2],rv(row[0])]);
 let d=a[0]-b[0],e=a[1]-b[1];
 assert(d===0n?e!==0n:abs(d)*Q*Q>abs(e));
 if(t+1<rows.length)assert.deepEqual(pair(rows[t+1]),[a[0]+b[0],a[1]+b[1]]);
}
let masks=0,safe=0,clocks=0;
for(const runs of [[2],[3],[8],[2,2],[2,4,2],[4,2,5,2,4],[6,7,3,7,6],[2,8,4,4,8,2]])for(const u of [1,2,5]){
 let bits=[];runs.forEach((l,i)=>{bits.push(...Array(l).fill(1));if(i+1<runs.length)bits.push(...Array(u).fill(0))});
 assert.equal(bits.join(),bits.slice().reverse().join());
 let B=0n,C=0n;for(let i=0;i<bits.length;i++){B+=BigInt(bits[i])*Q**BigInt(i);if(bits[i]&&bits[i+1])C+=Q**BigInt(i)}
 let n=1089n*B;for(let m of [10890n*B,20691n*B,40293n*B,79497n*B,158994n*B-108900n*C,658845n*B-98118900n*C]){
 assert.notEqual(n,rev(n));assert.equal(n+rev(n),m);n=m;clocks++;safe++}
 assert.notEqual(n,rev(n));safe++;
 const words=runs.map(l=>"649098"+"0198".repeat(l-2)+"9945");
 // Each block gained two digits; a gap of u base-Q blocks loses two zeros.
 assert.equal(String(n),words.join("0".repeat(4*u-2)));
 masks++;
}
let events=0;
for(let j of [4,5,7,17,30,100]){
 for(let t=0;t<rows.length;t++){let n=value(rows[t],j);assert.notEqual(n,rev(n));if(t+1<rows.length)assert.equal(n+rev(n),value(rows[t+1],j))}
 const target=value(rows[0],j+1),W=String(target).length;
 for(let t=0;t<rows.length;t++){let n=value(rows[t],j);if(String(n).length===W)assert.notEqual(Number(String(n)[0])+Number(String(n).slice(-1)),11);}
 let n=value(rows[13],j);assert.equal(String(n).length,W+1);assert.equal(String(n+rev(n)).slice(0,5),"16094");assert.equal(String(target+rev(target)).slice(0,5),"11990");events++;
}
console.log(JSON.stringify({masks,clocks,safe,symbolicRows:rows.length,events,status:"PASS"}));