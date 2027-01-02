"use strict";const assert=require("node:assert/strict");const rv=n=>BigInt([...String(n)].reverse().join(""));
let terminal55=0,birth=0,contact=0,flush=0,isolated=0,actual=0,safe=0;
for(const runs of [[1],[2],[3],[1,4,1],[2,3,2],[3,3],[3,5,3],[4,4],[4,6,4],[6,5,8,5,6]]){
 for(const g of [1,2,4]){
  const B=BigInt(runs.map(l=>"1".repeat(l)).join("0".repeat(g)));
  let z=55n*B;z+=rv(z);z+=rv(z);assert.equal(z,rv(z));terminal55++;
  if(runs.some(l=>l<3))continue;
  const C=BigInt(runs.map(l=>"12"+"3".repeat(l-1)).join("0".repeat(g-1)));
  const S=BigInt(runs.map(l=>"45"+"6".repeat(l-3)+"54").join("0".repeat(g-1)));
  const P=BigInt(runs.map(l=>"90"+"3".repeat(l-3)+"09").join("0".repeat(g-1)));
  let n=66n*B;
  for(const y of [11n*C,11n*S,11n*P]){assert.notEqual(n,rv(n));assert.equal(n+rv(n),y);n=y;actual++;safe++;}
  birth++;
  if(g!==1||runs.length===1){assert.equal(n,rv(n));isolated++;continue;}
  assert.notEqual(n,rv(n));safe++;
  const A=BigInt(runs.map((l,i)=>(i===0?"180":"81")+"6".repeat(l-3)+"18").join(""));
  assert.equal(n+rv(n),11n*A);n=11n*A;assert.notEqual(n,rv(n));actual++;safe++;contact++;
  if(runs.some(l=>l<4))continue;
  const A3=BigInt(runs.map((l,i)=>i===0?"996"+"3".repeat(l-4)+"797":i===runs.length-1?"07"+"3".repeat(l-4)+"699":"07"+"3".repeat(l-4)+"797").join(""));
  assert.equal(n+rv(n),11n*A3);n=11n*A3;assert.notEqual(n,rv(n));actual++;safe++;flush++;
 }
}
console.log(JSON.stringify({terminal55,birth,contact,nearPal:flush,isolated,actual,safe,status:"PASS"}));