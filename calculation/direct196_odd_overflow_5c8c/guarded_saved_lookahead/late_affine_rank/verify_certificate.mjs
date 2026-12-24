#!/usr/bin/env node
import { readFileSync } from "node:fs";

function verifyRankCertificate(c){
 const fail=s=>{throw Error(s)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const g=c.growth,initial=g.map(x=>[0,x,x?1:0]),balance=Array(30).fill(0n);
 let columns=0,transitions=0,weightSum=0n;
 for(let j=0;j<c.support.length;j++){
  const r=c.support[j],seed=c.seed_paths[r.seed_index],path=seed.path.concat(r.continuation);
  if(!eq(path[0].source,initial)||path[0].route_source!==1)fail("initial");
  let mask=0;
  for(let k=0;k<path.length;k++){
   const e=path[k];
   if(e.column!==k||k&&!eq(path[k-1].target,e.source))fail("spliced path");
   for(let i=0;i<10;i++){
    const [lo,hi,de]=e.source[i],[nl,nh,nd]=e.target[i],x=e.coefficients[i],y=e.coefficients[i+1];
    if(!Number.isInteger(x)||x<0||x>18||!Number.isInteger(nh)||nh<0||nh>1||Math.floor((x+nh)/10)!==hi||nl!==Math.floor((x+lo)/10)||nd!==(g[i]?(x+nh)%10:0)||y!==(x+lo)%10+(g[i]?de:(x+nh)%10))fail("original transition");
    if(k===0&&x===0)fail("positive first column");transitions++;
   }
   if(![0,11].includes(e.coefficients[10]))fail("binary output");
   for(let i=0;i<11;i++)if(k<c.fixed_prefixes[i].length&&e.coefficients[i]!==c.fixed_prefixes[i][k])fail("fixed prefix");
   const moves=[];if([1,3].includes(e.route_source)&&e.coefficients[5]===9)moves.push(e.route_source);
   if(e.coefficients[5]===([1,2].includes(e.route_source)?14:4))moves.push((e.route_source+1)%4);
   if(2<=k&&k<c.case.m+3?!moves.includes(e.route_target):e.route_source!==e.route_target)fail("Route");
   mask|=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
   if(k===r.source_depth&&r.source_mask!==7)fail("source mask field");
   if(k===r.source_depth-1&&mask!==7)fail("source mask provenance");columns++;
  }
  if(path.length!==r.target_depth||r.source_depth<23||r.target_depth!==r.source_depth+1||mask!==7)fail("late domain");
  if(!eq(path.at(-1).source,r.source)||!eq(path.at(-1).target,r.target)||!eq(path.at(-1).coefficients,r.coefficients))fail("certificate edge");
  const delta=r.source.flat().map((x,i)=>x-r.target.flat()[i]);
  if(!eq(delta,r.delta)||delta.length!==30)fail("delta");
  const w=BigInt(r.weight);if(w<=0n||r.weight!==c.weights[j])fail("weight");
  weightSum+=w;delta.forEach((x,i)=>balance[i]+=w*BigInt(x));
 }
 if(balance.some(x=>x!==0n)||weightSum.toString()!==c.weight_sum)fail("weighted balance");
 return {status:"PASS_EXACT_ARITHMETIC_AND_SAVED_PATH_EQUATIONS",support:c.support.length,columns,original_transition_equations:transitions,coordinate_balances:balance.map(String),weight_sum:weightSum.toString(),new_outgoing_queries:0,lean:false,actual196_or_physical_completion_claim:false};
}

const filename=process.argv[2]??new URL("./certificate.json",import.meta.url);
const certificate=JSON.parse(readFileSync(filename,"utf8"));
console.log(JSON.stringify(verifyRankCertificate(certificate),null,2));
