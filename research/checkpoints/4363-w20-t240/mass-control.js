#!/usr/bin/env node
'use strict';
const fs=require('fs');
const {relation}=require('./row-support.js');
const {pruneMassStrip}=require('./mass-support.js');
const bits=(m,n)=>Array.from({length:n},(_,i)=>i).filter(i=>m&(1<<i));
let seed=436309;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
let cases=0,positive=0,negative=0,totalModels=0;
const tables=[relation(false),relation(true)];
for(let test=0;test<64;test++){
 const n=1+test%3,even=!!(test%2),d=[],make=m=>{d.push(m);return d.length-1;};
 const X=Array.from({length:n},()=>make(0)),C=Array.from({length:n+1},()=>make(3)),H=Array.from({length:n+1},()=>make(3));
 const U=Array.from({length:n},()=>make(1023)),V=Array.from({length:n},()=>make(1023)),Z=Array.from({length:n},()=>make(524287)),pad=make(1023);
 for(const v of X)d[v]=[rand(19),rand(19),rand(19)].reduce((m,x)=>m|1<<x,0);
 for(const v of [...U,...V])if(rand(3)===0)d[v]=[rand(10),rand(10),rand(10)].reduce((m,x)=>m|1<<x,0);
 for(const v of Z)if(rand(3)===0)d[v]=[rand(19),rand(19),rand(19)].reduce((m,x)=>m|1<<x,0);
 if(rand(2))d[C[0]]=1<<rand(2);if(rand(2))d[H[n]]=1<<rand(2);
 if(even&&rand(2))d[pad]=(1<<rand(10))|(1<<rand(10));
 const cells=Array.from({length:n},(_,i)=>[X[i],C[i],U[i],C[i+1],H[i+1],V[i],H[i],...(even?[i?V[i-1]:pad]:[]),Z[i]]);
 const used=[...new Set(cells.flat())],expected=Array.from({length:9},()=>d.map(()=>0)),models=Array(9).fill(0);
 function evaluate(q){for(const l0 of bits(d[C[0]],2))for(const hn of bits(d[H[n]],2))for(const p0 of(even?bits(d[pad],10):[0])){
  const a=Array(d.length).fill(0);q.forEach((x,i)=>a[X[i]]=x);a[C[0]]=l0;a[H[n]]=hn;a[pad]=p0;
  for(let i=0;i<n;i++){const s=q[i]+a[C[i]];a[U[i]]=s%10;a[C[i+1]]=Math.floor(s/10);}
  for(let i=n-1;i>=0;i--){const s=q[i]+a[H[i+1]];a[V[i]]=s%10;a[H[i]]=Math.floor(s/10);}
  for(let i=0;i<n;i++)a[Z[i]]=a[U[i]]+(even?(i?a[V[i-1]]:p0):a[V[i]]);
  const residue=q.reduce((s,x)=>s+x,0)%9;
  if(used.every(v=>d[v]&(1<<a[v]))){models[residue]++;for(const v of used)expected[residue][v]|=1<<a[v];}
 }}
 function enumerate(q){if(q.length===n)return evaluate(q);for(const x of bits(d[X[q.length]],19))enumerate(q.concat([x]));}
 enumerate([]);
 for(let r=0;r<9;r++){
  const actual=d.slice(),ok=pruneMassStrip({K:n,stripTables:tables},actual,{even,cells},r,(v,x)=>actual[v]=x);
  if(ok!==(models[r]>0))throw Error('control status '+test+'/'+r);
  if(ok){for(const v of used)if(actual[v]!==expected[r][v])throw Error('control support '+test+'/'+r+'/'+v);positive++;}else negative++;
  cases++;totalModels+=models[r];
 }
}
const result={status:'PASS',cases,positive,negative,totalModels,oracle:'independent complete source normalization, actual inlet enumeration, and source-sum residue'};
fs.writeFileSync(__dirname+'/mass-controls.json',JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify(result));

