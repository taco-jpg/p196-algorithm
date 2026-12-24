'use strict';
const fs=require('fs'),path=require('path'),assert=require('node:assert/strict');
const src=path.resolve(__dirname,'../4363-w20-t240'),paired=require(src+'/paired-search.js'),P=paired.build();
const support=require('./paired-support.js'),literal=JSON.parse(fs.readFileSync(__dirname+'/inputs/literals.json'));
const d=JSON.parse(fs.readFileSync(__dirname+'/inputs/current-profile-root.json'));
const rows=[53,49,205],checks=[];
for(const t of rows){
 const r=literal.odd.find(r=>r.t===t),row=support.makeRow(P,d,t,r.residue);
 const ps=r.table.map((values,index)=>({values,index})).filter(p=>p.values.every((x,j)=>d[P.X[t][j]]&(1<<x)));
 const ss=r.suffixes.map((values,index)=>({values,index})).filter(s=>s.values.every((x,j)=>d[P.X[t][19+j]]&(1<<x)));
 const start=Date.now(),fast=support.paired(row,ps,ss),fastMs=Date.now()-start;
 // Compare the entire cached union against literal full-branch DP.
 const accepted=row.layers.map(()=>new Set()),pairs=[];
 const directStart=Date.now();
 for(const p of ps)for(const s of ss){
   const a=support.literalBranch(row,p.values,s.values);
   if(a.viable)pairs.push([p.index,s.index]);
   a.physicalIndices.forEach((xs,j)=>xs.forEach(x=>accepted[j].add(x)));
 }
 const indices=accepted.map(s=>[...s].sort((a,b)=>a-b));
 assert.deepStrictEqual(fast.viablePairs,pairs);
 assert.deepStrictEqual(fast.physicalIndices,indices);
 checks.push({t,outerArity:r.arity,prefixes:ps.length,suffixes:ss.length,branches:ps.length*ss.length,viable:pairs.length,cachedMs:fastMs,literalMs:Date.now()-directStart,maskedPhysicalRows:row.layers.map(a=>a.length),status:'EXACT_CACHED_EQUALS_LITERAL_FULL_BRANCH_DP'});
 console.log(JSON.stringify(checks[checks.length-1]));
}
fs.writeFileSync(__dirname+'/support-check.json',JSON.stringify({status:'PASS',scope:'Three fixed current-root rows; no masks updated, no propagation/search',checks},null,2)+'\n');
