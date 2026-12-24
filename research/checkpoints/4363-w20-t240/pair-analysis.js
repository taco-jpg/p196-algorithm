#!/usr/bin/env node
'use strict';
// Read-only comparison of a pending pair-domain certificate with the exact
// original W23 root. This never mutates or resumes the live search frontier.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const {capCSP}=require('./csp.js');
const {prepareJoined,propagateJoined}=require('./row-support.js');
function adjacentSourcePairs(P,d,map,index){
 const table=P.stripTables[map.even?1:0],n=P.K,states=map.even?40:4;
 const active=map.cells.map(ids=>table.filter(r=>ids.every((v,k)=>d[v]&(1<<r.values[k]))));
 const forward=Array.from({length:n+1},()=>new Uint8Array(states)),backward=Array.from({length:n+1},()=>new Uint8Array(states));
 forward[0].fill(1);backward[n].fill(1);
 for(let i=0;i<n;i++)for(const r of active[i])if(forward[i][r.left])forward[i+1][r.right]=1;
 for(let i=n-1;i>=0;i--)for(const r of active[i])if(backward[i+1][r.right])backward[i][r.left]=1;
 const next=Array.from({length:states},()=>[]);
 for(const s of active[index+1])if(backward[index+2][s.right])next[s.left].push(s);
 const pairs=new Set();
 for(const r of active[index])if(forward[index][r.left])for(const s of next[r.right])pairs.add(19*r.values[0]+s.values[0]);
 return [...pairs].sort((a,b)=>a-b);
}
const graphPath=process.argv[2];
if(!graphPath)throw Error('Supply graph-result.json from root commit139a0b896e467eb9cf0a05b67270ee58ac141cc4');
const bytes=fs.readFileSync(graphPath);
const blob=crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+bytes.length+'\0'),bytes])).digest('hex');
if(blob!=='f95742be962ab0f2faf0f26c4cefa0de25c38d5e')throw Error('Graph source pin mismatch');
const graph=JSON.parse(bytes);
const fixture=JSON.parse(fs.readFileSync(path.resolve(__dirname,'../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'),'utf8'));
const cursor=JSON.parse(fs.readFileSync(path.join(__dirname,'joined-frontier.json'),'utf8'));
const P=prepareJoined(capCSP(23,fixture)),d=cursor.rootDomains.slice();
const targets=graph.cyclicDomains.map(row=>new Set(row.pairs.map(([z,x])=>19*z+x)));
const rows=[];
for(let t=0;t<240;t++){
 const pairs=adjacentSourcePairs(P,d,P.stripMaps[t],20),kept=pairs.filter(x=>targets[t%12].has(x)),lost=pairs.filter(x=>!targets[t%12].has(x));
 rows.push({t,oldPairCount:pairs.length,keptPairCount:kept.length,lostPairs:lost.map(v=>[Math.floor(v/19),v%19]),keptPairs:kept.map(v=>[Math.floor(v/19),v%19]),oldZMask:d[P.X[t][20]],newZMask:kept.reduce((a,x)=>a|(1<<Math.floor(x/19)),0),oldXMask:d[P.X[t][21]],newXMask:kept.reduce((a,x)=>a|(1<<(x%19)),0)});
}
const summary={classification:'COMPUTED_ONLY: pending pair certificate; no producer mutation',oldPairs:rows.reduce((a,r)=>a+r.oldPairCount,0),retainedPairs:rows.reduce((a,r)=>a+r.keptPairCount,0),rowsWithPairCut:rows.filter(r=>r.lostPairs.length).length,rowsWithZCut:rows.filter(r=>r.oldZMask!==r.newZMask).length,rowsWithXCut:rows.filter(r=>r.oldXMask!==r.newXMask).length};
fs.writeFileSync(path.join(__dirname,'pair-comparison.json'),JSON.stringify({summary,rows})+'\n');
for(let t=0;t<240;t++){
 const id=P.constraints.length,vars=[P.X[t][20],P.X[t][21]];
 P.constraints.push({vars,table:graph.cyclicDomains[t%12].pairs,label:'PENDING_third_pair_'+t});
 for(const v of vars)P.inc[v].push(id);
}
const result=propagateJoined(P,d);
const count=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
const propagated={classification:'DISPOSABLE DIAGNOSTIC, not a live cursor',result,freeVariables:d.filter(x=>count(x)>1).length,totalValues:d.reduce((a,x)=>a+count(x),0)};
fs.writeFileSync(path.join(__dirname,'pair-propagation.json'),JSON.stringify({summary:propagated,domains:d})+'\n');
console.log(JSON.stringify({summary,propagated}));
