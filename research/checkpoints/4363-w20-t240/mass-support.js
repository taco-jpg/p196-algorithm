#!/usr/bin/env node
'use strict';
// Disposable coherent mod9 diagnostic. Never writes the live cursor.
const {capCSP}=require('./csp.js');
const base=require('./row-support.js');
const bits=(m,n)=>Array.from({length:n},(_,i)=>i).filter(i=>m&(1<<i));
const count=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
const mod9=x=>(x%9+9)%9;
const rotate=(m,q)=>{q=mod9(q);return ((m<<q)|(m>>(9-q)))&511;};
const reverseMask=Array.from({length:512},(_,m)=>bits(m,9).reduce((a,q)=>a|1<<mod9(-q),0));
function tracks(P){
 const credit=[],debit=[];
 for(let t=0;t<P.T;t++){
  const i=P.cuts[t]%20,g=1-t%2,a=P.masks[t],d=P.right.dl[t][0];
  debit.push(P.left.high[t][i]+g*d+a*P.left.rows[(t+1)%P.T][i]);
  credit.push(P.left.low[t][i]+g*P.left.dh[t][(i+19)%20]+2*a*d);
 }
 const traces=Array.from({length:9},(_,r)=>{const v=[r];for(let t=0;t<P.T;t++)v.push(mod9(2*v[t]+credit[t]-debit[t]));return v;});
 if(traces.some((v,r)=>v[P.T]!==r))throw Error('Nonclosed mass track');
 return{credit,debit,traces};
}
function pruneMassStrip(P,d,map,want,update){
 const table=P.stripTables[map.even?1:0],n=P.K,states=map.even?40:4;
 const active=map.cells.map(ids=>table.filter(r=>ids.every((v,k)=>(d[v]&(1<<r.values[k]))!==0)));
 const f=Array.from({length:n+1},()=>new Uint16Array(states)),b=Array.from({length:n+1},()=>new Uint16Array(states));
 f[0].fill(1);b[n].fill(1);
 for(let i=0;i<n;i++)for(const r of active[i])f[i+1][r.right]|=rotate(f[i][r.left],r.values[0]);
 if(!f[n].some(m=>m&(1<<want)))return false;
 for(let i=n-1;i>=0;i--)for(const r of active[i])b[i][r.left]|=rotate(b[i+1][r.right],r.values[0]);
 for(let i=0;i<n;i++){
  const ids=map.cells[i],sup=ids.map(()=>0);
  for(const r of active[i])if(f[i][r.left]&rotate(reverseMask[b[i+1][r.right]],want-r.values[0]))
   for(let k=0;k<ids.length;k++)sup[k]|=1<<r.values[k];
  for(let k=0;k<ids.length;k++){const v=ids[k],next=d[v]&sup[k];if(!next)return false;if(next!==d[v])update(v,next);}
 }
 return true;
}
function settleTrack(P,d,trace,maxRounds=100){
 let updates=0,rows=0,events=0;
 for(let round=0;round<maxRounds;round++){
  const old=base.propagateJoined(P,d);events+=old.events;
  if(old.status!=='consistent')return{status:old.status,rounds:round+1,updates,rows,events};
  let changed=0;
  for(const map of P.stripMaps){rows++;
   if(!pruneMassStrip(P,d,map,trace[map.t],(v,x)=>{d[v]=x;changed++;updates++;}))
    return{status:'contradiction',phase:map.t,rounds:round+1,updates,rows,events};
  }
  if(!changed)return{status:'consistent',rounds:round+1,updates,rows,events};
 }
 return{status:'budget',updates,rows,events};
}
function benchmark(P,domains,label,ts){
 const results=[],union=domains.map(()=>0),before=domains.reduce((s,d)=>s+count(d),0);let accepted=0;
 for(let r=0;r<9;r++){
  const d=domains.slice(),start=Date.now(),out=settleTrack(P,d,ts.traces[r]);
  if(out.status==='budget')throw Error('Incomplete diagnostic');
  const after=d.reduce((s,x)=>s+count(x),0);
  if(out.status==='consistent'){accepted++;d.forEach((x,i)=>union[i]|=x);}
  results.push({initialResidue:r,...out,elapsedMs:Date.now()-start,removed:before-after,totalValues:after,freeVariables:d.filter(x=>x&(x-1)).length});
 }
 return{label,before,acceptedTracks:accepted,unionValues:union.reduce((s,x)=>s+count(x),0),unionRemoved:before-union.reduce((s,x)=>s+count(x),0),tracks:results,unionDomains:union};
}
module.exports={tracks,pruneMassStrip,settleTrack,benchmark};
if(require.main===module){
 const fs=require('fs'),path=require('path');
 const fixture=JSON.parse(fs.readFileSync(path.resolve(__dirname,'../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'),'utf8'));
 const P=base.prepareJoined(capCSP(23,fixture)),saved=JSON.parse(fs.readFileSync(path.join(__dirname,'joined-frontier.json'),'utf8')),state=base.unpackFrontier(saved),ts=tracks(P);
 const output={status:'COMPUTATIONAL_DIAGNOSTIC_ONLY',source_frontier_nodes:saved.nodes,mass_source:'3d5e0a1d0084784b399d2ee17b268a0d220e20a1481af4a58d9e490b582387f8',schedule:ts};
 for(const [label,domains]of[['root',state.rootDomains],['active-parent',state.stack[state.stack.length-1].domains]]){
  output[label]=benchmark(P,domains,label,ts);
  console.log(JSON.stringify({...output[label],unionDomains:undefined}));
  fs.writeFileSync(path.join(__dirname,'mass-diagnostic.json'),JSON.stringify(output,null,2)+'\n');
 }
}

