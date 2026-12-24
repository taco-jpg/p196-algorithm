#!/usr/bin/env node
'use strict';
// Fixed-input mechanism attribution; no graph generation, DFS, solver, or producer writes.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('node:assert/strict');
const repo=path.resolve(__dirname,'../../..'),owner=path.join(repo,'research/checkpoints/4363-w20-t240');
const paired=require(owner+'/paired-search.js'),original=require(owner+'/row-support.js'),support=require('./paired-support.js');
const lit=JSON.parse(fs.readFileSync(__dirname+'/inputs/literals.json'));
const sha=b=>crypto.createHash('sha256').update(b).digest('hex'),count=m=>{let n=0;for(let x=m;x;x&=x-1)n++;return n;};
const vals=m=>Array.from({length:19},(_,i)=>i).filter(i=>m&(1<<i));
const P=paired.build(),raw=fs.readFileSync(owner+'/paired-frontier.json'),saved=JSON.parse(raw),state=paired.unpack(saved),beforeState=JSON.stringify(original.packFrontier(state));
const inputs=JSON.parse(fs.readFileSync(__dirname+'/INPUTS.json'));
for(const f of inputs.files)assert.equal(sha(fs.readFileSync(path.join(repo,f.path))),f.sha256);
const out=__dirname+'/attribution';fs.mkdirSync(out,{recursive:true});
const write=(name,v)=>{const p=path.join(out,name);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,JSON.stringify(v,null,2)+'\n');};
const delta=(a,b)=>a.flatMap((m,v)=>m===b[v]?[]:[{id:v,name:P.names[v],before:m,after:b[v],removed:vals(m&~b[v]),remaining:vals(b[v])}]);
const summary=ds=>{const byKind={};let removed=0;for(const d of ds){const k=d.name.split('_')[0];byKind[k]??={removed:0,variables:0};byKind[k].removed+=d.removed.length;byKind[k].variables++;removed+=d.removed.length;}return{removed,variables:ds.length,byKind};};
const stats=d=>({values:d.reduce((s,m)=>s+count(m),0),xValues:P.X.flat().reduce((s,v)=>s+count(d[v]),0),singletons:d.filter(m=>count(m)===1).length,empty:d.filter(m=>!m).length,sha256:sha(JSON.stringify(d))});
function unionLiteral(row,prefixes,suffixes){
 const masks=new Map();let viable=0;
 for(const p of prefixes)for(const s of suffixes){
  const r=support.literalBranch(row,p.values,s.values);if(r.viable)viable++;
  for(const {id,mask} of r.variables)masks.set(id,(masks.get(id)||0)|mask);
 }
 return{variables:[...masks].map(([id,mask])=>({id,mask})),viable};
}
function conditioningPass(d,mode){
 const baseline=d.slice(),records=[];
 for(const r of lit.odd){
  let row=support.makeRow(P,baseline,r.t,r.residue);
  const ps=r.table.map((values,index)=>({values,index})).filter(p=>p.values.every((x,j)=>baseline[P.X[r.t][j]]&(1<<x)));
  const ss=r.suffixes.map((values,index)=>({values,index})).filter(s=>s.values.every((x,j)=>baseline[P.X[r.t][19+j]]&(1<<x)));
  assert(ps.length&&ss.length,'Empty end table');
  const freeCharge = mode==='innerPhysical'||mode==='bothphysical';
  if(freeCharge)row={...row,end:new Uint8Array(44).fill(1)};
  assert.equal(row.end.reduce((s,x)=>s+x,0),freeCharge?44:4);
  let result;
  if(mode==='outer44')result=unionLiteral(row,ps,[{values:[],index:0}]);
  else if(mode==='inner44'||mode==='innerPhysical')result=unionLiteral(row,[{values:[],index:0}],ss);
  else if(mode==='independent44'){
   const a=unionLiteral(row,ps,[{values:[],index:0}]),b=unionLiteral(row,[{values:[],index:0}],ss),bm=new Map(b.variables.map(v=>[v.id,v.mask]));
   result={variables:a.variables.map(v=>({id:v.id,mask:v.mask&bm.get(v.id)})),viable:{outer:a.viable,inner:b.viable}};
  } else if(mode==='both44'||mode==='bothphysical')result=support.paired(row,ps,ss);
  else throw Error('Mode '+mode);
  const before=d.slice();support.applySupport(d,result);
  records.push({t:r.t,mode,terminalStates:row.end.reduce((s,x)=>s+x,0),prefixes:ps.length,suffixes:ss.length,viable:result.viable??result.viablePairs.length,changes:delta(before,d)});
 }
 return records;
}
function filterTable(d,ids,table){
 const support=ids.map(()=>0);let accepted=0;
 for(const tuple of table)if(tuple.every((v,j)=>d[ids[j]]&(1<<v))){accepted++;tuple.forEach((v,j)=>support[j]|=1<<v);}
 ids.forEach((v,j)=>d[v]&=support[j]);return accepted;
}
const allSuffixes=Array.from({length:240},(_,t)=>({t,ids:P.X[t].slice(19),table:lit.fourth[t%12].map(c=>[c%19,Math.floor(c/19)%19,Math.floor(c/361),P.right.rows[t][0]])}));
function fullSeparate(d,label){
 const rounds=[];
 for(let round=0;round<100;round++){
  const before=d.slice(),tableCounts=[];
  for(const r of lit.allProfiles)tableCounts.push({kind:'outer',t:r.t,accepted:filterTable(d,P.X[r.t].slice(0,r.arity),r.table)});
  for(const r of allSuffixes)tableCounts.push({kind:'inner',t:r.t,accepted:filterTable(d,r.ids,r.table)});
  if(d.some(m=>!m))return{status:'table_contradiction',rounds};
  const physical1=original.propagateJoined(P,d);if(physical1.status!=='consistent')return{status:physical1.status,rounds,physical1};
  for(const r of lit.odd){const s=support.unconditioned(support.makeRow(P,d,r.t,r.residue));if(support.applySupport(d,s).contradiction)return{status:'joint_contradiction',t:r.t,rounds};}
  const physical2=original.propagateJoined(P,d),changes=delta(before,d);
  rounds.push({round,physical1,physical2,total:summary(changes),tableCounts});
  write(label+'/round-'+round+'-domains.json',d);write(label+'/round-'+round+'-changes.json',changes);
  if(physical2.status!=='consistent')return{status:physical2.status,rounds};
  if(!changes.length)return{status:'fixed_point',rounds};
 }
 throw Error('Full240 closure bound');
}
const receipts=[],started=Date.now();
for(const name of ['root','cursor']){
 const base=JSON.parse(fs.readFileSync(__dirname+'/results/'+name+'/after-separate-domains.json'));
 const oldBoth=JSON.parse(fs.readFileSync(__dirname+'/results/'+name+'/after-domains.json'));
 const oneEnd=[];
 for(const mode of ['outer44','inner44','independent44','both44','innerPhysical','bothphysical']){
  const d=base.slice(),records=conditioningPass(d,mode),direct=delta(base,d);
  const physical=original.propagateJoined(P,d);assert.equal(physical.status,'consistent');
  const changes=delta(base,d);
  if(mode==='both44')assert.deepStrictEqual(d,oldBoth);
  write(name+'/'+mode+'-records.json',records);write(name+'/'+mode+'-domains.json',d);write(name+'/'+mode+'-changes.json',changes);
  oneEnd.push({mode,direct:summary(direct),physical,total:summary(changes),equalsOriginalPairedResult:JSON.stringify(d)===JSON.stringify(oldBoth),result:stats(d)});
 }
 const profile=JSON.parse(fs.readFileSync(__dirname+'/inputs/current-profile-'+name+'.json')),global=profile.slice();
 const closure=fullSeparate(global,name+'/full240-baseline');assert.equal(closure.status,'fixed_point');
 write(name+'/full240-baseline-domains.json',global);write(name+'/full240-baseline-changes.json',delta(profile,global));
 const afterGlobal=[];
 for(const mode of ['innerPhysical','both44']){
  const d=global.slice(),rounds=[];
  for(let round=0;round<100;round++){
   const before=d.slice(),records=conditioningPass(d,mode),direct=delta(before,d);
   write(name+'/full240-'+mode+'-'+round+'-records.json',records);
   const closure=fullSeparate(d,name+'/full240-'+mode+'-'+round+'-closure');assert.equal(closure.status,'fixed_point');
   const changes=delta(before,d);rounds.push({round,direct:summary(direct),closure,total:summary(changes)});
   if(!changes.length)break;
   assert(round<99,'Attribution closure bound');
  }
  const changes=delta(global,d);
  write(name+'/full240-'+mode+'-domains.json',d);write(name+'/full240-'+mode+'-changes.json',changes);
  afterGlobal.push({mode,total:summary(changes),result:stats(d),rounds});
 }
 const receipt={name,fifteenRowBaseline:stats(base),oneEnd,full240:{baseline:stats(global),gainOverProfiles:summary(delta(profile,global)),closure,afterGlobal}};
 receipts.push(receipt);console.log(JSON.stringify({name,oneEnd:oneEnd.map(x=>({mode:x.mode,total:x.total,equalsOriginalPairedResult:x.equalsOriginalPairedResult})),full240Baseline:receipt.full240.baseline,full240Gain:receipt.full240.gainOverProfiles,afterGlobal:afterGlobal.map(x=>({mode:x.mode,total:x.total,result:x.result}))}));
}
assert.equal(JSON.stringify(original.packFrontier(state)),beforeState);
for(const f of inputs.files)assert.equal(sha(fs.readFileSync(path.join(repo,f.path))),f.sha256,'Input mutation '+f.path);
const receipt={status:'COMPLETED_CURRENT_INPUT_MECHANISM_ATTRIBUTION',runtime:process.version,elapsedMs:Date.now()-started,
 scope:{sameCurrentInput:true,old354Used:false,fifteenOddRows:lit.odd.map(r=>r.t),full240FourthTables:true,noNewGraphCensus:true,noExact240WalkDiagnostic:true,noDFS:true,noSolver:true,noNativeAccess:true,noProducerMutation:true},
 physicalMode:'All44 terminal residue states are admitted, so only the original physical path is constrained; no terminal charge condition.',
 proofStatus:{prefix:'PENDING',fourth:'PENDING',pairedGeneric:'PENDING_AT_START'},cursor:{nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,next:saved.frames.at(-1).next,unchanged:true},cases:receipts};
write('receipt.json',receipt);
