#!/usr/bin/env node
'use strict';
// Frozen-input forward-profile application only. No search or graph regeneration.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('node:assert/strict');
const repo=path.resolve(__dirname,'../../..'),owner=path.join(repo,'research/checkpoints/4363-w20-t240');
const paired=require(owner+'/paired-search.js'),original=require(owner+'/row-support.js'),support=require('./inputs/paired-support.js');
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const read=n=>JSON.parse(fs.readFileSync(__dirname+'/inputs/'+n));
const F=read('forward_domains.json'),lit=read('prior-literals.json'),manifest=JSON.parse(fs.readFileSync(__dirname+'/INPUTS.json'));
const count=m=>{let n=0;for(let x=m;x;x&=x-1)n++;return n;},values=m=>Array.from({length:19},(_,i)=>i).filter(i=>m&(1<<i));
function run(){
 const begun=Date.now(),P=paired.build(),raw=fs.readFileSync(owner+'/paired-frontier.json'),saved=JSON.parse(raw),state=paired.unpack(saved),frozen=JSON.stringify(saved);
 assert.deepStrictEqual(original.packFrontier(state),saved);
 assert.equal(saved.nodes,52425);assert.equal(saved.failures,47464);assert.equal(saved.frames.length,20);
 assert.equal(P.constraints.length,17040);assert.equal(P.originalConstraints,16800);
 for(const f of manifest.files)assert.equal(sha(fs.readFileSync(__dirname+'/'+f.path)),f.sha256);
 const ownerPins=read('prior-INPUTS.json').files.filter(f=>f.path.startsWith('research/checkpoints/4363-w20-t240/')||f.path.startsWith('calculation/'));
 for(const f of ownerPins)assert.equal(sha(fs.readFileSync(repo+'/'+f.path)),f.sha256);
 const lean=fs.readFileSync(__dirname+'/inputs/PrefixWindowForward.lean.txt','utf8');
 for(let t=45;t<=53;t++){
  const b=lit.allProfiles.find(r=>r.phase===t&&r.offset===0);
  assert(F[t].every(q=>b.table.some(p=>JSON.stringify(p)===JSON.stringify(q))));
  if(t<47)assert.deepStrictEqual(F[t],b.table);
  else assert.deepStrictEqual(F[t],JSON.parse(lean.match(new RegExp('^def forward'+t+' : List \\(List Nat\\) := (\\[.*\\])$','m'))[1]));
 }
 const relations=[];
 for(const b of [0,80,160])for(let s=45;s<=53;s++){
  const t=b+s,table=F[s],arity=s<=48?4:s<=52?3:2,ids=P.X[t].slice(0,arity);
  ids.forEach((v,j)=>assert.equal(v,23*t+j));
  relations.push({t,phase:s,offset:b,arity,ids,table});
 }
 assert.equal(new Set(relations.map(r=>r.t)).size,27);
 const out=__dirname+'/results';fs.mkdirSync(out,{recursive:true});
 const write=(n,v)=>{const p=path.join(out,n);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,JSON.stringify(v,null,2)+'\n');};
 const delta=(a,b)=>a.flatMap((m,id)=>m===b[id]?[]:[{id,name:P.names[id],before:m,after:b[id],removed:values(m&~b[id]),remaining:values(b[id])}]);
 const summary=a=>{const byKind={};let removed=0;for(const x of a){const k=x.name.split('_')[0];byKind[k]??={removed:0,variables:0};byKind[k].removed+=x.removed.length;byKind[k].variables++;removed+=x.removed.length;}return{removed,variables:a.length,byKind};};
 const stats=d=>({values:d.reduce((s,m)=>s+count(m),0),xValues:P.X.flat().reduce((s,v)=>s+count(d[v]),0),singletons:d.filter(m=>count(m)===1).length,empty:d.filter(m=>!m).length,sha256:sha(JSON.stringify(d))});
 function table(d,ids,rows){
  const active=rows.map((values,index)=>({values,index})).filter(q=>q.values.every((v,j)=>d[ids[j]]&(1<<v)));
  const masks=ids.map(()=>0);for(const q of active)q.values.forEach((v,j)=>masks[j]|=1<<v);
  const inputMasks=ids.map(v=>d[v]);ids.forEach((v,j)=>d[v]&=masks[j]);
  return{ids,inputMasks,active:active.map(q=>q.index),supportMasks:masks,outputMasks:ids.map(v=>d[v])};
 }
 function forwardPass(d){return relations.map(r=>({t:r.t,phase:r.phase,arity:r.arity,...table(d,r.ids,r.table)}));}
 function primaryClosure(d,label,checkParent){
  const rounds=[];
  for(let round=0;round<100;round++){
   const before=d.slice(),records=forwardPass(d),afterTable=d.slice(),tableChanges=delta(before,d);
   if(round===0&&checkParent)assert.deepStrictEqual(d,read('parent-'+checkParent+'-after-tables.json'));
   write(label+'/round-'+round+'-tables.json',{records,changes:tableChanges});
   write(label+'/round-'+round+'-after-tables.json',d);
   assert(!d.some(m=>!m),'Forward table contradiction');
   const propagation=original.propagateJoined(P,d);assert.equal(propagation.status,'consistent');
   const physicalChanges=delta(afterTable,d),changes=delta(before,d);
   write(label+'/round-'+round+'-physical-changes.json',physicalChanges);write(label+'/round-'+round+'-domains.json',d);
   rounds.push({round,table:summary(tableChanges),propagation,physical:summary(physicalChanges),total:summary(changes)});
   if(!changes.length)return{status:'fixed_point',rounds};
  }
  throw Error('Primary closure bound');
 }
 function legacyPass(d){
  const before=d.slice(),tables=[];
  for(let t=0;t<240;t++){
   const S=lit.fourth[t%12].map(c=>[c%19,Math.floor(c/19)%19,Math.floor(c/361),P.right.rows[t][0]]);
   tables.push({t,...table(d,P.X[t].slice(19),S)});
  }
  assert(!d.some(m=>!m),'Legacy inner table contradiction');
  const first=original.propagateJoined(P,d);assert.equal(first.status,'consistent');
  for(const r of lit.odd){
   const j=support.unconditioned(support.makeRow(P,d,r.t,r.residue));assert(!support.applySupport(d,j).contradiction);
  }
  const second=original.propagateJoined(P,d);assert.equal(second.status,'consistent');
  const rowRecords=[];
  for(const r of lit.odd){
   const row={...support.makeRow(P,d,r.t,r.residue),end:new Uint8Array(44).fill(1)};
   const suffixes=r.suffixes.filter(s=>s.every((v,j)=>d[P.X[r.t][19+j]]&(1<<v))),masks=new Map();
   for(const S of suffixes)for(const {id,mask} of support.literalBranch(row,[],S).variables)masks.set(id,(masks.get(id)||0)|mask);
   assert(suffixes.length,'Empty legacy suffix');
   const res={variables:[...masks].map(([id,mask])=>({id,mask}))};
   assert(!support.applySupport(d,res).contradiction);
   rowRecords.push({t:r.t,suffixes:suffixes.length,variables:res.variables});
  }
  const third=original.propagateJoined(P,d);assert.equal(third.status,'consistent');
  return{tables,first,second,third,rowRecords,changes:delta(before,d)};
 }
 write('relations.json',relations);
 const cases=[];
 for(const kind of ['profile','strong'])for(const name of ['root','cursor']){
  const label=kind+'-'+name,input=read(label+'.json'),d=input.slice();
  const expected={
   'profile-root':'d76945e18a42f1b8d070d51f45c399468e76a90906f3429fac89c02f51a71071',
   'profile-cursor':'0c765d7274a84293561cda223858a42fdaba5720ba9ad9b0e9a32d62cf30f6c5',
   'strong-root':'3acc2eb662cf6416109939d1dbc3b45a5245d3cdccdfe5e95addcad9577e7ba9',
   'strong-cursor':'8a0199961021f9ae1eb59db51a15607304a14c4f1d799cb6705864265fd5ac0d'};
  assert.equal(sha(JSON.stringify(input)),expected[label]);
  const preflight=original.propagateJoined(P,d);assert.equal(preflight.status,'consistent');assert.deepStrictEqual(d,input);
  const closure=primaryClosure(d,label,kind==='profile'?name:null),ordinary=d.slice();
  write(label+'/ordinary-closed-domains.json',ordinary);write(label+'/ordinary-changes.json',delta(input,ordinary));
  const legacy=[];
  if(kind==='strong')for(let round=0;round<100;round++){
   const step=legacyPass(d);write(label+'/legacy-'+round+'.json',step);legacy.push({round,changes:summary(step.changes)});
   if(!step.changes.length)break;
   primaryClosure(d,label+'/retained-legacy-'+round,null);
   assert(round<99,'Retained baseline closure bound');
  }
  write(label+'/after-domains.json',d);write(label+'/all-changes.json',delta(input,d));
  const c={kind,name,input:stats(input),ordinary:stats(ordinary),final:stats(d),primary:closure,
    ordinaryGain:summary(delta(input,ordinary)),retainedBaselineProbe:legacy,
    extraFromRetainingBaselineOperators:summary(delta(ordinary,d)),total:summary(delta(input,d)),
    newSingletons:d.flatMap((m,v)=>count(m)===1&&count(input[v])>1?[{id:v,name:P.names[v],value:values(m)[0]}]:[]),contradiction:d.some(m=>!m)};
  cases.push(c);console.log(JSON.stringify({label,input:c.input,total:c.total,ordinaryGain:c.ordinaryGain,legacyExtra:c.extraFromRetainingBaselineOperators,final:c.final,rounds:c.primary.rounds.map(r=>({round:r.round,table:r.table,physical:r.physical}))}));
 }
 assert.equal(JSON.stringify(saved),frozen);assert.deepStrictEqual(original.packFrontier(state),saved);
 for(const f of manifest.files)assert.equal(sha(fs.readFileSync(__dirname+'/'+f.path)),f.sha256);
 for(const f of ownerPins)assert.equal(sha(fs.readFileSync(repo+'/'+f.path)),f.sha256);
 const receipt={status:'COMPLETED_DISPOSABLE_FORWARD_PROFILE_CONTROL',runtime:process.version,elapsedMs:Date.now()-begun,
  inputPins:manifest,priorInput:manifest.currentInput,priorProfile:manifest.previousProfile,priorAttribution:manifest.previousAttribution,
  formalStatus:'Forward actual-cap consumer and Boolean wrapper pending; source-specific domain admissibility conditional on finite gates.',
  scope:{newCensus:false,newEdgeReplay:false,originalPropagatorUnchanged:true,noDFS:true,noSolver:true,noDecisions:true,noNativeAccess:true,noProducerMutation:true,earlierAttributionUnchanged:true,distinctOriginalRows:27,tableCounts:[106,66,26,39,13,20,17,31,12]},
  cursor:{nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,next:saved.frames.at(-1).next,nextValue:saved.frames.at(-1).values[saved.frames.at(-1).next],wholeSerializationUnchanged:true},cases};
 write('receipt.json',receipt);return receipt;
}
module.exports={run};if(require.main===module)run();
