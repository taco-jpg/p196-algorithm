#!/usr/bin/env node
'use strict';
// Retained adjacent-row table application only; no search or graph generation.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('node:assert/strict');
const repo=path.resolve(__dirname,'../../..'),owner=path.join(repo,'research/checkpoints/4363-w20-t240');
const paired=require(owner+'/paired-search.js'),original=require(owner+'/row-support.js'),support=require('./inputs/paired-support.js');
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const read=n=>JSON.parse(fs.readFileSync(__dirname+'/inputs/'+n));
const manifest=JSON.parse(fs.readFileSync(__dirname+'/INPUTS.json'));
const F=read('forward_domains.json'),savedGraph=read('backward_four.json'),lit=read('prior-literals.json');
const count=m=>{let n=0;for(let x=m;x;x&=x-1)n++;return n;};
const values=m=>Array.from({length:19},(_,i)=>i).filter(i=>m&(1<<i));
function run(){
 const begun=Date.now(),P=paired.build(),raw=fs.readFileSync(owner+'/paired-frontier.json'),saved=JSON.parse(raw),state=paired.unpack(saved),frozen=JSON.stringify(saved);
 assert.deepStrictEqual(original.packFrontier(state),saved);
 assert.equal(saved.nodes,52425);assert.equal(saved.failures,47464);assert.equal(saved.frames.length,20);
 assert.equal(P.K,23);assert.equal(P.T,240);assert.equal(P.domains.length,28096);
 assert.equal(P.constraints.length,17040);assert.equal(P.originalConstraints,16800);
 const ownerPins=read('prior-INPUTS.json').files.filter(f=>f.path.startsWith('research/checkpoints/4363-w20-t240/')||f.path.startsWith('calculation/'));
 function checkPins(){
  for(const f of manifest.files)assert.equal(sha(fs.readFileSync(__dirname+'/'+f.path)),f.sha256,f.path);
  for(const f of ownerPins)assert.equal(sha(fs.readFileSync(repo+'/'+f.path)),f.sha256,f.path);
 }
 checkPins();
 const replay=read('edge-replay.json');
 assert.equal(replay.status,'PASS_RETAINED_EDGE_REPLAY');assert.equal(replay.prior_census_reused,true);
 const expectedCounts=[139,128,40,77,20,40,32,62],relations=[];
 for(const b of [0,80,160])for(let s=45;s<=52;s++){
  const t=b+s,k=s<=48?4:3,a=t%4===0?1:0,n=k-a;
  assert.equal(a,P.masks[t]);assert.equal(n,s+1<=48?4:s+1<=52?3:2);
  const srcSet=new Set(F[s].map(q=>JSON.stringify(q))),dstSet=new Set(F[s+1].map(q=>JSON.stringify(q)));
  const retained=savedGraph.edges[s].map((edge,savedIndex)=>({edge,savedIndex})).filter(r=>srcSet.has(JSON.stringify(r.edge[0])));
  assert.equal(retained.length,expectedCounts[s-45]);
  assert.equal(replay.stages.find(r=>r.phase===s).acceptedEdges,retained.length);
  const ids=[...P.X[t].slice(0,k),P.H[t][k],...P.X[t+1].slice(0,n)];
  assert.equal(new Set(ids).size,ids.length);
  P.X[t].slice(0,k).forEach((v,j)=>{assert.equal(v,23*t+j);assert.equal(P.names[v],'x_'+t+'_'+j);});
  assert.equal(P.H[t][k],22320+24*t+k);assert.equal(P.names[P.H[t][k]],'h_'+t+'_'+k);
  P.X[t+1].slice(0,n).forEach((v,j)=>{assert.equal(v,23*(t+1)+j);assert.equal(P.names[v],'x_'+(t+1)+'_'+j);});
  const table=retained.map(({edge:[Q,c,Z]})=>{
   assert.equal(Q.length,k);assert.equal(Z.length,n);assert(c===0||c===1);assert(dstSet.has(JSON.stringify(Z)));
   assert(Q.concat(Z).every(x=>Number.isInteger(x)&&x>=0&&x<=18));
   return [...Q,c,...Z];
  });
  assert.equal(new Set(table.map(q=>JSON.stringify(q))).size,table.length);
  relations.push({t,next:t+1,phase:s,offset:b,sourceArity:k,targetArity:n,carryId:P.H[t][k],carryName:P.names[P.H[t][k]],
   ids,names:ids.map(v=>P.names[v]),savedIndices:retained.map(r=>r.savedIndex),table});
 }
 assert.equal(relations.length,24);assert.equal(new Set(relations.map(r=>r.t)).size,24);
 const out=__dirname+'/results';fs.mkdirSync(out,{recursive:true});
 const write=(n,v)=>{const p=path.join(out,n);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,JSON.stringify(v,null,2)+'\n');};
 const delta=(a,b)=>a.flatMap((m,id)=>m===b[id]?[]:[{id,name:P.names[id],before:m,after:b[id],removed:values(m&~b[id]),remaining:values(b[id])}]);
 const summary=ds=>{const byKind={};let removed=0;for(const d of ds){const k=d.name.split('_')[0];byKind[k]??={removed:0,variables:0};byKind[k].removed+=d.removed.length;byKind[k].variables++;removed+=d.removed.length;}return{removed,variables:ds.length,byKind};};
 const stats=d=>({values:d.reduce((s,m)=>s+count(m),0),xValues:P.X.flat().reduce((s,v)=>s+count(d[v]),0),singletons:d.filter(m=>count(m)===1).length,empty:d.filter(m=>!m).length,sha256:sha(JSON.stringify(d))});
 function table(d,ids,rows){
  const active=rows.map((values,index)=>({values,index})).filter(q=>q.values.every((v,j)=>d[ids[j]]&(1<<v)));
  const masks=ids.map(()=>0);for(const q of active)q.values.forEach((v,j)=>masks[j]|=1<<v);
  const inputMasks=ids.map(v=>d[v]);ids.forEach((v,j)=>d[v]&=masks[j]);
  assert(!ids.some(v=>!d[v]),'Empty retained table domain');
  return{ids,inputMasks,active:active.map(q=>q.index),supportMasks:masks,outputMasks:ids.map(v=>d[v])};
 }
 function edgePass(d){return relations.map(r=>({t:r.t,next:r.next,phase:r.phase,sourceArity:r.sourceArity,targetArity:r.targetArity,carryId:r.carryId,...table(d,r.ids,r.table)}));}
 // These are the already completed forward/inner baseline operators, unchanged in mathematical scope.
 function retainedBaselinePass(d){
  const before=d.slice(),tables=[];
  for(const b of [0,80,160])for(let s=45;s<=53;s++){
   const t=b+s,k=s<=48?4:s<=52?3:2;
   tables.push({kind:'forward',t,...table(d,P.X[t].slice(0,k),F[s])});
  }
  for(let t=0;t<240;t++){
   const S=lit.fourth[t%12].map(c=>[c%19,Math.floor(c/19)%19,Math.floor(c/361),P.right.rows[t][0]]);
   tables.push({kind:'inner',t,...table(d,P.X[t].slice(19),S)});
  }
  const afterTables=d.slice(),first=original.propagateJoined(P,d);assert.equal(first.status,'consistent');
  const afterFirst=d.slice();
  for(const r of lit.odd){
   const j=support.unconditioned(support.makeRow(P,d,r.t,r.residue));assert(!support.applySupport(d,j).contradiction);
  }
  const second=original.propagateJoined(P,d);assert.equal(second.status,'consistent');
  const afterSecond=d.slice(),rowRecords=[];
  for(const r of lit.odd){
   const row={...support.makeRow(P,d,r.t,r.residue),end:new Uint8Array(44).fill(1)};
   assert.equal(row.end.reduce((s,x)=>s+x,0),44);
   const suffixes=r.suffixes.filter(s=>s.every((v,j)=>d[P.X[r.t][19+j]]&(1<<v))),masks=new Map();
   for(const S of suffixes)for(const {id,mask} of support.literalBranch(row,[],S).variables)masks.set(id,(masks.get(id)||0)|mask);
   assert(suffixes.length,'Empty retained suffix');
   const res={variables:[...masks].map(([id,mask])=>({id,mask}))};assert(!support.applySupport(d,res).contradiction);
   rowRecords.push({t:r.t,suffixes:suffixes.length,variables:res.variables});
  }
  const third=original.propagateJoined(P,d);assert.equal(third.status,'consistent');
  return{tables,first,second,third,rowRecords,changes:delta(before,d),stages:{table:summary(delta(before,afterTables)),firstPhysical:summary(delta(afterTables,afterFirst)),chargePhysical:summary(delta(afterFirst,afterSecond)),innerPhysical:summary(delta(afterSecond,d))}};
 }
 write('relations.json',relations);
 const cases=[],expected={
  root:{values:193957,xValues:81679,hash:'a126966c33d5a627ddde46b94cad10d7ea46948da8b40fcbb6d6580b9496ba44'},
  cursor:{values:182853,xValues:76456,hash:'c5b692cb9f43ed85835889a19644cdc69dab315f6b10c3e54020a6f72802cb92'}};
 for(const name of ['root','cursor']){
  const input=read(name+'-baseline.json'),d=input.slice(),baseStats=stats(input);
  assert.equal(baseStats.sha256,expected[name].hash);assert.equal(baseStats.values,expected[name].values);assert.equal(baseStats.xValues,expected[name].xValues);
  const physicalPreflight=original.propagateJoined(P,d);assert.equal(physicalPreflight.status,'consistent');assert.deepStrictEqual(d,input);
  const legacyPreflight=retainedBaselinePass(d);assert.deepStrictEqual(d,input);write(name+'/baseline-preflight.json',legacyPreflight);
  const rounds=[];
  for(let round=0;round<100;round++){
   const before=d.slice(),records=edgePass(d),afterTable=d.slice(),direct=delta(before,d);
   write(name+'/round-'+round+'-edge-records.json',records);write(name+'/round-'+round+'-after-edges.json',d);
   const physical=original.propagateJoined(P,d);assert.equal(physical.status,'consistent');
   const ordinary=d.slice(),physicalChanges=delta(afterTable,d);
   write(name+'/round-'+round+'-ordinary-domains.json',d);write(name+'/round-'+round+'-physical-changes.json',physicalChanges);
   const legacy=retainedBaselinePass(d),changes=delta(before,d);
   write(name+'/round-'+round+'-retained-baseline.json',legacy);
   write(name+'/round-'+round+'-domains.json',d);write(name+'/round-'+round+'-changes.json',changes);
   rounds.push({round,direct:summary(direct),physical,physicalGain:summary(physicalChanges),retainedBaselineGain:summary(delta(ordinary,d)),total:summary(changes)});
   if(!changes.length)break;
   assert(round<99,'Closure bound reached');
  }
  const changes=delta(input,d);
  write(name+'/after-domains.json',d);write(name+'/all-changes.json',changes);
  const c={name,input:baseStats,final:stats(d),preflight:{physical:physicalPreflight,retainedBaseline:summary(legacyPreflight.changes)},
   rounds,total:summary(changes),newSingletons:d.flatMap((m,v)=>count(m)===1&&count(input[v])>1?[{id:v,name:P.names[v],value:values(m)[0]}]:[]),contradiction:d.some(m=>!m)};
  cases.push(c);console.log(JSON.stringify(c));
 }
 assert.equal(JSON.stringify(saved),frozen);assert.deepStrictEqual(original.packFrontier(state),saved);checkPins();
 const receipt={status:'COMPLETED_RETAINED_FORWARD_EDGE_CONTROL',runtime:process.version,elapsedMs:Date.now()-begun,inputPins:manifest,
  formalStatus:'Initial prefix theorem verified; full forward-profile gate pending. Saved temporal-table exporter is computational; no Lean serializer equivalence claimed.',
  relation:{tupleOrder:'source Q, actual H[t][k], target Z',sourcePhases:[45,46,47,48,49,50,51,52],offsets:[0,80,160],edgeCounts:expectedCounts,totalTables:24,totalTupleRecords:relations.reduce((n,r)=>n+r.table.length,0),actualCarryId:'22320+24*t+k',physicalFormula:'H[t][k] = norm((Q_t.drop k).reverse, scalarCarry t).exit'},
  scope:{savedEdgesOnly:true,newCensus:false,newReplay:false,originalPropagatorUnchanged:true,noDFS:true,noSolver:true,noDecisions:true,noNativeAccess:true,noProducerMutation:true,allPriorOperatorsRetained:true},
  cursor:{nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,next:saved.frames.at(-1).next,nextValue:saved.frames.at(-1).values[saved.frames.at(-1).next],wholeSerializationUnchanged:true},cases};
 write('receipt.json',receipt);return receipt;
}
module.exports={run};if(require.main===module)run();
