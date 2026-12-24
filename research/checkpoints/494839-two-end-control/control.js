#!/usr/bin/env node
'use strict';
// Disposable current-input comparison. Never invoke a producer CLI or search method.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'../../..'),owner=path.join(root,'research/checkpoints/4363-w20-t240');
const paired=require(owner+'/paired-search.js'),original=require(owner+'/row-support.js');
const support=require('./paired-support.js'),inputs=JSON.parse(fs.readFileSync(__dirname+'/INPUTS.json'));
const literal=JSON.parse(fs.readFileSync(__dirname+'/inputs/literals.json'));
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const count=x=>{let n=0;for(let a=x;a;a&=a-1)n++;return n;};
const values=m=>Array.from({length:19},(_,i)=>i).filter(i=>m&(1<<i));
function run(){
 const begun=Date.now(),guarded=inputs.files.map(f=>({...f}));
 for(const f of guarded)assert.equal(sha(fs.readFileSync(path.join(root,f.path))),f.sha256,f.path);
 const P=paired.build(),raw=fs.readFileSync(owner+'/paired-frontier.json'),saved=JSON.parse(raw),state=paired.unpack(saved);
 assert.deepStrictEqual(original.packFrontier(state),saved);
 const savedJSON=JSON.stringify(saved),rootJSON=JSON.stringify(state.rootDomains);
 assert.equal(saved.nodes,52425);assert.equal(saved.failures,47464);assert.equal(saved.frames.length,20);
 assert.equal(P.constraints.length,17040);assert.equal(P.originalConstraints,16800);
 const stages=JSON.parse(fs.readFileSync(__dirname+'/inputs/FourthFinite.lean.txt','utf8').split('def fourthStages : List (List (List Nat)) :=\n')[1].split('\ndef fourthDomain')[0].trim());
 assert.deepStrictEqual(literal.fourth,stages[8]);
 const charges=JSON.parse(fs.readFileSync(__dirname+'/inputs/PhaseCharge.lean.txt','utf8').match(/^def oddWidthCharges : List Nat := (\[.*\])$/m)[1]);
 assert.deepStrictEqual(literal.charge,charges);
 const odd=literal.odd;
 assert.deepStrictEqual(odd.map(r=>r.t),[45,47,49,51,53,125,127,129,131,133,205,207,209,211,213]);
 for(const r of odd){
  assert.equal(r.residue,charges[r.t]);assert.equal(r.innerPhase,r.t%12);
  assert.deepStrictEqual(r.suffixes,stages[8][r.t%12].map(c=>[c%19,Math.floor(c/19)%19,Math.floor(c/361),P.right.rows[r.t][0]]));
  for(let j=0;j<23;j++)assert.equal(P.X[r.t][j],23*r.t+j);
 }
 const out=__dirname+'/results';fs.mkdirSync(out,{recursive:true});
 function write(name,value){const file=path.join(out,name);fs.mkdirSync(path.dirname(file),{recursive:true});fs.writeFileSync(file,JSON.stringify(value,null,2)+'\n');}
 const stats=d=>({values:d.reduce((s,m)=>s+count(m),0),xValues:P.X.flat().reduce((s,v)=>s+count(d[v]),0),singletons:d.filter(m=>count(m)===1).length,empty:d.filter(m=>m===0).length,sha256:sha(JSON.stringify(d))});
 const delta=(before,after)=>before.flatMap((m,v)=>m===after[v]?[]:[{id:v,name:P.names[v],before:m,after:after[v],removed:values(m&~after[v]),remaining:values(after[v])}]);
 const summary=xs=>{const byKind={};let removed=0;for(const x of xs){const k=x.name.split('_')[0];byKind[k]??={removed:0,variables:0};byKind[k].removed+=x.removed.length;byKind[k].variables++;removed+=x.removed.length;}return{removed,variables:xs.length,byKind};};
 function tablePass(d){
  const records=[];
  for(const r of literal.allProfiles){
   const ids=P.X[r.t].slice(0,r.arity),active=r.table.map((values,index)=>({values,index})).filter(p=>p.values.every((x,j)=>d[ids[j]]&(1<<x)));
   const masks=ids.map(()=>0);for(const p of active)p.values.forEach((x,j)=>masks[j]|=1<<x);
   records.push({kind:'outer',t:r.t,ids,inputMasks:ids.map(v=>d[v]),active:active.map(p=>p.index),supportMasks:masks});
   ids.forEach((v,j)=>d[v]&=masks[j]);
  }
  for(const r of odd){
   const ids=P.X[r.t].slice(19),active=r.suffixes.map((values,index)=>({values,index})).filter(s=>s.values.every((x,j)=>d[ids[j]]&(1<<x)));
   const masks=ids.map(()=>0);for(const s of active)s.values.forEach((x,j)=>masks[j]|=1<<x);
   records.push({kind:'inner',t:r.t,innerPhase:r.innerPhase,ids,inputMasks:ids.map(v=>d[v]),active:active.map(s=>s.index),supportMasks:masks});
   ids.forEach((v,j)=>d[v]&=masks[j]);
  }
  return{records,contradiction:d.some(m=>m===0)};
 }
 function separateClosure(d,label){
  const rounds=[];
  for(let round=0;round<100;round++){
   const before=d.slice(),table=tablePass(d);write(label+'/round-'+round+'-tables.json',table);
   if(table.contradiction)return{status:'table_contradiction',rounds};
   const physical1=original.propagateJoined(P,d);
   if(physical1.status!=='consistent')return{status:physical1.status,physical1,rounds};
   const rowRecords=[];
   for(const r of odd){
    const row=support.makeRow(P,d,r.t,r.residue),res=support.unconditioned(row);
    rowRecords.push({t:r.t,residue:r.residue,...res});const applied=support.applySupport(d,res);
    if(applied.contradiction){write(label+'/round-'+round+'-joint44.json',rowRecords);return{status:'joint44_contradiction',t:r.t,rounds};}
   }
   const physical2=original.propagateJoined(P,d),changes=delta(before,d);
   write(label+'/round-'+round+'-joint44.json',rowRecords);
   write(label+'/round-'+round+'-changes.json',changes);write(label+'/round-'+round+'-domains.json',d);
   rounds.push({round,physical1,physical2,total:summary(changes)});
   if(physical2.status!=='consistent')return{status:physical2.status,rounds};
   if(!changes.length)return{status:'fixed_point',rounds};
  }
  throw Error('Separate closure exceeded100 rounds');
 }
 const receipts=[];
 for(const name of ['root','cursor']){
  const originalDomains=name==='root'?saved.rootDomains:state.stack[state.stack.length-1].domains;
  const profile=JSON.parse(fs.readFileSync(__dirname+'/inputs/current-profile-'+name+'.json'));
  const expected=name==='root'?'d76945e18a42f1b8d070d51f45c399468e76a90906f3429fac89c02f51a71071':'0c765d7274a84293561cda223858a42fdaba5720ba9ad9b0e9a32d62cf30f6c5';
  assert.equal(sha(JSON.stringify(profile)),expected);
  assert(profile.every((m,v)=>(m&originalDomains[v])===m));
  const preflight=profile.slice(),preflightResult=original.propagateJoined(P,preflight);assert.equal(preflightResult.status,'consistent');assert.deepStrictEqual(preflight,profile);
  const d=profile.slice();write(name+'/input-profile-domains.json',d);
  const separate=separateClosure(d,name+'/separate'),separateDomains=d.slice();
  write(name+'/after-separate-domains.json',d);write(name+'/separate-changes.json',delta(profile,d));
  const couplingRounds=[];let status=separate.status;
  if(status==='fixed_point')for(let round=0;round<100;round++){
   const before=d.slice(),rowRecords=[];
   let contradiction=false;
   for(const r of odd){
    const row=support.makeRow(P,d,r.t,r.residue);
    const prefixes=r.table.map((values,index)=>({values,index})).filter(p=>p.values.every((x,j)=>d[P.X[r.t][j]]&(1<<x)));
    const suffixes=r.suffixes.map((values,index)=>({values,index})).filter(s=>s.values.every((x,j)=>d[P.X[r.t][19+j]]&(1<<x)));
    assert(prefixes.length && suffixes.length,'Separate baseline did not retain tuple support');
    const begin=Date.now(),res=support.paired(row,prefixes,suffixes);
    const record={t:r.t,outerPhase:r.phase,innerPhase:r.innerPhase,residue:r.residue,prefixIndices:prefixes.map(p=>p.index),suffixIndices:suffixes.map(s=>s.index),elapsedMs:Date.now()-begin,...res};
    rowRecords.push(record);
    if(support.applySupport(d,res).contradiction){contradiction=true;break;}
   }
   const direct=delta(before,d);
   write(name+'/coupling-'+round+'-rows.json',rowRecords);write(name+'/coupling-'+round+'-direct-changes.json',direct);write(name+'/coupling-'+round+'-after-direct-domains.json',d);
   if(contradiction){status='coupled_contradiction';couplingRounds.push({round,direct:summary(direct),status});break;}
   const closure=separateClosure(d,name+'/coupling-'+round+'-closure'),changes=delta(before,d);
   couplingRounds.push({round,direct:summary(direct),closure,total:summary(changes),candidatePairs:rowRecords.reduce((s,r)=>s+r.candidatePairs,0),viablePairs:rowRecords.reduce((s,r)=>s+r.viablePairs.length,0)});
   if(closure.status!=='fixed_point'){status=closure.status;break;}
   if(!changes.length){status='fixed_point';break;}
   if(round===99)throw Error('Coupled closure exceeded100 rounds');
  }
  const additional=delta(separateDomains,d),total=delta(profile,d);
  write(name+'/after-domains.json',d);write(name+'/coupled-additional-changes.json',additional);write(name+'/total-after-profile-changes.json',total);
  const receipt={name,retained:stats(originalDomains),profile:stats(profile),separate:stats(separateDomains),final:stats(d),separateClosure:separate,couplingRounds,
    separateGain:summary(delta(profile,separateDomains)),couplingGain:summary(additional),totalAfterProfile:summary(total),
    newSingletons:d.flatMap((m,v)=>count(m)===1&&count(profile[v])>1?[{id:v,name:P.names[v],value:values(m)[0]}]:[]),status};
  receipts.push(receipt);console.log(JSON.stringify({name,status,separateGain:receipt.separateGain,couplingGain:receipt.couplingGain,totalAfterProfile:receipt.totalAfterProfile,final:receipt.final}));
 }
 assert.equal(JSON.stringify(saved),savedJSON);assert.equal(JSON.stringify(state.rootDomains),rootJSON);assert.deepStrictEqual(original.packFrontier(state),saved);
 for(const f of guarded)assert.equal(sha(fs.readFileSync(path.join(root,f.path))),f.sha256,'Input changed: '+f.path);
 const receipt={status:'COMPLETED_READ_ONLY_CURRENT_INPUT_COMPARISON',elapsedMs:Date.now()-begun,runtime:process.version,
   input:{currentCommit:inputs.currentCommit,currentProfileCommit:inputs.currentProfileCommit,fourthCommit:inputs.fourthCommit,jointCommit:inputs.jointCommit,width:23,period:240,selectedOddRows:odd.map(r=>r.t),originalProfileRows:literal.allProfiles.map(r=>r.t)},
   math:{genericSource:'PairedEndSupport.lean source70a232e3 pending parent gate',profileGate:'PENDING',fourthFiniteGate:'PENDING',admissibilityConditional:true,
     tupleOrder:'P at source0..arity-1; S=[code%19,code/19%19,code/361,scalar(t)] at source19..22',
     sameTuple:'One complete P,S branch across the full23-cell44-state path; union only after branch support',
     residues:'oddWidthCharges[original t]; coefficient sign alternates with original column j',
     oldMasks:'All eight physical fields remain masked; actual boundary guards are inherited from original variable domains',
     comparison:'Separate full-tuple membership plus unconditioned44 support and unchanged physical/pair closure, then complete-pair conditioning'},
   cursor:{nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,next:saved.frames.at(-1).next,nextValue:saved.frames.at(-1).values[saved.frames.at(-1).next],unchanged:true},
   noDFS:true,noSolver:true,noNewDecision:true,noProducerMutation:true,noNativeClauseOrProofAccess:true,noNewFourthCensus:true,cases:receipts};
 write('receipt.json',receipt);return receipt;
}
module.exports={run};
if(require.main===module)run();
