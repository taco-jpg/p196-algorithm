'use strict';
// Inert module: only explicit run() reads inputs or calls propagation.
// Await parent source review and authorization before invoking run().
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const count=m=>{let n=0;for(let x=m;x;x&=x-1)n++;return n;};
const values=m=>Array.from({length:19},(_,i)=>i).filter(i=>m&(1<<i));
const PINS={
 baselineCommit:'6c6b931eeda04d97c9195586ec882d576fb1cd01',
 ownerCommit:'06d4cba1bd13d032cd013ca16c4a0a163698397e',
 restrictionCommit:'aec82d955ca84f6a87cdc2b36b92d0f9ee6813ec',
 manifest:'3d1ee8b8280c0e4e17c6d7881dfc5f8366112f292aa79881343273657693dd4b',
 receipt:'2089c324cfd8fc4fcce71a7ff0149f7ffefa12a102ac247511a312c849b06644',
 helper:'1a9c6304daca7fff7f2980e208b4da98926179d5c351058d1e2e801c5511f2db',
 root:{values:193930,xValues:81667,singletons:3741,sha256:'e329cd91713e95ce1a107db2b35765f0e6d6ea8cd65b638333a4a364d55288c8'},
 cursor:{values:182826,xValues:76444,singletons:5166,sha256:'eeccef676f59053663dbaf5d9451dad42d7c373ec85244783d7bac1560fa003e'}
};
function run({repositoryRoot,savedControlRoot,outputRoot}){
 const begun=Date.now();assert(repositoryRoot&&savedControlRoot&&outputRoot,'Explicit paths required');
 const repo=fs.realpathSync(repositoryRoot),base=fs.realpathSync(savedControlRoot),out=path.resolve(outputRoot);
 const owner=path.join(repo,'research/checkpoints/4363-w20-t240');
 const within=(child,parent)=>child===parent||child.startsWith(parent+path.sep);
 assert(!within(out,repo)&&!within(out,base),'Results must be outside frozen inputs');
 if(fs.existsSync(out)){assert(fs.lstatSync(out).isDirectory()&&!fs.lstatSync(out).isSymbolicLink());assert.equal(fs.readdirSync(out).length,0,'Refuse overwrite');}
 const manifestRaw=fs.readFileSync(path.join(base,'MANIFEST.json'));assert.equal(sha(manifestRaw),PINS.manifest);
 const manifest=JSON.parse(manifestRaw),filePins=new Map(manifest.files.map(f=>[f.path,f])),usedFrozen=new Map();
 function readFrozen(relative,json=true){
  const pin=filePins.get(relative);assert(pin,'Missing frozen pin: '+relative);
  const raw=fs.readFileSync(path.join(base,relative));assert.equal(raw.length,pin.bytes,relative);assert.equal(sha(raw),pin.sha256,relative);
  usedFrozen.set(relative,pin);return json?JSON.parse(raw):raw;
 }
 const oldReceipt=readFrozen('results/receipt.json');assert.equal(filePins.get('results/receipt.json').sha256,PINS.receipt);
 assert.equal(oldReceipt.status,'COMPLETED_RETAINED_FORWARD_EDGE_CONTROL');
 const relations=readFrozen('results/relations.json'),F=readFrozen('inputs/forward_domains.json'),lit=readFrozen('inputs/prior-literals.json');
 const priorPins=readFrozen('inputs/prior-INPUTS.json');assert.equal(sha(readFrozen('inputs/paired-support.js',false)),PINS.helper);
 const inputArrays={root:readFrozen('results/root/after-domains.json'),cursor:readFrozen('results/cursor/after-domains.json')};
 const ownerPins=priorPins.files.filter(f=>f.path.startsWith('research/checkpoints/4363-w20-t240/')||f.path.startsWith('calculation/'));
 function checkPins(){
  assert.equal(sha(fs.readFileSync(path.join(base,'MANIFEST.json'))),PINS.manifest);
  for(const [relative,pin]of usedFrozen)assert.equal(sha(fs.readFileSync(path.join(base,relative))),pin.sha256,relative);
  for(const pin of ownerPins)assert.equal(sha(fs.readFileSync(path.join(repo,pin.path))),pin.sha256,pin.path);
 }
 checkPins();
 const paired=require(path.join(owner,'paired-search.js')),original=require(path.join(owner,'row-support.js'));
 const support=require(path.join(base,'inputs/paired-support.js'));
 const {BAD_TUPLES,VALUE_CUTS,refineRelations,applyValueCuts}=require('./filters.js');
 const P=paired.build(),cursorRaw=fs.readFileSync(path.join(owner,'paired-frontier.json'));
 const saved=JSON.parse(cursorRaw),frozenCursor=JSON.stringify(saved),state=paired.unpack(saved);
 assert.deepStrictEqual(original.packFrontier(state),saved);
 assert.equal(saved.nodes,52425);assert.equal(saved.failures,47464);assert.equal(saved.frames.length,20);
 assert.equal(saved.frames.at(-1).next,3);assert.equal(saved.frames.at(-1).values[saved.frames.at(-1).next],6);
 assert.equal(P.K,23);assert.equal(P.T,240);assert.equal(P.domains.length,28096);
 assert.equal(P.constraints.length,17040);assert.equal(P.originalConstraints,16800);
 const modelDomains=P.domains.slice(),frozenRelations=JSON.stringify(relations),refined=refineRelations(relations);
 for(const r of relations){
  assert.deepStrictEqual(r.names,r.ids.map(id=>P.names[id]));assert.equal(r.carryId,P.H[r.t][r.sourceArity]);
  assert.equal(P.masks[r.t],r.sourceArity-r.targetArity);
 }
 fs.mkdirSync(out,{recursive:true});
 function write(relative,data){const file=path.join(out,relative);assert(within(file,out));fs.mkdirSync(path.dirname(file),{recursive:true});fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n');}
 function delta(a,b){
  assert.equal(a.length,b.length);return a.flatMap((m,id)=>{assert.equal(b[id]&m,b[id],'Value addition at '+id);
   return m===b[id]?[]:[{id,name:P.names[id],before:m,after:b[id],removed:values(m&~b[id]),remaining:values(b[id])}];});
 }
 function summarize(ds){
  const byKind={};let removed=0;for(const d of ds){const k=d.name.split('_')[0];byKind[k]??={removed:0,variables:0};
   byKind[k].removed+=d.removed.length;byKind[k].variables++;removed+=d.removed.length;}return{removed,variables:ds.length,byKind};
 }
 const stats=d=>({values:d.reduce((s,m)=>s+count(m),0),xValues:P.X.flat().reduce((s,id)=>s+count(d[id]),0),
  singletons:d.filter(m=>count(m)===1).length,empty:d.filter(m=>!m).length,sha256:sha(JSON.stringify(d))});
 function table(d,ids,rows){
  const inputMasks=ids.map(id=>d[id]),active=[],masks=ids.map(()=>0);
  rows.forEach((tuple,index)=>{assert.equal(tuple.length,ids.length);if(tuple.every((v,j)=>d[ids[j]]&(1<<v))){
   active.push(index);tuple.forEach((v,j)=>{masks[j]|=1<<v;});}});
  ids.forEach((id,j)=>{d[id]&=masks[j];});
  return{status:ids.some(id=>!d[id])?'contradiction':'consistent',ids,inputMasks,active,supportMasks:masks,outputMasks:ids.map(id=>d[id])};
 }
 function edgePass(d,tables){
  const records=[];for(const r of tables){
   const record={t:r.t,next:r.next,phase:r.phase,offset:r.offset,sourceArity:r.sourceArity,targetArity:r.targetArity,carryId:r.carryId,...table(d,r.ids,r.table)};
   record.activeOriginalTableIndices=record.active.map(i=>r.originalTableIndices?r.originalTableIndices[i]:i);
   record.activeSavedIndices=record.active.map(i=>r.savedIndices[i]);records.push(record);
   if(record.status!=='consistent')return{status:record.status,records};
  }return{status:'consistent',records};
 }
 function nodePass(d){
  const records=[];for(const b of[0,80,160])for(let s=45;s<=53;s++){
   const t=b+s,k=s<=48?4:s<=52?3:2,record={kind:'forward',t,...table(d,P.X[t].slice(0,k),F[s])};
   records.push(record);if(record.status!=='consistent')return{status:record.status,records};
  }
  for(let t=0;t<240;t++){
   const S=lit.fourth[t%12].map(c=>[c%19,Math.floor(c/19)%19,Math.floor(c/361),P.right.rows[t][0]]);
   const record={kind:'inner',t,...table(d,P.X[t].slice(19),S)};records.push(record);
   if(record.status!=='consistent')return{status:record.status,records};
  }return{status:'consistent',records};
 }
 function chargedPass(d){
  const records=[];for(const r of lit.odd){
   const result=support.unconditioned(support.makeRow(P,d,r.t,r.residue)),applied=support.applySupport(d,result);
   records.push({t:r.t,residue:r.residue,variables:result.variables,physicalIndices:result.physicalIndices,applied});
   if(applied.contradiction)return{status:'contradiction',records};
  }return{status:'consistent',records};
 }
 function innerPhysicalPass(d){
  const records=[];for(const r of lit.odd){
   const row={...support.makeRow(P,d,r.t,r.residue),end:new Uint8Array(44).fill(1)};
   assert.equal(row.end.reduce((n,x)=>n+x,0),44);
   const suffixes=r.suffixes.filter(S=>S.every((v,j)=>d[P.X[r.t][19+j]]&(1<<v))),masks=new Map(),branches=[];
   for(const S of suffixes){const branch=support.literalBranch(row,[],S);branches.push({suffix:S,viable:branch.viable});
    for(const {id,mask}of branch.variables)masks.set(id,(masks.get(id)||0)|mask);}
   if(!suffixes.length)return{status:'contradiction',records,row:r.t,reason:'No retained suffix'};
   const result={variables:[...masks].map(([id,mask])=>({id,mask}))},applied=support.applySupport(d,result);
   records.push({t:r.t,suffixes:suffixes.length,branches,variables:result.variables,applied});
   if(applied.contradiction)return{status:'contradiction',records};
  }return{status:'consistent',records};
 }
 function stage(d,folder,name,operation){
  const before=d.slice(),details=operation(),status=details.status??(details.contradiction?'contradiction':'consistent'),changes=delta(before,d);
  const result={name,status,gain:summarize(changes),after:stats(d)};
  write(folder+'/'+name+'-details.json',details);write(folder+'/'+name+'-changes.json',changes);write(folder+'/'+name+'-domains.json',d);
  return result;
 }
 function oldPass(d,folder){
  const stages=[],ops=[
   ['old_temporal',()=>edgePass(d,relations)],
   ['physical_after_temporal',()=>original.propagateJoined(P,d)],
   ['old_forward_inner',()=>nodePass(d)],
   ['physical_after_nodes',()=>original.propagateJoined(P,d)],
   ['old_charged',()=>chargedPass(d)],
   ['physical_after_charged',()=>original.propagateJoined(P,d)],
   ['old_inner_physical',()=>innerPhysicalPass(d)],
   ['physical_final',()=>original.propagateJoined(P,d)]
  ];
  for(const[name,operation]of ops){const result=stage(d,folder,name,operation);stages.push(result);
   if(result.status!=='consistent')return{status:result.status,stages};}
  return{status:'consistent',stages};
 }
 write('original-relations.json',relations);write('refined-relations.json',refined);
 write('restriction-predicates.json',{BAD_TUPLES,VALUE_CUTS,formalStatus:'SOURCE_ONLY_PENDING_CANONICAL_GATE',commit:PINS.restrictionCommit});
 const cases=[],comparisons=[];
 for(const snapshot of['root','cursor']){
  const input=inputArrays[snapshot],expected=PINS[snapshot],inputStats=stats(input);
  for(const k of['sha256','values','xValues','singletons'])assert.equal(inputStats[k],expected[k],snapshot+' '+k);
  assert.equal(inputStats.empty,0);write(snapshot+'/input-domains.json',input);
  write(snapshot+'/baseline-carry-observations.json',[0,80,160].map(b=>{
   const t=b+49,id=P.C[t][3];assert.equal(id,16560+24*t+3);
   return{t,column:3,id,name:P.names[id],mask:input[id],values:values(input[id]),alreadyZero:input[id]===1};
  }));
  const preflightDomains=input.slice(),preflight=oldPass(preflightDomains,snapshot+'/baseline-preflight');
  assert.equal(preflight.status,'consistent');assert.deepStrictEqual(preflightDomains,input,'Saved baseline not closed');
  write(snapshot+'/baseline-preflight/receipt.json',preflight);
  const finalByArm={};
  for(const arm of['value_cuts','tuple_cuts']){
   const d=input.slice(),rounds=[],folder=snapshot+'/'+arm;let status='budget',stationary=false;
   for(let round=0;round<100;round++){
    const before=d.slice(),roundFolder=folder+'/round-'+round;
    const added=stage(d,roundFolder,'new_operator',()=>arm==='value_cuts'?applyValueCuts(d,P):edgePass(d,refined));
    let legacy={status:added.status,stages:[]};if(added.status==='consistent')legacy=oldPass(d,roundFolder);
    const changes=delta(before,d),record={round,newOperator:added,oldClosure:legacy,total:summarize(changes),after:stats(d)};
    rounds.push(record);write(roundFolder+'/receipt.json',record);
    if(legacy.status!=='consistent'){status=legacy.status;break;}
    if(!changes.length&&round>=1){status='fixed_point';stationary=true;break;}
   }
   let oldReclosure=null;if(stationary){
    const before=d.slice();oldReclosure=oldPass(d,folder+'/final-old-reclosure');
    assert.equal(oldReclosure.status,'consistent');assert.deepStrictEqual(d,before,'Final old reclosure changed fixed point');
   }
   const changes=delta(input,d);write(folder+'/after-domains.json',d);write(folder+'/all-changes.json',changes);
   const result={snapshot,arm,status,input:inputStats,final:stats(d),total:summarize(changes),rounds,finalOldReclosure:oldReclosure,
    newSingletons:d.flatMap((m,id)=>count(m)===1&&count(input[id])>1?[{id,name:P.names[id],value:values(m)[0]}]:[]),
    interpretation:'Conditional frozen-input computation; no formal satisfiability or impossibility claim.'};
   cases.push(result);finalByArm[arm]={status,domains:d.slice()};write(folder+'/receipt.json',result);
  }
  const A=finalByArm.value_cuts,B=finalByArm.tuple_cuts;
  if(A.status==='fixed_point'&&B.status==='fixed_point'){
   const extraRemoved=[],tupleOnlyRetained=[];for(let id=0;id<input.length;id++){
    const removed=A.domains[id]&~B.domains[id],retained=B.domains[id]&~A.domains[id];
    if(removed)extraRemoved.push({id,name:P.names[id],before:A.domains[id],after:B.domains[id],removed:values(removed),remaining:values(B.domains[id])});
    if(retained)tupleOnlyRetained.push({id,name:P.names[id],values:values(retained)});
   }
   const result={snapshot,tupleFixedPointSubsetOfValueFixedPoint:!tupleOnlyRetained.length,incremental:summarize(extraRemoved),extraRemoved,tupleOnlyRetained};
   comparisons.push(result);write(snapshot+'/comparison.json',result);
  }else comparisons.push({snapshot,valueStatus:A.status,tupleStatus:B.status,interpretation:'No fixed-point strength comparison.'});
 }
 assert.equal(JSON.stringify(saved),frozenCursor);assert.deepStrictEqual(original.packFrontier(state),saved);
 assert.deepStrictEqual(P.domains,modelDomains);assert.equal(JSON.stringify(relations),frozenRelations);
 assert.equal(sha(fs.readFileSync(path.join(owner,'paired-frontier.json'))),sha(cursorRaw));checkPins();
 const receipt={status:'COMPLETED_CONDITIONAL_PROJECTED_CUT_COMPARISON',runtime:process.version,elapsedMs:Date.now()-begun,pins:PINS,
  relationPins:{original:sha(frozenRelations),refined:sha(JSON.stringify(refined))},usedFrozenFiles:[...usedFrozen.values()],ownerPins,
  formalStatus:'New restrictions were source-only at preparation; all pruning remains conditional until canonical gates pass.',
  scope:{sameBaselinePerArm:true,savedTablesOnly:true,newCensus:false,newReplay:false,allOldOperatorsRetainedInBothArms:true,
   directValueInjectionIntoTupleArm:false,originalPropagatorUnchanged:true,noDFS:true,noSolver:true,noDecisions:true,noNativeClauses:true,noProducerMutation:true,noCursorMutation:true},
  cursor:{nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,next:saved.frames.at(-1).next,
   nextValueUnselected:saved.frames.at(-1).values[saved.frames.at(-1).next],wholeSerializationUnchanged:true},cases,comparisons};
 write('receipt.json',receipt);return receipt;
}
module.exports={run};
// Deliberately no CLI entry point and no invocation.
