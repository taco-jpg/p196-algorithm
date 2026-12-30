'use strict';
// Fixed-input application only: no census, DFS, or producer writes.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('assert');
const BASE='/dev/shm/p196_494839_w20_mod11_control';
const SOURCE='/dev/shm/p196_494839_prefix_window/P196/W20ScalarT240';
const PROFILE='/dev/shm/p196_494839_prefix_profile/P196/W20ScalarT240/PrefixWindowCaps.lean';
const TRIPLE='/dev/shm/p196_494839_prefix_window_control';
const OUT=path.join(__dirname,'results'),started=Date.now(),offsets=[0,80,160];
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const readJSON=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const {P,state,saved,inputs,unchanged,boundaryAudit}=require(path.join(BASE,'audit.js'));
const {propagateJoined,packFrontier}=require(path.join(BASE,'inputs/row-support.js'));
const originalState=JSON.stringify(packFrontier(state)),originalSaved=JSON.stringify(saved);
function write(n,x){const f=path.join(OUT,n);fs.mkdirSync(path.dirname(f),{recursive:true});fs.writeFileSync(f,JSON.stringify(x,null,2)+'\n');}
function pin(p){const b=fs.readFileSync(p);return{path:p,bytes:b.length,sha256:hash(b)};}
function values(m){const a=[];for(let v=0;v<19;v++)if(m&(1<<v))a.push(v);return a;}
function pc(m){let n=0;for(let b=m;b;b&=b-1)n++;return n;}
function stats(d){const out={};function add(g,m){const r=out[g]||(out[g]={variables:0,values:0,singleton:0,nonsingleton:0,zero:0}),n=pc(m);r.variables++;r.values+=n;r.singleton+=n===1;r.nonsingleton+=n>1;r.zero+=n===0;}
 d.forEach((m,v)=>{add('all',m);add(P.names[v].split('_')[0].replace(/^const\d+$/,'const'),m);});return out;}
function changes(a,b){const out=[];for(let v=0;v<a.length;v++)if(a[v]!==b[v]){assert.strictEqual(a[v]&b[v],b[v]);out.push({variable:v,name:P.names[v],old:a[v],next:b[v],removed:values(a[v]&~b[v])});}return out;}
function summary(xs){const r={variables:xs.length,values:0,groups:{},rows:{}};for(const x of xs){const n=x.removed.length,g=x.name.split('_')[0].replace(/^const\d+$/,'const');r.values+=n;r.groups[g]=(r.groups[g]||0)+n;if(g==='x'){const t=x.name.split('_')[1];r.rows[t]=(r.rows[t]||0)+n;}}return r;}
const leanPath=path.join(SOURCE,'PrefixWindow45.lean'),leanPin=pin(leanPath);
assert.strictEqual(leanPin.sha256,'5684a5c76d087e05b0360558995ef7513fd30d336543d925d82843249084ab9c');
const lines=fs.readFileSync(leanPath,'utf8').split('\n'),definitions=[];
for(let phase=45;phase<=53;phase++){
 const prefix=`def domain${phase} : List (List Nat) := `,line=lines.find(s=>s.startsWith(prefix));assert(line);
 const tuples=JSON.parse(line.slice(prefix.length)),arity=phase<=48?4:phase<=52?3:2;
 assert.strictEqual(new Set(tuples.map(q=>JSON.stringify(q))).size,tuples.length);
 assert(tuples.every(q=>q.length===arity&&q.every(v=>Number.isInteger(v)&&0<=v&&v<=18)));
 definitions.push({phase,definition:`domain${phase}`,arity,tuples});
}
const instances=offsets.flatMap(offset=>definitions.map(d=>({...d,offset,t:d.phase+offset})));
assert.strictEqual(instances.length,27);
assert.strictEqual(new Set(instances.map(x=>x.t)).size,27);
function rows(d){return instances.map(x=>{const ids=P.X[x.t].slice(0,x.arity);return{t:x.t,phase:x.phase,offset:x.offset,definition:x.definition,arity:x.arity,ids,names:ids.map(v=>P.names[v]),masks:ids.map(v=>d[v]),values:ids.map(v=>values(d[v]))};});}
const pins=[leanPath,PROFILE,path.join(BASE,'audit.js'),path.join(BASE,'inputs/row-support.js'),
 path.join(BASE,'inputs/csp.js'),path.join(BASE,'results/receipt.json'),
 ...['root','cursor'].map(n=>path.join(BASE,'results',n,'baseline-domains.json')),
 path.join(TRIPLE,'control.js'),path.join(TRIPLE,'results/receipt.json'),
 ...['root','cursor'].map(n=>path.join(TRIPLE,'results',n,'after-domains.json'))].map(pin);
const baselines={};for(const n of ['root','cursor'])baselines[n]=readJSON(path.join(BASE,'results',n,'baseline-domains.json'));
assert.deepStrictEqual(baselines.root,saved.rootDomains);
assert.deepStrictEqual(baselines.cursor,state.stack.at(-1).domains);
assert.deepStrictEqual([saved.nodes,saved.failures,saved.frames.length,saved.frames.at(-1).next],[103,71,19,5]);
assert.deepStrictEqual([P.K,P.T,P.constraints.length,P.domains.length],[23,240,16800,28096]);
for(const x of instances)for(let j=0;j<x.arity;j++){
 assert.strictEqual(P.X[x.t][j],23*x.t+j);assert.strictEqual(P.names[P.X[x.t][j]],`x_${x.t}_${j}`);
}
const receipt={status:'RUNNING_COMPUTATIONAL_ONLY',sourceCommit:'35434c6bac9717442ae5c30a4f0a1375dd28b376',
 formalStatus:'Profile exposure source drafted; parent canonical gate pending. JS table serialization and application are computational only.',
 theorem:'W20ScalarT240.PrefixWindow45.caps_offset_profile',pins,inputs,scriptPin:pin(__filename),runtime:{node:process.version,v8:process.versions.v8},
 scope:'Apply unchanged domains45..53 at offsets0/80/160 to cloned original root/cursor baselines, alternating table filtering and unchanged propagateJoined to fixed point.',
 definitions:definitions.map(({phase,definition,arity,tuples})=>({phase,definition,arity,tupleCount:tuples.length})),tableInstances:27,
 noNewCensus:true,noDFS:true,newBranchDecisions:0,noProducerEdits:true,noLiveProducerCutClaim:true,noJoint44Cuts:true,noCapWitness:true,
 cursor:{nodesBefore:103,failuresBefore:71,framesBefore:19,lastNextBefore:5},cases:{}};
write('relations.json',{source:leanPin,definitions,instances:instances.map(({tuples,...x})=>({...x,ids:P.X[x.t].slice(0,x.arity)})),
 originalCoefficientOrder:true,independentOffsets:true,necessaryWidth:4});
write('receipt.json',receipt);
function run(name){
 const input=baselines[name],d=input.slice(),rec={input:stats(d),inputCompactHash:hash(Buffer.from(JSON.stringify(d))),rowsBefore:rows(d),rounds:[]};
 write(name+'/input-domains.json',d);
 const check=propagateJoined(P,d);assert.strictEqual(check.status,'consistent');assert.deepStrictEqual(d,input);
 rec.baselineVerification=check;let status;
 for(let round=0;;round++){
  const before=d.slice(),records=[];let rejected=null;
  for(const x of instances){
   const ids=P.X[x.t].slice(0,x.arity),old=ids.map(v=>d[v]);
   const active=x.tuples.filter(q=>q.every((value,i)=>old[i]&(1<<value))),support=Array(x.arity).fill(0);
   for(const q of active)q.forEach((value,i)=>support[i]|=1<<value);
   const next=old.map((m,i)=>m&support[i]);
   records.push({t:x.t,phase:x.phase,offset:x.offset,definition:x.definition,arity:x.arity,ids,names:ids.map(v=>P.names[v]),old,support,next,active});
   ids.forEach((v,i)=>{d[v]=next[i];});if(!active.length){rejected=x.t;break;}
  }
  const direct=changes(before,d),r={round,direct:summary(direct),rejectedRow:rejected};
  write(name+'/round-'+round+'-tables.json',{records,changes:direct});
  write(name+'/round-'+round+'-after-tables-domains.json',d);
  if(rejected!==null){r.status='table_contradiction';rec.rounds.push(r);status=r.status;break;}
  if(!direct.length){r.status='no_table_changes';rec.rounds.push(r);status='consistent_fixed_point';break;}
  const prev=d.slice(),physical=propagateJoined(P,d),induced=changes(prev,d);
  r.physical={result:physical,changes:summary(induced)};
  write(name+'/round-'+round+'-physical-changes.json',induced);
  write(name+'/round-'+round+'-after-physical-domains.json',d);
  rec.rounds.push(r);receipt.cases[name]=rec;write('receipt.json',receipt);
  if(physical.status!=='consistent'){status='physical_'+physical.status;break;}
 }
 rec.status=status;rec.after=stats(d);rec.rowsAfter=rows(d);rec.total=summary(changes(input,d));
 rec.finalCompactHash=hash(Buffer.from(JSON.stringify(d)));
 if(status==='consistent_fixed_point'){
  const b=boundaryAudit(d);rec.boundaryAfter={scalarTails:b.scalarTails,oddPreTail:b.oddPreTail,clockOneVLastFixed:b.clockOneVLastFixed};
 }
 write(name+'/after-domains.json',d);write(name+'/all-domain-changes.json',changes(input,d));
 const triple=readJSON(path.join(TRIPLE,'results',name,'after-domains.json'));
 rec.tripleComparison={referenceCompactHash:hash(Buffer.from(JSON.stringify(triple))),
  identicalWholeArray:JSON.stringify(triple)===JSON.stringify(d),
  referenceValues:stats(triple).all.values,profileValues:stats(d).all.values};
 if(status==='consistent_fixed_point'){
  const additional=changes(triple,d);
  rec.tripleComparison.additional=summary(additional);
  write(name+'/additional-vs-triples.json',additional);
 }
 receipt.cases[name]=rec;write('receipt.json',receipt);
 console.log(JSON.stringify({case:name,status,total:rec.total,additionalVsTriples:rec.tripleComparison,
  rounds:rec.rounds.map(r=>({round:r.round,direct:r.direct,physical:r.physical?.changes}))}));
}
try{
 run('root');run('cursor');unchanged();
 assert.deepStrictEqual(pins.map(p=>pin(p.path)),pins);
 assert.deepStrictEqual(baselines.root,saved.rootDomains);
 assert.deepStrictEqual(baselines.cursor,state.stack.at(-1).domains);
 assert.strictEqual(JSON.stringify(packFrontier(state)),originalState);
 assert.strictEqual(JSON.stringify(saved),originalSaved);
 receipt.status='COMPLETED_COMPUTATIONAL_FROZEN_PROFILE_APPLICATION_CONTROL_ONLY';
 receipt.inputsUnchanged=true;receipt.frozenBaselinesUnchanged=true;receipt.tripleControlFilesUnchanged=true;
 receipt.cursorUnchanged=true;receipt.completeCursorSerializationUnchanged=true;
 Object.assign(receipt.cursor,{nodesAfter:saved.nodes,failuresAfter:saved.failures,framesAfter:saved.frames.length,
  lastNextAfter:saved.frames.at(-1).next,newBranchDecisions:0});
 receipt.elapsedMilliseconds=Date.now()-started;write('receipt.json',receipt);
 console.log(JSON.stringify({status:receipt.status,cursor:receipt.cursor,elapsedMilliseconds:receipt.elapsedMilliseconds}));
}catch(e){receipt.status='CONTROL_ERROR';receipt.error=String(e.stack||e);write('receipt.json',receipt);throw e;}
