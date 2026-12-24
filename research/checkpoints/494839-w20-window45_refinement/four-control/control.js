#!/usr/bin/env node
'use strict';
// Frozen application control only: no DFS, new decisions, or producer writes.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('assert');
const BASE=process.env.P196_FROZEN_CONTROL||'/dev/shm/p196_494839_w20_mod11_control';
const SOURCE=process.env.P196_PREFIX_SOURCE||'/dev/shm/p196_494839_prefix_window/P196/W20ScalarT240';
const TRIPLE=process.env.P196_TRIPLE_CONTROL||'/dev/shm/p196_494839_prefix_window_control';
const OUT=path.join(__dirname,'results'),started=Date.now(),phases=[45,125,205];
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const {P,state,saved,inputs,unchanged,boundaryAudit}=require(path.join(BASE,'audit.js'));
const {propagateJoined}=require(path.join(BASE,'inputs/row-support.js'));
function write(n,x){const f=path.join(OUT,n);fs.mkdirSync(path.dirname(f),{recursive:true});fs.writeFileSync(f,JSON.stringify(x,null,2)+'\n');}
function pin(p){const b=fs.readFileSync(p);return{path:p,bytes:b.length,sha256:hash(b)};}
function values(m){const a=[];for(let v=0;v<19;v++)if(m&(1<<v))a.push(v);return a;}
function pc(m){let n=0;for(let b=m;b;b&=b-1)n++;return n;}
function stats(d){const out={};function add(g,m){const r=out[g]||(out[g]={variables:0,values:0,singleton:0,nonsingleton:0,zero:0}),n=pc(m);r.variables++;r.values+=n;r.singleton+=n===1;r.nonsingleton+=n>1;r.zero+=n===0;}
 d.forEach((m,v)=>{add('all',m);add(P.names[v].split('_')[0].replace(/^const\d+$/,'const'),m);});return out;}
function changes(a,b){const out=[];for(let v=0;v<a.length;v++)if(a[v]!==b[v]){assert.strictEqual(a[v]&b[v],b[v]);out.push({variable:v,name:P.names[v],old:a[v],next:b[v],removed:values(a[v]&~b[v])});}return out;}
function summary(xs){const r={variables:xs.length,values:0,groups:{},rows:{}};for(const x of xs){const n=x.removed.length,g=x.name.split('_')[0].replace(/^const\d+$/,'const');r.values+=n;r.groups[g]=(r.groups[g]||0)+n;if(g==='x'){const t=x.name.split('_')[1];r.rows[t]=(r.rows[t]||0)+n;}}return r;}
function rows(d){return phases.map(t=>({t,ids:P.X[t].slice(0,4),names:P.X[t].slice(0,4).map(v=>P.names[v]),masks:P.X[t].slice(0,4).map(v=>d[v]),values:P.X[t].slice(0,4).map(v=>values(d[v]))}));}
const leanPath=path.join(SOURCE,'PrefixWindow45.lean');
const match=/^def domain45 : List \(List Nat\) := (\[.*\])$/m.exec(fs.readFileSync(leanPath,'utf8'));assert(match);
const prefixes=JSON.parse(match[1]);assert.strictEqual(prefixes.length,106);assert.strictEqual(new Set(prefixes.map(JSON.stringify)).size,106);
assert(prefixes.every(r=>r.length===4&&r.every(x=>Number.isInteger(x)&&0<=x&&x<=18)));
const pins=[path.join(TRIPLE,'MANIFEST.json'),path.join(TRIPLE,'control.js'),path.join(TRIPLE,'results/receipt.json'),path.join(TRIPLE,'results/root/after-domains.json'),path.join(TRIPLE,'results/cursor/after-domains.json'),leanPath,path.join(SOURCE,'PrefixWindowCaps.lean'),path.join(BASE,'audit.js'),path.join(BASE,'inputs/row-support.js'),path.join(BASE,'inputs/csp.js'),path.join(BASE,'results/receipt.json'),path.join(BASE,'results/root/baseline-domains.json'),path.join(BASE,'results/cursor/baseline-domains.json')].map(pin);
const tripleReceipt=JSON.parse(fs.readFileSync(path.join(TRIPLE,'results/receipt.json'),'utf8'));
assert.strictEqual(tripleReceipt.status,'COMPLETED_COMPUTATIONAL_FROZEN_TRIPLE_APPLICATION_CONTROL_ONLY');
const tripleFinal={};for(const n of ['root','cursor'])tripleFinal[n]=JSON.parse(fs.readFileSync(path.join(TRIPLE,'results',n,'after-domains.json'),'utf8'));
const baselines={};for(const n of ['root','cursor'])baselines[n]=JSON.parse(fs.readFileSync(path.join(BASE,'results',n,'baseline-domains.json'),'utf8'));
assert.deepStrictEqual(baselines.root,saved.rootDomains);assert.deepStrictEqual(baselines.cursor,state.stack.at(-1).domains);
assert.strictEqual(saved.nodes,103);assert.strictEqual(saved.failures,71);assert.strictEqual(saved.frames.length,19);assert.strictEqual(saved.frames.at(-1).next,5);
assert.strictEqual(P.K,23);assert.strictEqual(P.T,240);assert.strictEqual(P.constraints.length,16800);assert.strictEqual(P.domains.length,28096);
for(const t of phases)for(let j=0;j<4;j++){assert.strictEqual(P.X[t][j],23*t+j);assert.strictEqual(P.names[P.X[t][j]],'x_'+t+'_'+j);}
const receipt={status:'RUNNING_COMPUTATIONAL_ONLY',sourceCommit:'35434c6bac9717442ae5c30a4f0a1375dd28b376',formalSourceCommit:'4c7d491d74c898c2ed516db6347c0a9f6c1480ca',
 formalStatus:'Necessary caps_phase45_prefix submitted to parent gate; this JS serializer and propagation application are computational only.',theorem:'W20ScalarT240.PrefixWindow45.caps_phase45_prefix',pins,inputs,scriptPin:pin(__filename),runtime:{node:process.version,v8:process.versions.v8},
 scope:'Alternate the106 necessary four-prefixes on original X[t][0..3] at t45,125,205 with unchanged propagateJoined, using cloned frozen baseline domains, to fixed point.',
 noDFS:true,newBranchDecisions:0,noProducerEdits:true,noLiveCursorAssumption:true,noJoint44Cuts:true,startsFromOriginalBaseline:true,tripleOutputUsedOnlyForComparison:true,cursor:{nodesBefore:103,failuresBefore:71,framesBefore:19,lastNextBefore:5},cases:{}};
write('relation.json',{source:pin(leanPath),definition:'domain45',prefixes,phases,originalCoefficientOrder:true,necessaryWidth:4});write('receipt.json',receipt);
function run(name){const input=baselines[name],d=input.slice(),rec={input:stats(d),inputCompactHash:hash(Buffer.from(JSON.stringify(d))),rowsBefore:rows(d),rounds:[]};
 assert.strictEqual(rec.inputCompactHash,tripleReceipt.cases[name].inputCompactHash);write(name+'/input-domains.json',d);const check=propagateJoined(P,d);assert.strictEqual(check.status,'consistent');assert.deepStrictEqual(d,input,'baseline already physically closed');rec.baselineVerification=check;let status;
 for(let round=0;;round++){
  const before=d.slice(),records=[];let rejected=null;
  for(const t of phases){const ids=P.X[t].slice(0,4),old=ids.map(v=>d[v]),active=prefixes.filter(q=>q.every((x,i)=>old[i]&(1<<x))),support=[0,0,0,0];
   for(const q of active)q.forEach((x,i)=>support[i]|=1<<x);const next=old.map((m,i)=>m&support[i]);records.push({t,ids,names:ids.map(v=>P.names[v]),old,support,next,active});ids.forEach((v,i)=>{d[v]=next[i];});if(!active.length){rejected=t;break;}}
  const direct=changes(before,d),r={round,direct:summary(direct),rejectedRow:rejected};write(name+'/round-'+round+'-table.json',{records,changes:direct});
  if(rejected!==null){r.status='table_contradiction';rec.rounds.push(r);status=r.status;break;}
  if(!direct.length){r.status='no_table_changes';rec.rounds.push(r);status='consistent_fixed_point';break;}
  const prev=d.slice(),physical=propagateJoined(P,d),induced=changes(prev,d);r.physical={result:physical,changes:summary(induced)};write(name+'/round-'+round+'-physical-changes.json',induced);rec.rounds.push(r);receipt.cases[name]=rec;write('receipt.json',receipt);
  if(physical.status!=='consistent'){status='physical_'+physical.status;break;}}
 rec.status=status;rec.after=stats(d);rec.rowsAfter=rows(d);rec.total=summary(changes(input,d));rec.finalCompactHash=hash(Buffer.from(JSON.stringify(d)));
 if(status==='consistent_fixed_point'){const b=boundaryAudit(d);rec.boundaryAfter={scalarTails:b.scalarTails,oddPreTail:b.oddPreTail,clockOneVLastFixed:b.clockOneVLastFixed};}
 const extra=changes(tripleFinal[name],d);rec.additionalToTriple=summary(extra);write(name+'/additional-to-triple.json',extra);
 write(name+'/after-domains.json',d);write(name+'/all-domain-changes.json',changes(input,d));receipt.cases[name]=rec;write('receipt.json',receipt);
 console.log(JSON.stringify({case:name,status,total:rec.total,additionalToTriple:rec.additionalToTriple,rounds:rec.rounds.map(r=>({round:r.round,direct:r.direct,physical:r.physical?.changes})),rowsAfter:rec.rowsAfter}));}
try{run('root');run('cursor');unchanged();assert.deepStrictEqual(pins.map(p=>pin(p.path)),pins);assert.deepStrictEqual(baselines.root,saved.rootDomains);assert.deepStrictEqual(baselines.cursor,state.stack.at(-1).domains);
 receipt.status='COMPLETED_COMPUTATIONAL_FROZEN_FOUR_PREFIX_APPLICATION_CONTROL_ONLY';receipt.inputsUnchanged=true;receipt.frozenBaselinesUnchanged=true;receipt.cursorUnchanged=true;
 Object.assign(receipt.cursor,{nodesAfter:saved.nodes,failuresAfter:saved.failures,framesAfter:saved.frames.length,lastNextAfter:saved.frames.at(-1).next,newBranchDecisions:0});receipt.elapsedMilliseconds=Date.now()-started;write('receipt.json',receipt);
 console.log(JSON.stringify({status:receipt.status,cursor:receipt.cursor,elapsedMilliseconds:receipt.elapsedMilliseconds}));
}catch(e){receipt.status='CONTROL_ERROR';receipt.error=String(e.stack||e);write('receipt.json',receipt);throw e;}
