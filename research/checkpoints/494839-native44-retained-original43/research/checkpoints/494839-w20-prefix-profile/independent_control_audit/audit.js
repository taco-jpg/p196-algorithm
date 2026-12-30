'use strict';
// Independent fixed-input replay audit. No producer CLI, DFS, or census.
const fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('assert');
const CONTROL='/dev/shm/p196_494839_prefix_profile_control';
const BASE='/dev/shm/p196_494839_w20_mod11_control';
const TRIPLE='/dev/shm/p196_494839_prefix_window_control';
const LEAN='/dev/shm/p196_494839_prefix_window/P196/W20ScalarT240/PrefixWindow45.lean';
const OUT=__dirname,started=Date.now();
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const blob=b=>crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex');
function pin(p){const b=fs.readFileSync(p);return{path:p,bytes:b.length,sha256:sha(b)};}
function tree(p){return fs.readdirSync(p,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name)).flatMap(x=>x.isDirectory()?tree(path.join(p,x.name)):[path.join(p,x.name)]);}
const receipt=read(path.join(CONTROL,'results/receipt.json'));
assert.strictEqual(receipt.status,'COMPLETED_COMPUTATIONAL_FROZEN_PROFILE_APPLICATION_CONTROL_ONLY');
const guardedPaths=[...new Set([...tree(CONTROL),...tree(path.join(BASE,'inputs')),...tree(TRIPLE),...receipt.pins.map(x=>x.path)])].sort();
const guardedBefore=guardedPaths.map(pin);
for(const p of receipt.pins)assert.deepStrictEqual(pin(p.path),p);
for(const [name,expected]of Object.entries({'csp.js':'ec1811adda888d0f2542803305cd5d14826c1fdc','row-support.js':'8aa2b80b467c3747b9b42898fc2844123a5713a9','joined-frontier.json':'c517d88c4f197113975062ea5fc92b372714985b','w20_scalar_fixture.json':'08c39e2bc0f395a58018ff723c5a127df241d689'}))
 assert.strictEqual(blob(fs.readFileSync(path.join(BASE,'inputs',name))),expected,name);
const {capCSP}=require(path.join(BASE,'inputs/csp.js'));
const {prepareJoined,propagateJoined,unpackFrontier,packFrontier}=require(path.join(BASE,'inputs/row-support.js'));
const saved=read(path.join(BASE,'inputs/joined-frontier.json')),fixture=read(path.join(BASE,'inputs/w20_scalar_fixture.json'));
const state=unpackFrontier(saved),P=prepareJoined(capCSP(23,fixture,240,0));
const packedBefore=JSON.stringify(packFrontier(state)),savedBefore=JSON.stringify(saved);
assert.strictEqual(packedBefore,savedBefore);
assert.deepStrictEqual([saved.nodes,saved.failures,saved.frames.length,saved.frames.at(-1).next],[103,71,19,5]);
assert.deepStrictEqual([P.K,P.T,P.constraints.length,P.domains.length],[23,240,16800,28096]);
const source=fs.readFileSync(LEAN,'utf8');assert.strictEqual(sha(Buffer.from(source)),'5684a5c76d087e05b0360558995ef7513fd30d336543d925d82843249084ab9c');
const definitions=[];const expectedSizes=[106,66,51,77,33,58,20,38,19];
for(let s=45;s<=53;s++){
 const match=new RegExp('^def domain'+s+' : List \\(List Nat\\) := (\\[.*\\])$','m').exec(source);assert(match);
 const tuples=JSON.parse(match[1]),arity=s<49?4:s<53?3:2;assert.strictEqual(tuples.length,expectedSizes[s-45]);
 assert.strictEqual(new Set(tuples.map(x=>JSON.stringify(x))).size,tuples.length);
 assert(tuples.every(q=>q.length===arity&&q.every(v=>Number.isInteger(v)&&v>=0&&v<19)));
 definitions.push({phase:s,definition:'domain'+s,arity,tuples});
}
const instances=[];for(let lap=0;lap<3;lap++)for(const d of definitions){const offset=80*lap,t=offset+d.phase,ids=[];
 for(let j=0;j<d.arity;j++){const v=23*t+j;assert.strictEqual(P.X[t][j],v);assert.strictEqual(P.names[v],'x_'+t+'_'+j);ids.push(v);}
 instances.push({...d,offset,t,ids});}
assert.strictEqual(new Set(instances.map(x=>x.t)).size,27);
assert.strictEqual(new Set(instances.flatMap(x=>x.ids)).size,90);
const rel=read(path.join(CONTROL,'results/relations.json'));assert.deepStrictEqual(rel.definitions,definitions);
assert.deepStrictEqual(rel.instances,instances.map(({tuples,...x})=>x));
const has=(mask,value)=>Math.floor(mask/(2**value))%2===1;
function values(mask){const out=[];for(let v=0;v<19;v++)if(has(mask,v))out.push(v);return out;}
function difference(a,b){const out=[];assert.strictEqual(a.length,b.length);for(let v=0;v<a.length;v++){
 assert.strictEqual(a[v]&b[v],b[v]);if(a[v]!==b[v])out.push({variable:v,name:P.names[v],old:a[v],next:b[v],removed:values(a[v]&~b[v])});}return out;}
function summary(xs){const out={variables:xs.length,values:0,groups:{},rows:{}};for(const x of xs){const n=x.removed.length,parts=x.name.split('_'),g=parts[0].startsWith('const')?'const':parts[0];out.values+=n;out.groups[g]=(out.groups[g]||0)+n;if(g==='x')out.rows[parts[1]]=(out.rows[parts[1]]||0)+n;}return out;}
function rowRecord(item,d){const old=item.ids.map(v=>d[v]),active=[];
 for(const q of item.tuples){let keep=true;for(let j=0;j<item.arity;j++)if(!has(old[j],q[j])){keep=false;break;}if(keep)active.push(q);}
 const support=[];for(let j=0;j<item.arity;j++){let m=0;for(let value=0;value<19;value++)if(active.some(q=>q[j]===value))m+=2**value;support.push(m);}
 const next=old.map((m,j)=>m&support[j]);assert(active.length>0);item.ids.forEach((v,j)=>{d[v]=next[j];});
 const {t,phase,offset,definition,arity,ids}=item;return{t,phase,offset,definition,arity,ids,names:ids.map(v=>P.names[v]),old,support,next,active};}
function checksum(d){return sha(Buffer.from(JSON.stringify(d)));}
const audit={status:'RUNNING_INDEPENDENT_FIXED_INPUT_AUDIT',scope:'Exact existing nine tables on27 independent original rows; no new census or DFS. Formal profile gate pending; no universal per-variable exclusion claimed.',sourceCommit:receipt.sourceCommit,scriptPin:pin(__filename),guardedBefore,
 mapping:{tableInstances:27,distinctOriginalRows:27,distinctOriginalXVariables:90,arityByPhase:definitions.map(({phase,arity,tuples})=>({phase,arity,tuples:tuples.length})),rowIDs:instances.map(({phase,offset,t,arity,ids})=>({phase,offset,t,arity,ids}))},cases:{}};
function save(){fs.writeFileSync(path.join(OUT,'audit-receipt.json'),JSON.stringify(audit,null,2)+'\n');}
save();
try{
 for(const name of ['root','cursor']){
  const input=read(path.join(BASE,'results',name,'baseline-domains.json')),d=input.slice(),owner=receipt.cases[name],folder=path.join(CONTROL,'results',name);
  assert.deepStrictEqual(input,name==='root'?saved.rootDomains:state.stack.at(-1).domains);
  assert.deepStrictEqual(input,read(path.join(folder,'input-domains.json')));assert.strictEqual(checksum(input),owner.inputCompactHash);
  const baseline=propagateJoined(P,d);assert.strictEqual(baseline.status,'consistent');assert.deepStrictEqual(d,input);
  const rounds=[];
  for(let round=0;;round++){
   const before=d.slice(),records=[];for(const item of instances)records.push(rowRecord(item,d));
   const direct=difference(before,d),claimed=read(path.join(folder,'round-'+round+'-tables.json'));
   assert.deepStrictEqual(records,claimed.records);assert.deepStrictEqual(direct,claimed.changes);
   assert.deepStrictEqual(d,read(path.join(folder,'round-'+round+'-after-tables-domains.json')));
   assert.deepStrictEqual(summary(direct),owner.rounds[round].direct);
   const r={round,tableRecordsMatched:27,direct:summary(direct)};
   if(!direct.length){assert.strictEqual(owner.rounds[round].status,'no_table_changes');rounds.push(r);assert.strictEqual(owner.rounds.length,round+1);break;}
   const prev=d.slice(),physical=propagateJoined(P,d),delta=difference(prev,d);
   assert.strictEqual(physical.status,'consistent');assert.deepStrictEqual(physical,owner.rounds[round].physical.result);
   assert.deepStrictEqual(delta,read(path.join(folder,'round-'+round+'-physical-changes.json')));
   assert.deepStrictEqual(d,read(path.join(folder,'round-'+round+'-after-physical-domains.json')));
   assert.deepStrictEqual(summary(delta),owner.rounds[round].physical.changes);r.physical={result:physical,changes:summary(delta)};rounds.push(r);
  }
  assert.deepStrictEqual(d,read(path.join(folder,'after-domains.json')));assert.strictEqual(checksum(d),owner.finalCompactHash);
  const total=difference(input,d),triple=read(path.join(TRIPLE,'results',name,'after-domains.json')),additional=difference(triple,d);
  assert.deepStrictEqual(total,read(path.join(folder,'all-domain-changes.json')));assert.deepStrictEqual(additional,read(path.join(folder,'additional-vs-triples.json')));
  assert.deepStrictEqual(summary(total),owner.total);assert.deepStrictEqual(summary(additional),owner.tripleComparison.additional);
  assert.deepStrictEqual([summary(total).variables,summary(total).values,summary(additional).variables,summary(additional).values],[48,153,42,108]);
  let newSingletons=0;for(let v=0;v<d.length;v++){assert(d[v]>0);if(values(input[v]).length>1&&values(d[v]).length===1)newSingletons++;}assert.strictEqual(newSingletons,0);
  audit.cases[name]={status:'PASS',rounds,total:summary(total),additionalVsTriple:summary(additional),newSingletons,inputCompactHash:checksum(input),finalCompactHash:checksum(d),completeOutputArrayEqual:true,everySavedTableMaskAndTupleEqual:true,everySavedDeltaEqual:true};
  fs.writeFileSync(path.join(OUT,name+'-verified-deltas.json'),JSON.stringify({total,additionalVsTriple:additional},null,2)+'\n');save();
 }
 assert.strictEqual(JSON.stringify(packFrontier(state)),packedBefore);assert.strictEqual(JSON.stringify(saved),savedBefore);
 const guardedAfter=guardedPaths.map(pin);assert.deepStrictEqual(guardedAfter,guardedBefore);
 audit.status='PASS_INDEPENDENT_COMPUTATIONAL_APPLICATION_AUDIT';audit.completeCursorSerializationUnchanged=true;audit.allGuardedFilesUnchanged=true;audit.guardedFiles=guardedPaths.length;
 audit.cursor={nodes:103,failures:71,frames:19,next:5,newDecisions:0};audit.elapsedMilliseconds=Date.now()-started;save();
 console.log(JSON.stringify({status:audit.status,guardedFiles:audit.guardedFiles,mapping:audit.mapping.rowIDs.length,cases:Object.fromEntries(Object.entries(audit.cases).map(([k,v])=>[k,{total:v.total,additional:v.additionalVsTriple,finalHash:v.finalCompactHash}])),cursor:audit.cursor,elapsedMilliseconds:audit.elapsedMilliseconds}));
}catch(e){audit.status='AUDIT_ERROR';audit.error=String(e.stack||e);save();throw e;}
