#!/usr/bin/env node
'use strict';
// Verified paired-domain application. Original variable IDs and completed DFS regions survive migration.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const {capCSP}=require('./csp.js');
const base=require('./row-support.js');
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const blob=b=>crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex');
const pins={
 csp:'ec1811adda888d0f2542803305cd5d14826c1fdc',
 row:'8aa2b80b467c3747b9b42898fc2844123a5713a9',
 fixture:'08c39e2bc0f395a58018ff723c5a127df241d689',
 table:'8d7fd849fbef674c289e191e1e8a1569c1063034',
 tableCommit:'e19e8d9ca063995ae0c825d13ebc068b53118975',
 theorem:'W20ScalarT240.caps_third_domains',
 run:51531231067
};
function build(){
 if(blob(fs.readFileSync(__dirname+'/csp.js'))!==pins.csp||blob(fs.readFileSync(__dirname+'/row-support.js'))!==pins.row)throw Error('Changed original source');
 const raw=fs.readFileSync(__dirname+'/paired-domains.json');
 if(blob(raw)!==pins.table)throw Error('Changed Lean export');
 const fixtureRaw=fs.readFileSync(path.resolve(__dirname,'../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'));
 if(blob(fixtureRaw)!==pins.fixture)throw Error('Changed original fixture');
 const domains=JSON.parse(raw),fixture=JSON.parse(fixtureRaw);
 if(domains.length!==12||domains.flat().length!==142)throw Error('Wrong phase table');
 const P=capCSP(23,fixture);P.originalConstraints=P.constraints.length;
 for(let t=0;t<P.T;t++){
  const vars=[P.X[t][P.K-3],P.X[t][P.K-2]],table=domains[t%12].map(code=>[code%19,Math.floor(code/19)]);
  if(table.some(a=>a.some(x=>x<0||x>18)))throw Error('Invalid pair coordinate');
  const j=P.constraints.length;P.constraints.push({vars,table,label:'verified_pair_'+t});
  for(const v of vars)P.inc[v].push(j);
 }
 return base.prepareJoined(P);
}
function unpack(saved){
 const {frames,...rest}=saved;let prior=rest.rootDomains;const stack=[];
 for(let k=0;k<frames.length;k++){
  const f=frames[k],d=prior.slice();
  for(const [v,m] of f.delta){if(!Number.isInteger(v)||v<0||v>=d.length||!m||(m&d[v])!==m)throw Error('Bad migrated delta');d[v]=m;}
  const mask=f.values.reduce((m,x)=>m|1<<x,0);
  if(new Set(f.values).size!==f.values.length||(d[f.v]&mask)!==d[f.v]||f.next<0||f.next>f.values.length)throw Error('Bad preserved branch frame');
  if(k){const p=frames[k-1];if(!p.next||d[p.v]!==1<<p.values[p.next-1])throw Error('Bad parent decision');}
  stack.push({v:f.v,values:f.values,next:f.next,domains:d});prior=d;
 }
 return{...rest,stack};
}
function slice(P,state,maxNodes=100000,maxMs=15000){
 if(state.status!=='UNKNOWN')return{status:state.status,newNodes:0};
 const started=Date.now(),before=state.nodes;
 while(state.status==='UNKNOWN'&&state.stack.length&&state.nodes-before<maxNodes&&Date.now()-started<maxMs){
  const f=state.stack[state.stack.length-1];
  if(f.next>=f.values.length){state.stack.pop();continue;}
  const value=f.values[f.next++];
  if(!(f.domains[f.v]&(1<<value))){state.verifiedCutSkips++;continue;}
  const d=f.domains.slice();d[f.v]=1<<value;state.nodes++;
  const out=base.propagateJoined(P,d,[f.v]);state.constraintEvents+=out.events;state.rowEvents+=out.rowEvents;
  if(out.status==='contradiction'){state.failures++;continue;}
  if(out.status!=='consistent')throw Error('Incomplete propagation cannot advance persistent cursor');
  const child=base.chooseBranch(P,d);
  if(child)state.stack.push(child);else{state.model=d;state.status=base.verifyModel(P,d)?'SAT':'INVALID_MODEL';}
 }
 if(state.status==='UNKNOWN'&&!state.stack.length)state.status='EXHAUSTED_COMPUTATIONAL_ONLY';
 const result={status:state.status,newNodes:state.nodes-before,nodes:state.nodes,failures:state.failures,depth:state.stack.length,elapsedMs:Date.now()-started};
 state.slices++;state.elapsedMs+=result.elapsedMs;return result;
}
function migrate(P,saved){
 if(saved.status!=='UNKNOWN'||saved.version!==1)throw Error('Wrong source frontier');
 const prior=base.unpackFrontier(saved),root=prior.rootDomains.slice(),rootResult=base.propagateJoined(P,root);
 if(rootResult.status!=='consistent')throw Error('Root contradiction requires explicit review');
 const checks=[],stack=[];let parent=root;
 for(let i=0;i<prior.stack.length;i++){
  const f=prior.stack[i],d=f.domains.map((m,v)=>m&parent[v]);
  if(d.some(x=>!x)){checks.push({frame:i,status:'contradiction_from_parent'});break;}
  const result=base.propagateJoined(P,d);
  checks.push({frame:i,...result,originalVariable:f.v,originalValues:f.values,originalNext:f.next});
  if(result.status==='contradiction')break;
  if(result.status!=='consistent')throw Error('Incomplete migration');
  stack.push({...f,domains:d});parent=d;
 }
 const state={...prior,version:2,kind:'W23/T240 original equations plus verified142 paired domains',rootDomains:root,stack,
  initialized:true,verifiedCutSkips:0,paired_table:pins,previous_engine_git_blob:saved.engine_git_blob,
  root_fixed_point_verified_against_reference:false,
  root_reference_scope:'Only the old root received the independent slow-reference comparison; this migration has complete original-plus-pair propagation and roundtrip checks.',
  engine_git_blob:blob(fs.readFileSync(__filename)),original_csp_git_blob:pins.csp,
  migration:{source_nodes:saved.nodes,source_frames:prior.stack.length,preserved_frames:stack.length,preserved_completed_alternatives:true}};
 if(!stack.length)state.status='EXHAUSTED_COMPUTATIONAL_ONLY';
 const packed=base.packFrontier(state);
 if(JSON.stringify(base.packFrontier(unpack(packed)))!==JSON.stringify(packed))throw Error('Migration roundtrip');
 return{packed,checks,rootResult};
}
function save(file,value){fs.writeFileSync(file+'.tmp',JSON.stringify(value)+'\n');fs.renameSync(file+'.tmp',file);}
module.exports={build,unpack,slice,migrate,pins};
if(require.main===module){
 const mode=process.argv[2],P=build(),out=__dirname+'/paired-frontier.json';
 if(mode==='migrate'){
  if(fs.existsSync(out))throw Error('Refuse to overwrite an existing paired frontier');
  const source=fs.readFileSync(__dirname+'/joined-frontier.json'),saved=JSON.parse(source),r=migrate(P,saved);
  r.packed.migration.source_sha256=hash(source);
  save(out,r.packed);
  save(__dirname+'/paired-migration.json',{status:'PASS',...r.packed.migration,pins,rootResult:r.rootResult,frames:r.checks,originalConstraints:P.originalConstraints,totalConstraints:P.constraints.length,engine_sha256:hash(fs.readFileSync(__filename)),target_sha256:hash(fs.readFileSync(out))});
  // The exact pre-migration source remains in commit126d1af2; this local pointer prevents duplicate continuation.
  saved.status='MIGRATED_DO_NOT_RESUME';saved.active_successor='paired-frontier.json';save(__dirname+'/joined-frontier.json',saved);
  console.log(JSON.stringify({status:'MIGRATED',nodes:r.packed.nodes,oldDepth:saved.frames.length,newDepth:r.packed.frames.length}));process.exit(0);
 }
 const saved=JSON.parse(fs.readFileSync(out));
 if(saved.engine_git_blob!==blob(fs.readFileSync(__filename)))throw Error('Changed engine; explicit migration required');
 const state=unpack(saved);
 if(mode==='audit'){
  if(JSON.stringify(base.packFrontier(state))!==JSON.stringify(saved))throw Error('Frontier roundtrip');
  console.log(JSON.stringify({status:'PASS',nodes:state.nodes,frames:state.stack.length,pins}));process.exit(0);
 }
 if(mode!=='run')throw Error('Expected migrate, audit, run');
 const result=slice(P,state,Number(process.argv[4]||100000),Number(process.argv[3]||15000));save(out,base.packFrontier(state));
 if(state.model)save(__dirname+'/paired-model.json',{status:state.status,base:10,period:240,width:23,clock:[1,0],mask:[1,0,0,0],right_word:[8],junction:P.X.map(row=>row.map(v=>Math.log2(state.model[v]))),validation_status:'PENDING_ORIGINAL_INTEGER_AND_LEAN'});
 console.log(JSON.stringify(result));
}
