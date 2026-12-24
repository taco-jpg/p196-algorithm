#!/usr/bin/env node
'use strict';
// Read-only fixed-input GAC control. No search, DFS, branch decisions, or native clauses.
const fs = require('fs'), path = require('path'), crypto = require('crypto');
const sha = x => crypto.createHash('sha256').update(x).digest('hex');
const blob = x => {
  const b = typeof x === 'string' ? Buffer.from(x) : x;
  return crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'), b])).digest('hex');
};
const eq = (a,b,why) => { if (JSON.stringify(a)!==JSON.stringify(b)) throw Error(why); };
const ensure = (p,why) => { if (!p) throw Error(why); };
const count = x => { let n=0; for(let b=x;b;b&=b-1)n++; return n; };
const values = m => Array.from({length:19},(_,i)=>i).filter(i=>m&(1<<i));

function run() {
  const repo = path.resolve(__dirname,'../../..');
  const src = path.join(repo,'research/checkpoints/4363-w20-t240');
  const out = path.join(__dirname,'results');
  const intake = JSON.parse(fs.readFileSync(path.join(__dirname,'INPUTS.json'),'utf8'));
  const read = f => fs.readFileSync(path.join(repo,f));
  const guarded = intake.files.map(f => {
    const b=read(f.path);
    ensure(sha(b)===f.sha256 && blob(b)===f.git_blob,'Retained source mismatch '+f.path);
    return {...f};
  });
  const classifierRaw=fs.readFileSync(path.join(__dirname,'PrefixWindow45.lean.txt'));
  ensure(sha(classifierRaw)===intake.classifier.sha256 &&
    blob(classifierRaw)===intake.classifier.git_blob,'Classifier pin mismatch');
  const classifier=classifierRaw.toString('utf8');
  const manifest=JSON.parse(read('research/checkpoints/4363-w20-t240/receipts/CDCL_INPUT_MANIFEST.json'));
  for(const f of guarded) {
    const name=f.path.startsWith('research/checkpoints/4363-w20-t240/')?
      f.path.slice('research/checkpoints/4363-w20-t240/'.length):null;
    if(name && manifest.files[name])ensure(f.sha256===manifest.files[name],'CDCL manifest mismatch '+name);
  }
  const paired=require(path.join(src,'paired-search.js'));
  const original=require(path.join(src,'row-support.js'));
  const P=paired.build();
  const raw=fs.readFileSync(path.join(src,'paired-frontier.json'));
  const saved=JSON.parse(raw);
  const savedSerialization=JSON.stringify(saved);
  const state=paired.unpack(saved);
  eq(original.packFrontier(state),saved,'Paired frontier roundtrip');
  ensure(P.K===23 && P.T===240 && P.originalConstraints===16800 &&
    P.constraints.length===17040 && P.domains.length===28096,'Model dimensions');
  ensure(saved.nodes===52425 && saved.failures===47464 &&
    saved.frames.length===20 && saved.status==='UNKNOWN','Current cursor identity');
  ensure(sha(raw)==='b9496a35ea3046716709bea5e5fab30de1532dc65f5f8fd6a712264492d9844f','Current cursor bytes');
  ensure(blob(fs.readFileSync(path.join(src,'paired-search.js')))===saved.engine_git_blob,'Engine identity');
  for(let t=0;t<240;t++)for(let i=0;i<23;i++)
    ensure(P.X[t][i]===23*t+i && P.names[P.X[t][i]]==='x_'+t+'_'+i,'Original X coordinate');

  // Reconstruct the retained exporter object in memory, with identical key order.
  // This confirms the fixed native input binding; blockers are not propagated here.
  const rels=[{name:'norm',rows:P.constraints[0].table},{name:'sum',rows:P.constraints[2].table}];
  for(let p=0;p<12;p++)rels.push({name:'w20_pair_'+p,rows:P.constraints[P.originalConstraints+p].table});
  const cons=P.constraints.map((c,j)=>{
    const phase=j<P.originalConstraints?Math.floor(j/(3*P.K+1)):j-P.originalConstraints;
    const rid=c.label.startsWith('low_')||c.label.startsWith('high_')?0:c.label.startsWith('verified_pair_')?2+phase%12:1;
    eq(rels[rid].rows,c.table,'Exporter relation identity');
    return[rid,c.vars,phase,c.label];
  });
  const blockers=[];
  for(let i=0;i<saved.frames.length;i++){
    const f=saved.frames[i],limit=f.next-(i+1<saved.frames.length?1:0);
    ensure(limit>=0,'Completed-prefix limit');
    const prefix=saved.frames.slice(0,i).map(g=>[g.v,g.values[g.next-1]]);
    for(let j=0;j<limit;j++)blockers.push(prefix.concat([[f.v,f.values[j]]]));
  }
  ensure(blockers.length===34,'Completed-prefix count');
  const model={status:'UNTRUSTED_CANDIDATE_PRODUCER_INPUT',dom:saved.rootDomains,rels,cons,names:P.names,X:P.X,blockers,
    metadata:{period:P.T,width:P.K,original_constraints:P.originalConstraints,total_constraints:P.constraints.length,
    frontier_nodes:saved.nodes,frontier_failures:saved.failures,frontier_frames:saved.frames.length,
    frontier_sha256:sha(raw),engine_git_blob:saved.engine_git_blob,pins:paired.pins,
    blocked_prefixes:blockers.length,scope:'Global migrated root domains plus exact completed-prefix blockers; never active-parent-only domains.'}};
  const modelSHA=sha(JSON.stringify(model)+'\n');
  ensure(modelSHA===manifest.files['cdcl-model.json'],'Retained CDCL model SHA mismatch');

  const sizes=[106,66,51,77,33,58,20,38,19],domains={};
  for(let phase=45;phase<=53;phase++){
    const re=new RegExp('^def domain'+phase+' : List \\(List Nat\\) := (\\[.*\\])$','m');
    const match=classifier.match(re);
    ensure(match,'Missing literal domain '+phase);
    const table=JSON.parse(match[1]),arity=phase<=48?4:phase<=52?3:2;
    ensure(table.length===sizes[phase-45],'Literal tuple count '+phase);
    ensure(table.every(tuple=>tuple.length===arity && tuple.every(v=>Number.isInteger(v)&&v>=0&&v<=18)),'Literal tuple arity');
    ensure(new Set(table.map(JSON.stringify)).size===table.length,'Duplicate literal tuple');
    domains[phase]={phase,arity,table};
  }
  const relations=[];
  for(const offset of [0,80,160])for(let phase=45;phase<=53;phase++){
    const d=domains[phase],t=phase+offset,ids=P.X[t].slice(0,d.arity);
    relations.push({phase,t,offset,arity:d.arity,ids,names:ids.map(v=>P.names[v]),table:d.table});
  }
  ensure(new Set(relations.map(r=>r.t)).size===27,'Distinct original rows');
  ensure(new Set(relations.flatMap(r=>r.ids)).size===90,'Distinct observed coordinates');
  fs.mkdirSync(out,{recursive:true});
  const write=(name,data)=>fs.writeFileSync(path.join(out,name),JSON.stringify(data,null,2)+'\n');
  const stats=d=>({values:d.reduce((s,m)=>s+count(m),0),
    xValues:P.X.flat().reduce((s,v)=>s+count(d[v]),0),
    singletonVariables:d.filter(m=>count(m)===1).length,
    emptyVariables:d.filter(m=>m===0).length,sha256:sha(JSON.stringify(d))});
  const deltas=(before,after)=>before.flatMap((old,v)=>old===after[v]?[]:[{
    id:v,name:P.names[v],before:old,after:after[v],removed:values(old&~after[v]),
    remaining:values(after[v])}]);
  const summary=(changes)=>{const byKind={};let removed=0;for(const d of changes){
    const kind=d.name.split('_')[0];removed+=d.removed.length;
    byKind[kind]??={removed:0,variables:0};byKind[kind].removed+=d.removed.length;byKind[kind].variables++;
  }return{removed,variables:changes.length,byKind};};
  write('relations.json',relations);
  const cases=[];
  for(const [name,initial] of [['root',saved.rootDomains],['cursor',state.stack[state.stack.length-1].domains]]){
    const folder=path.join(out,name);fs.mkdirSync(folder,{recursive:true});
    const d=initial.slice(),start=d.slice();
    const baselineResult=original.propagateJoined(P,d);
    ensure(baselineResult.status==='consistent','Saved input not consistent: '+name);
    eq(d,start,'Saved input not already closed: '+name);
    write(name+'/baseline-domains.json',d);
    const rounds=[];
    let completed=false;
    for(let round=0;round<100;round++){
      const tableBefore=d.slice(),records=[];
      let contradiction=false;
      for(const r of relations){
        const before=r.ids.map(v=>d[v]),active=[];
        for(let i=0;i<r.table.length;i++)if(r.table[i].every((v,j)=>d[r.ids[j]]&(1<<v)))active.push(i);
        const supports=r.ids.map(()=>0);
        for(const i of active)r.table[i].forEach((v,j)=>supports[j]|=1<<v);
        r.ids.forEach((v,j)=>d[v]&=supports[j]);
        records.push({phase:r.phase,t:r.t,offset:r.offset,arity:r.arity,ids:r.ids,
          inputMasks:before,activeTupleIndices:active,supportMasks:supports,outputMasks:r.ids.map(v=>d[v])});
        if(r.ids.some(v=>d[v]===0)){contradiction=true;break;}
      }
      const tableChanges=deltas(tableBefore,d);
      write(name+'/round-'+round+'-tables.json',{records,changes:tableChanges,summary:summary(tableChanges)});
      write(name+'/round-'+round+'-after-tables-domains.json',d);
      if(contradiction){rounds.push({round,table:summary(tableChanges),status:'table_contradiction'});completed=true;break;}
      if(!tableChanges.length){rounds.push({round,table:summary(tableChanges),status:'fixed_point'});completed=true;break;}
      const physicalBefore=d.slice(),propagation=original.propagateJoined(P,d);
      const physicalChanges=deltas(physicalBefore,d);
      write(name+'/round-'+round+'-physical-changes.json',physicalChanges);
      write(name+'/round-'+round+'-after-physical-domains.json',d);
      rounds.push({round,table:summary(tableChanges),propagation,physical:summary(physicalChanges)});
      if(propagation.status==='contradiction'){completed=true;break;}
      ensure(propagation.status==='consistent','Incomplete propagation');
    }
    ensure(completed,'Control round bound reached');
    const changes=deltas(start,d);
    write(name+'/after-domains.json',d);write(name+'/all-domain-changes.json',changes);
    cases.push({name,input:stats(start),output:stats(d),baselineResult,rounds,total:summary(changes),
      newSingletons:d.flatMap((m,v)=>count(m)===1&&count(start[v])>1?[{id:v,name:P.names[v],value:values(m)[0]}]:[]),
      contradiction:d.some(m=>m===0)||rounds.some(r=>r.status==='table_contradiction'||r.propagation?.status==='contradiction')});
  }
  ensure(JSON.stringify(saved)===savedSerialization,'Saved object changed');
  eq(original.packFrontier(state),saved,'Unpacked cursor changed');
  for(const f of guarded)ensure(sha(read(f.path))===f.sha256,'Input modified '+f.path);
  ensure(sha(fs.readFileSync(path.join(__dirname,'PrefixWindow45.lean.txt')))===intake.classifier.sha256,'Classifier modified');
  const last=saved.frames[saved.frames.length-1];
  const receipt={
    status:'COMPLETED_READ_ONLY_FIXED_INPUT_CONTROL',
    execution:'Portable Node source; actual runtime recorded separately by execution adapter',
    currentInput:{ref:intake.ref,sourceFiles:guarded,modelSHA256:modelSHA,
      cnfSHA256:manifest.files['remaining.cnf'],mappingSHA256:manifest.files['sat-mapping.json'],
      width:P.K,period:P.T,variables:P.domains.length,originalConstraints:P.originalConstraints,totalConstraints:P.constraints.length,
      blockedPrefixes:blockers.length,pairedTheorem:paired.pins.theorem},
    cursor:{nodes:saved.nodes,failures:saved.failures,frames:saved.frames.length,
      deepestVariable:last.v,deepestName:P.names[last.v],deepestNext:last.next,
      nextUncommittedValue:last.values[last.next],wholeSerializationUnchanged:true,
      scope:'Deepest stored frame before its next alternative; no alternative selected'},
    prefix:{source:intake.classifier,formalStatusAtControl:'PENDING_CANONICAL_GATE',
      relations:relations.length,distinctOriginalRows:27,distinctObservedX:90,
      phases:relations.map(r=>({t:r.t,phase:r.phase,arity:r.arity,tuples:r.table.length}))},
    scope:{originalPropagatorUnchanged:true,pairedTablesUnchanged:true,retainedBlockersBoundButNotPropagated:true,
      nativeClausesOrLearningUsed:false,dfs:false,decisions:false,producerMutations:false,
      old354InputUsed:false,leanOrEncoderEquivalenceClaim:false,
      statement:'Snapshot-specific GAC measurement. It is not a cap witness, UNSAT result, or universal per-variable exclusion.'},
    cases
  };
  write('receipt.json',receipt);
  return receipt;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
