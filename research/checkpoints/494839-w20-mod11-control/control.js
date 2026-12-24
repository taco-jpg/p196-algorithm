#!/usr/bin/env node
'use strict';
// APPLICATION CONTROL ONLY. No DFS, new branch decision, live input edit, or constructor resume.
const fs=require('fs'),path=require('path'),assert=require('assert');
const {P,state,saved,table,inputs,sha,boundaryAudit,unchanged,audit}=require('./audit.js');
const {propagateJoined}=require('./inputs/row-support.js');
const {rowResidueSupport,values}=require('./residue_support.js');
const OUT=path.join(__dirname,'results'),started=Date.now();
function write(n,x){const p=path.join(OUT,n);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,JSON.stringify(x,null,2)+'\n');}
function pc(m){let n=0;for(let b=m;b;b&=b-1)n++;return n;}
function stats(d){
  const out={};
  function add(g,m){const q=out[g]||(out[g]={variables:0,values:0,singleton:0,nonsingleton:0,zero:0}),n=pc(m);
    q.variables++;q.values+=n;q.singleton+=n===1;q.nonsingleton+=n>1;q.zero+=n===0;}
  d.forEach((m,v)=>{add('all',m);add(P.names[v].split('_')[0].replace(/^const\d+$/,'const'),m);});
  for(let t=0;t<240;t++)for(const v of P.X[t])add(t%2?'x_odd_rows':'x_even_rows',d[v]);
  return out;
}
function changes(a,b){
  const out=[];for(let v=0;v<a.length;v++)if(a[v]!==b[v]){
    assert.strictEqual(a[v]&b[v],b[v]);
    out.push({variable:v,name:P.names[v],old:a[v],next:b[v],removed:values(a[v]&~b[v])});
  }return out;
}
function summary(xs){
  const r={variables:xs.length,values:0,xEven:0,xOdd:0,groups:{},rows:{}};
  for(const x of xs){const n=x.removed.length,g=x.name.split('_')[0].replace(/^const\d+$/,'const');
    r.values+=n;r.groups[g]=(r.groups[g]||0)+n;
    if(g==='x'){const t=Number(x.name.split('_')[1]);r.rows[t]=(r.rows[t]||0)+n;if(t%2)r.xOdd+=n;else r.xEven+=n;}}
  return r;
}
function controls(){
  let count=0,total=0,positive=0,negative=0;
  for(let n=0;n<=4;n++)for(let k=0;k<12;k++){
    const ds=Array.from({length:n},(_,i)=>[...new Set([(k+3*i)%19,(2*k+5*i+1)%19,(7*k+i+2)%19])]);
    const masks=ds.map(xs=>xs.reduce((m,x)=>m|(1<<x),0)),target=(7*k+n)%11;
    let all=[[]];for(const xs of ds)all=all.flatMap(p=>xs.map(v=>p.concat([v])));
    const accepted=all.filter(p=>p.reduce((s,v,i)=>(s+(i%2?10:1)*v)%11,0)===target);
    const expected=ds.map((_,i)=>accepted.reduce((m,p)=>m|(1<<p[i]),0)),r=rowResidueSupport(masks,target);
    assert.strictEqual(r.status,accepted.length?'consistent':'contradiction');assert.deepStrictEqual(r.supported,expected);
    count++;total+=all.length;if(accepted.length)positive++;else negative++;
  }
  return{status:'PASS_COMPUTATIONAL',cases:count,finiteAssignments:total,positive,negative,
    oracle:'finite Cartesian oracle on small synthetic rows only; no actual producer search'};
}
const receipt={status:'RUNNING_COMPUTATIONAL_ONLY',sourceCommit:'35434c6bac9717442ae5c30a4f0a1375dd28b376',
  tableCommit:'1063d3ac4296d3b24295a47c6081e1ef5acef9f0',tablePath:'research/checkpoints/494839-w20-charge/tables.json',
  runtime:{node:process.version,v8:process.versions.v8,platform:process.platform,arch:process.arch},
  scriptHashes:Object.fromEntries(['control.js','audit.js','residue_support.js'].map(f=>[f,sha(fs.readFileSync(path.join(__dirname,f)))])),
  inputs,controls:controls(),noSearch:true,newBranchDecisions:0,
  formalStatus:'COMPUTATIONAL ONLY. Existing generic Paths theorem reused conceptually; W20 row/domain binder and JS-bitmask implementation binding not yet certified together.',
  cases:{}};
write('mapping-audit.json',audit);write('receipt.json',receipt);
function run(name,input){
  const d=input.slice(),rec={input:stats(d),inputHash:sha(Buffer.from(JSON.stringify(d))),rounds:[]};
  write(name+'/input-domains.json',d);
  const baseline=propagateJoined(P,d);
  rec.baseline={result:baseline,changes:summary(changes(input,d)),stats:stats(d)};
  write(name+'/baseline-domains.json',d);write(name+'/baseline-changes.json',changes(input,d));
  assert.strictEqual(baseline.status,'consistent');
  const base=d.slice();rec.boundary=boundaryAudit(d);
  assert.strictEqual(rec.boundary.scalarTails,240);assert.strictEqual(rec.boundary.clockOneVLastFixed,120);
  let status='round_budget';
  for(let round=0;round<64;round++){
    const before=d.slice(),rows=[];let bad=null;
    for(let t=0;t<240;t++){
      const ids=P.X[t],r=rowResidueSupport(ids.map(v=>d[v]),table.odd_width[t]);
      rows.push({t,target:table.odd_width[t],...r});
      if(r.status!=='consistent'){bad=t;break;}
      ids.forEach((v,i)=>{d[v]&=r.supported[i];});
    }
    const direct=changes(before,d),step={round,residueStatus:bad===null?'consistent':'contradiction',direct:summary(direct)};
    write(name+'/round-'+round+'-residue.json',{rows,changes:direct,rejectedRow:bad});
    if(bad!==null){step.rejectedRow=bad;rec.rounds.push(step);status='residue_contradiction';break;}
    if(!direct.length){step.physical={status:'skipped_no_domain_changes'};rec.rounds.push(step);status='consistent_fixed_point';break;}
    const a=d.slice(),physical=propagateJoined(P,d),induced=changes(a,d);
    step.physical={result:physical,changes:summary(induced)};step.after=stats(d);
    write(name+'/round-'+round+'-physical-changes.json',induced);rec.rounds.push(step);
    if(physical.status!=='consistent'){status='physical_'+physical.status;break;}
    assert.strictEqual(boundaryAudit(d).clockOneVLastFixed,120);
  }
  rec.status=status;rec.after=stats(d);rec.total=summary(changes(input,d));rec.additionalToWholeRow=summary(changes(base,d));
  rec.finalHash=sha(Buffer.from(JSON.stringify(d)));
  write(name+'/after-domains.json',d);write(name+'/all-domain-changes.json',changes(input,d));
  receipt.cases[name]=rec;write('receipt.json',receipt);
  console.log(JSON.stringify({case:name,status,baseline:rec.baseline.changes,additional:rec.additionalToWholeRow,
    freeBefore:rec.input.all.nonsingleton,freeAfter:rec.after.all.nonsingleton,
    xValuesBefore:rec.input.x.values,xValuesAfter:rec.after.x.values,rounds:rec.rounds.length}));
}
try{
  run('root',saved.rootDomains);
  run('cursor',state.stack.at(-1).domains);
  unchanged();
  receipt.inputsUnchanged=true;receipt.cursorUnchanged=true;receipt.elapsedMilliseconds=Date.now()-started;
  receipt.cursor={nodesBefore:saved.nodes,nodesAfter:saved.nodes,failuresBefore:saved.failures,failuresAfter:saved.failures,
    framesBefore:saved.frames.length,framesAfter:saved.frames.length,lastNextBefore:saved.frames.at(-1).next,
    lastNextAfter:saved.frames.at(-1).next,newBranchDecisions:0};
  receipt.status='COMPLETED_COMPUTATIONAL_APPLICATION_CONTROL_ONLY';write('receipt.json',receipt);
  console.log(JSON.stringify({status:receipt.status,elapsedMilliseconds:receipt.elapsedMilliseconds,inputsUnchanged:true,cursorUnchanged:true}));
}catch(e){receipt.status='CONTROL_ERROR';receipt.error=String(e.stack||e);write('receipt.json',receipt);throw e;}
