#!/usr/bin/env node
'use strict';
// One disposable application control: odd source rows only, 4*11 states.
// No DFS, new alternatives, live cursor writes, even-row product, or generic proof.
const fs=require('fs'),path=require('path'),assert=require('assert');
const {P,state,saved,table,inputs,sha,boundaryAudit,unchanged}=require('./audit.js');
const {relation,propagateJoined}=require('./inputs/row-support.js');
const {jointOddSupport,applySupport}=require('./joint44_support.js');
const {values}=require('./residue_support.js');
const OUT=path.join(__dirname,'results_joint44'),started=Date.now();
function write(n,x){const p=path.join(OUT,n);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,JSON.stringify(x,null,2)+'\n');}
function pc(m){let n=0;for(let b=m;b;b&=b-1)n++;return n;}
function stats(d){
  const out={};function add(g,m){const q=out[g]||(out[g]={variables:0,values:0,singleton:0,nonsingleton:0,zero:0}),n=pc(m);
    q.variables++;q.values+=n;q.singleton+=n===1;q.nonsingleton+=n>1;q.zero+=n===0;}
  d.forEach((m,v)=>{add('all',m);add(P.names[v].split('_')[0].replace(/^const\d+$/,'const'),m);});
  for(let t=0;t<240;t++)for(const v of P.X[t])add(t%2?'x_odd_rows':'x_even_rows',d[v]);
  return out;
}
function changes(a,b){
  const out=[];for(let v=0;v<a.length;v++)if(a[v]!==b[v]){assert.strictEqual(a[v]&b[v],b[v]);
    out.push({variable:v,name:P.names[v],old:a[v],next:b[v],removed:values(a[v]&~b[v])});}
  return out;
}
function summary(xs){
  const r={variables:xs.length,values:0,xEven:0,xOdd:0,groups:{},rows:{}};
  for(const x of xs){const n=x.removed.length,g=x.name.split('_')[0].replace(/^const\d+$/,'const');r.values+=n;r.groups[g]=(r.groups[g]||0)+n;
    if(g==='x'){const t=Number(x.name.split('_')[1]);r.rows[t]=(r.rows[t]||0)+n;if(t%2)r.xOdd+=n;else r.xEven+=n;}}
  return r;
}
function existingHashes(){
  const out={};for(const n of ['control.js','audit.js','residue_support.js','results/receipt.json','results/mapping-audit.json',
    'results/root/round-0-residue.json','results/cursor/round-0-residue.json'])out[n]=sha(fs.readFileSync(path.join(__dirname,n)));
  return out;
}
const standaloneBefore=existingHashes();
function controls(){
  const tables=[relation(false),relation(true)];let cases=0,positive=0,negative=0,models=0,examined=0;
  for(let k=0;k<60;k++){
    const n=1+k%3,d=[],add=m=>{d.push(m);return d.length-1;};
    const X=Array.from({length:n},(_,i)=>add([k%19,(k+5*i+3)%19,(2*k+i+8)%19].reduce((m,v)=>m|(1<<v),0)));
    const C=Array.from({length:n+1},()=>add(3)),H=Array.from({length:n+1},()=>add(3));
    const U=Array.from({length:n},()=>add(1023)),V=Array.from({length:n},()=>add(1023)),Z=Array.from({length:n},()=>add(524287));
    if(k%2===0)d[C[0]]=1<<(k%2);if(k%3===0)d[H[n]]=1<<(k%2);
    if(k%5===0)d[Z[n-1]]=(1<<((2*k)%19))|(1<<((2*k+4)%19));
    const map={t:1,even:false,cells:Array.from({length:n},(_,i)=>[X[i],C[i],U[i],C[i+1],H[i+1],V[i],H[i],Z[i]])};
    const target=k%11,expected=d.map(()=>0);
    let qs=[[]];for(const v of X)qs=qs.flatMap(q=>values(d[v]).map(x=>q.concat([x])));
    let count=0;
    for(const q of qs)for(const l of values(d[C[0]]))for(const h of values(d[H[n]])){
      examined++;
      const a=d.map(()=>0);q.forEach((v,i)=>a[X[i]]=v);a[C[0]]=l;a[H[n]]=h;
      for(let i=0;i<n;i++){const s=q[i]+a[C[i]];a[U[i]]=s%10;a[C[i+1]]=Math.floor(s/10);}
      for(let i=n-1;i>=0;i--){const s=q[i]+a[H[i+1]];a[V[i]]=s%10;a[H[i]]=Math.floor(s/10);}
      for(let i=0;i<n;i++)a[Z[i]]=a[U[i]]+a[V[i]];
      if(q.reduce((s,v,i)=>(s+(i%2?10:1)*v)%11,0)!==target)continue;
      if(a.every((v,i)=>d[i]&(1<<v))){count++;a.forEach((v,i)=>expected[i]|=1<<v);}
    }
    const res=jointOddSupport({K:n,stripTables:tables},d,map,target),actual=d.slice();
    assert.strictEqual(res.status,count?'consistent':'contradiction');
    if(count){applySupport(actual,map,res);assert.deepStrictEqual(actual,expected);positive++;}else negative++;
    cases++;models+=count;
  }
  return{status:'PASS_COMPUTATIONAL',cases,positive,negative,acceptedModels:models,examinedAssignments:examined,
    oracle:'independent complete source normalization with both carry directions and exact alternating charge on finite toy rows'};
}
const receipt={status:'RUNNING_COMPUTATIONAL_ONLY',sourceCommit:'35434c6bac9717442ae5c30a4f0a1375dd28b376',
  tableCommit:'1063d3ac4296d3b24295a47c6081e1ef5acef9f0',inputs,
  runtime:{node:process.version,v8:process.versions.v8,platform:process.platform,arch:process.arch},
  scriptHashes:Object.fromEntries(['joint44_control.js','joint44_support.js','audit.js'].map(n=>[n,sha(fs.readFileSync(path.join(__dirname,n)))])),
  controls:controls(),standaloneBefore,
  scope:'one joint pass over odd source rows t=1,3,...,239, then unchanged propagateJoined only if domains changed',
  stateEncoding:'physical + 4*residue; physical left=l+2*ho, right=lo+2*h; residue from0 to odd_width[t]',
  sourceCoefficientOrder:'X[t][i]=23*t+i, same tuple q increments residue by q at even i and10q at odd i',
  boundaryHandling:'same actual tuple masks and original right_t constraints retained; no assumed new physical state',
  formalStatus:'COMPUTATIONAL ONLY. Standalone coefficient-domain theorem does not certify this joint44 binder or JS implementation.',
  newBranchDecisions:0,noDFS:true,noEven440Query:true,cases:{}};
write('receipt.json',receipt);
function run(name,input){
  const d=input.slice(),rec={input:stats(d),inputHash:sha(Buffer.from(JSON.stringify(d)))};
  const baseline=propagateJoined(P,d);rec.baseline={result:baseline,changes:summary(changes(input,d))};
  assert.strictEqual(baseline.status,'consistent');rec.boundaryBefore=boundaryAudit(d);
  assert.strictEqual(rec.boundaryBefore.scalarTails,240);assert.strictEqual(rec.boundaryBefore.clockOneVLastFixed,120);
  const base=d.slice(),rows=[];let rejected=null;
  for(let t=1;t<240;t+=2){
    const map=P.stripMaps[t];assert.strictEqual(map.even,false);
    const r=jointOddSupport(P,d,map,table.odd_width[t]);rows.push({t,target:table.odd_width[t],...r});
    if(!applySupport(d,map,r)){rejected=t;break;}
  }
  const direct=changes(base,d);rec.direct=summary(direct);rec.jointStatus=rejected===null?'consistent':'contradiction';rec.rejectedRow=rejected;
  rec.afterJoint=stats(d);write(name+'/joint-support.json',{rows,changes:direct});
  if(rejected!==null)rec.status='joint_contradiction';
  else if(!direct.length){rec.physical={status:'skipped_no_domain_changes'};rec.status='consistent_no_change';}
  else{
    const before=d.slice(),physical=propagateJoined(P,d),induced=changes(before,d);
    rec.physical={result:physical,changes:summary(induced)};write(name+'/physical-changes.json',induced);
    rec.status=physical.status==='consistent'?'consistent_after_one_joint_pass':'physical_'+physical.status;
  }
  rec.after=stats(d);rec.total=summary(changes(input,d));rec.finalHash=sha(Buffer.from(JSON.stringify(d)));
  write(name+'/after-domains.json',d);write(name+'/all-domain-changes.json',changes(input,d));
  receipt.cases[name]=rec;write('receipt.json',receipt);
  console.log(JSON.stringify({case:name,status:rec.status,direct:rec.direct,physical:rec.physical,total:rec.total,
    freeBefore:rec.input.all.nonsingleton,freeAfter:rec.after.all.nonsingleton,
    xValuesBefore:rec.input.x.values,xValuesAfter:rec.after.x.values}));
}
try{
  run('root',saved.rootDomains);run('cursor',state.stack.at(-1).domains);unchanged();
  assert.deepStrictEqual(existingHashes(),standaloneBefore);
  receipt.status='COMPLETED_COMPUTATIONAL_JOINT44_APPLICATION_CONTROL_ONLY';receipt.elapsedMilliseconds=Date.now()-started;
  receipt.inputsUnchanged=true;receipt.cursorUnchanged=true;receipt.standaloneControlUnchanged=true;
  receipt.cursor={nodesBefore:saved.nodes,nodesAfter:saved.nodes,failuresBefore:saved.failures,failuresAfter:saved.failures,
    framesBefore:saved.frames.length,framesAfter:saved.frames.length,nextBefore:saved.frames.at(-1).next,nextAfter:saved.frames.at(-1).next,newDecisions:0};
  write('receipt.json',receipt);console.log(JSON.stringify({status:receipt.status,elapsedMilliseconds:receipt.elapsedMilliseconds,unchanged:true}));
}catch(e){receipt.status='CONTROL_ERROR';receipt.error=String(e.stack||e);write('receipt.json',receipt);throw e;}
