#!/usr/bin/env node
'use strict';
// Exact original-table construction with reused whole-strip support.
// Implementation controls are computational; any final candidate still needs the Lean return proof.
const {capCSP,propagate}=require('./csp.js');

function relation(even) {
 const rows=[];
 for(let q=0;q<19;q++)for(let l=0;l<2;l++)for(let h=0;h<2;h++){
  const d=(q+l)%10,lo=Math.floor((q+l)/10),e=(q+h)%10,ho=Math.floor((q+h)/10);
  if(even) for(let p=0;p<10;p++) rows.push({values:[q,l,d,lo,h,e,ho,p,d+p],left:l+2*ho+4*p,right:lo+2*h+4*e});
  else rows.push({values:[q,l,d,lo,h,e,ho,d+e],left:l+2*ho,right:lo+2*h});
 }
 return rows;
}

function supportMaps(P){
 const maps=[];
 for(let t=0;t<P.T;t++){
  const cells=[],even=t%2===0;
  for(let i=0;i<P.K;i++){
   const k=t*(3*P.K+1)+3*i,low=P.constraints[k],high=P.constraints[k+1],sum=P.constraints[k+2];
   if(low.label!==`low_${t}_${i}`||high.label!==`high_${t}_${i}`||sum.label!==`sum_${t}_${i}`)throw Error('label map');
   if(low.vars[0]!==high.vars[0]||low.vars[2]!==sum.vars[0]||(!even&&high.vars[2]!==sum.vars[1]))throw Error('shared map');
   const ids=[low.vars[0],low.vars[1],low.vars[2],low.vars[3],high.vars[1],high.vars[2],high.vars[3],...(even?[sum.vars[1]]:[]),sum.vars[2]];
   cells.push(ids);
   if(i&& (cells[i-1][3]!==ids[1]||cells[i-1][4]!==ids[6]||(even&&cells[i-1][5]!==ids[7])))throw Error('state adjacency');
  }
  maps.push({t,even,cells});
 }
 return maps;
}

function rowSupport(P, domains, maps, tables) {
 let removed=0,changedVariables=0,acceptedTuples=0;
 for(const map of maps){
  const table=tables[map.even?1:0],n=P.K,states=map.even?40:4;
  const active=map.cells.map(ids=>table.filter(r=>ids.every((v,k)=>(domains[v]&(1<<r.values[k]))!==0)));
  const forward=Array.from({length:n+1},()=>new Uint8Array(states));
  const backward=Array.from({length:n+1},()=>new Uint8Array(states));
  // Every actual boundary state is retained; the original scalar guards remain in P.
  forward[0].fill(1);backward[n].fill(1);
  for(let i=0;i<n;i++) for(const r of active[i]) if(forward[i][r.left]) forward[i+1][r.right]=1;
  if(!forward[n].some(Boolean))return{status:'contradiction',phase:map.t,removed,changedVariables};
  for(let i=n-1;i>=0;i--)for(const r of active[i])if(backward[i+1][r.right])backward[i][r.left]=1;
  for(let i=0;i<n;i++){
   const ids=map.cells[i],supports=ids.map(()=>0);
   for(const r of active[i])if(forward[i][r.left]&&backward[i+1][r.right]){acceptedTuples++;r.values.forEach((x,k)=>supports[k]|=1<<x);}
   for(let k=0;k<ids.length;k++){
    const v=ids[k],old=domains[v],next=old&supports[k];
    if(!next)return{status:'contradiction',phase:map.t,column:i,variable:P.names[v],removed,changedVariables};
    if(next!==old){for(let b=old^next;b;b&=b-1)removed++;domains[v]=next;changedVariables++;}
   }
  }
 }
 return{status:'consistent',removed,changedVariables,acceptedTuples};
}

function stabilize(P,d,maps,tables,propagate,maxRounds=100) {
 const rounds=[];
 for(let r=0;r<maxRounds;r++){
  const p=propagate(P,d);
  if(p.status!=='consistent')return{status:p.status,original:p,rounds};
  const s=rowSupport(P,d,maps,tables);rounds.push({original:p,strip:s});
  if(s.status!=='consistent')return{status:s.status,rounds};
  if(!s.changedVariables)return{status:'consistent',rounds};
 }
 return{status:'round_budget',rounds};
}

function prepareJoined(P) {
 P.stripMaps=supportMaps(P);P.stripTables=[relation(false),relation(true)];
 P.stripInc=Array.from({length:P.domains.length},()=>[]);
 for(const m of P.stripMaps){const vars=new Set(m.cells.flat());for(const v of vars)P.stripInc[v].push(m.t);}
 return P;
}

function pruneStrip(P,d,map,update) {
 const table=P.stripTables[map.even?1:0],n=P.K,states=map.even?40:4;
 const active=map.cells.map(ids=>table.filter(r=>ids.every((v,k)=>(d[v]&(1<<r.values[k]))!==0)));
 const forward=Array.from({length:n+1},()=>new Uint8Array(states)),backward=Array.from({length:n+1},()=>new Uint8Array(states));
 forward[0].fill(1);backward[n].fill(1);
 for(let i=0;i<n;i++)for(const r of active[i])if(forward[i][r.left])forward[i+1][r.right]=1;
 if(!forward[n].some(Boolean))return false;
 for(let i=n-1;i>=0;i--)for(const r of active[i])if(backward[i+1][r.right])backward[i][r.left]=1;
 for(let i=0;i<n;i++){
  const ids=map.cells[i],supports=ids.map(()=>0);
  for(const r of active[i])if(forward[i][r.left]&&backward[i+1][r.right])for(let k=0;k<ids.length;k++)supports[k]|=1<<r.values[k];
  for(let k=0;k<ids.length;k++){const v=ids[k],next=d[v]&supports[k];if(!next)return false;if(next!==d[v])update(v,next);}
 }
 return true;
}

function propagateJoined(P,d,changed=null,maxEvents=10000000) {
 const qc=[],qr=[],inC=new Uint8Array(P.constraints.length),inR=new Uint8Array(P.T);
 let hc=0,hr=0,events=0,rowEvents=0,changes=0;
 function addC(c){if(!inC[c]){inC[c]=1;qc.push(c);}}
 function addR(r){if(!inR[r]){inR[r]=1;qr.push(r);}}
 function touch(v){for(const c of P.inc[v])addC(c);for(const r of P.stripInc[v])addR(r);}
 function update(v,next){d[v]=next;changes++;touch(v);}
 if(changed===null){for(let c=0;c<P.constraints.length;c++)addC(c);for(let r=0;r<P.T;r++)addR(r);}else changed.forEach(touch);
 while(hc<qc.length||hr<qr.length){
  if(++events>maxEvents)return{status:'budget',events,rowEvents,changes};
  if(hc<qc.length){
   const j=qc[hc++];inC[j]=0;const c=P.constraints[j],sup=c.vars.map(()=>0);
   for(const tuple of c.table){let ok=true;for(let k=0;k<c.vars.length;k++)if(!(d[c.vars[k]]&(1<<tuple[k]))){ok=false;break;}if(ok)for(let k=0;k<c.vars.length;k++)sup[k]|=1<<tuple[k];}
   for(let k=0;k<c.vars.length;k++){const v=c.vars[k],next=d[v]&sup[k];if(!next)return{status:'contradiction',events,rowEvents,changes,constraint:j};if(next!==d[v])update(v,next);}
  }else{
   const r=qr[hr++];inR[r]=0;rowEvents++;
   if(!pruneStrip(P,d,P.stripMaps[r],update))return{status:'contradiction',events,rowEvents,changes,row:r};
  }
 }
 return{status:'consistent',events,rowEvents,changes};
}

function stripControl(tables) {
 let seed=4363240;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
 const valList=(m,max)=>Array.from({length:max},(_,i)=>i).filter(i=>m&(1<<i));
 let cases=0,positive=0,negative=0,totalModels=0;
 for(let test=0;test<64;test++){
  const n=1+test%3,even=!!(test%2),d=[],make=(m)=>{d.push(m);return d.length-1;};
  const X=Array.from({length:n},()=>make(0)),C=Array.from({length:n+1},()=>make(3)),H=Array.from({length:n+1},()=>make(3));
  const U=Array.from({length:n},()=>make(1023)),V=Array.from({length:n},()=>make(1023)),Z=Array.from({length:n},()=>make(524287)),pad=make(1023);
  for(const v of X){const xs=new Set([rand(19),rand(19),rand(19)]);d[v]=[...xs].reduce((a,x)=>a|(1<<x),0);}
  for(const v of [...U,...V])if(rand(3)===0)d[v]=(1<<rand(10))|(1<<rand(10))|(1<<rand(10));
  for(const v of Z)if(rand(3)===0)d[v]=(1<<rand(19))|(1<<rand(19))|(1<<rand(19));
  if(rand(2))d[C[0]]=1<<rand(2);if(rand(2))d[H[n]]=1<<rand(2);
  if(even&&rand(2))d[pad]=(1<<rand(10))|(1<<rand(10));
  const cells=Array.from({length:n},(_,i)=>[X[i],C[i],U[i],C[i+1],H[i+1],V[i],H[i],...(even?[i?V[i-1]:pad]:[]),Z[i]]);
  const expected=d.map(()=>0);let models=0;
  function testSource(q){
   for(const l0 of valList(d[C[0]],2))for(const hn of valList(d[H[n]],2))for(const p0 of (even?valList(d[pad],10):[0])){
    const a=Array(d.length).fill(0);q.forEach((x,i)=>a[X[i]]=x);a[C[0]]=l0;a[H[n]]=hn;a[pad]=p0;
    for(let i=0;i<n;i++){const s=q[i]+a[C[i]];a[U[i]]=s%10;a[C[i+1]]=Math.floor(s/10);}
    for(let i=n-1;i>=0;i--){const s=q[i]+a[H[i+1]];a[V[i]]=s%10;a[H[i]]=Math.floor(s/10);}
    for(let i=0;i<n;i++)a[Z[i]]=a[U[i]]+(even?(i?a[V[i-1]]:p0):a[V[i]]);
    const used=[...new Set(cells.flat())];
    if(used.every(v=>d[v]&(1<<a[v]))){models++;for(const v of used)expected[v]|=1<<a[v];}
   }
  }
  function enumerate(q){if(q.length===n)return testSource(q);for(const x of valList(d[X[q.length]],19))enumerate(q.concat([x]));}
  enumerate([]);
  const actual=d.slice(),P={K:n,stripTables:tables};const ok=pruneStrip(P,actual,{even,cells},(v,x)=>actual[v]=x);
  if((models>0)!==ok)throw Error("control status "+test);
  if(ok){for(const v of new Set(cells.flat()))if(actual[v]!==expected[v])throw Error("control domain "+test+" "+v);positive++;}else negative++;
  cases++;totalModels+=models;
 }
 return{status:'PASS',cases,positive,negative,totalModels,oracle:'independent complete source normalization and boundary enumeration'};
}

function chooseBranch(P,d) {
 const count=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
 let v=-1,best=100;
 const groups=[P.X[0],P.X.flat(),d.map((_,i)=>i)];
 for(const group of groups){for(const x of group){const n=count(d[x]);if(n>1&&n<best){v=x;best=n;if(n===2)break;}}if(v>=0)break;}
 if(v<0)return null;
 const values=[];for(let x=0;x<19;x++)if(d[v]&(1<<x))values.push(x);
 const m=/^x_(\d+)_(\d+)$/.exec(P.names[v]);
 if(m){const t=Number(m[1]),i=Number(m[2]),preferred=i<P.K/2?P.left.rows[t][(P.cuts[t]+i)%20]:P.right.rows[t][0];if(values.includes(preferred)){values.splice(values.indexOf(preferred),1);values.unshift(preferred);}}
 return{v,values,next:0,domains:d};
}

function verifyModel(P,d) {
 if(d.some(x=>!x||(x&(x-1))))return false;
 const values=d.map(x=>Math.log2(x));
 return P.constraints.every(c=>c.table.some(tuple=>tuple.every((x,k)=>x===values[c.vars[k]])));
}

function joinedSearchSlice(P,state,maxNodes=1000,maxMs=15000){
 if(state.status!=='UNKNOWN')return{status:state.status,newNodes:0};
 const started=Date.now(),before=state.nodes;
 if(!state.initialized){const f=chooseBranch(P,state.rootDomains);state.initialized=true;if(f)state.stack.push(f);else{state.status=verifyModel(P,state.rootDomains)?'SAT':'INVALID_MODEL';state.model=state.rootDomains;}}
 while(state.status==='UNKNOWN'&&state.stack.length&&state.nodes-before<maxNodes&&Date.now()-started<maxMs){
  const f=state.stack[state.stack.length-1];
  if(f.next>=f.values.length){state.stack.pop();continue;}
  const value=f.values[f.next++],d=f.domains.slice();d[f.v]=1<<value;state.nodes++;
  const outcome=propagateJoined(P,d,[f.v]);state.constraintEvents+=outcome.events;state.rowEvents+=outcome.rowEvents;
  if(outcome.status==='contradiction'){state.failures++;continue;}
  if(outcome.status!=='consistent')throw Error('Unexpected incomplete propagation; cursor must not be advanced');
  const child=chooseBranch(P,d);
  if(child)state.stack.push(child);else{state.model=d;state.status=verifyModel(P,d)?'SAT':'INVALID_MODEL';}
 }
 if(state.status==='UNKNOWN'&&state.initialized&&!state.stack.length)state.status='EXHAUSTED_COMPUTATIONAL_ONLY';
 const result={status:state.status,newNodes:state.nodes-before,nodes:state.nodes,failures:state.failures,depth:state.stack.length,elapsedMs:Date.now()-started};
 state.slices++;state.elapsedMs+=result.elapsedMs;return result;
}

function packFrontier(state) {
 let prior=state.rootDomains;
 const frames=state.stack.map(f=>{const delta=[];for(let i=0;i<f.domains.length;i++)if(f.domains[i]!==prior[i])delta.push([i,f.domains[i]]);prior=f.domains;return{v:f.v,values:f.values,next:f.next,delta};});
 const {stack,...rest}=state;return{...rest,frames};
}

function unpackFrontier(saved) {
 const {frames,...rest}=saved;let prior=rest.rootDomains;const stack=[];
 for(let k=0;k<frames.length;k++){
  const f=frames[k],d=prior.slice();
  for(const [v,mask]of f.delta){if(!Number.isInteger(v)||v<0||v>=d.length||!mask||(mask&d[v])!==mask)throw Error('Invalid frontier delta');d[v]=mask;}
  const mask=f.values.reduce((a,x)=>a|(1<<x),0);
  if(mask!==d[f.v]||f.next<0||f.next>f.values.length)throw Error('Invalid branch frame');
  if(k){const p=frames[k-1];if(!p.next||d[p.v]!==1<<p.values[p.next-1])throw Error('Invalid parent decision');}
  stack.push({v:f.v,values:f.values,next:f.next,domains:d});prior=d;
 }
 return{...rest,stack};
}

module.exports={relation,supportMaps,rowSupport,stabilize,prepareJoined,pruneStrip,propagateJoined,stripControl,chooseBranch,verifyModel,joinedSearchSlice,packFrontier,unpackFrontier};
if(require.main===module){
 const fs=require('fs'),path=require('path'),crypto=require('crypto');
 const mode=process.argv[2]||'control';
 const tables=[relation(false),relation(true)];
 if(mode==='control'){console.log(JSON.stringify(stripControl(tables)));process.exit(0);}
 const fixture=JSON.parse(fs.readFileSync(path.resolve(__dirname,'../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'),'utf8'));
 const P=prepareJoined(capCSP(23,fixture));
 const filename=path.join(__dirname,'joined-frontier.json'),saved=JSON.parse(fs.readFileSync(filename,'utf8'));
 const blob=f=>{const b=fs.readFileSync(f);return crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex');};
 if(blob(__filename)!==saved.engine_git_blob||blob(path.join(__dirname,'csp.js'))!==saved.original_csp_git_blob)throw Error('Source pin mismatch; do not resume with a changed propagator.');
 const state=unpackFrontier(saved);
 if(mode==='audit'){
  const original=packFrontier(state);
  if(JSON.stringify(original)!==JSON.stringify(saved))throw Error('Frontier roundtrip mismatch');
  console.log(JSON.stringify({status:'PASS',nodes:state.nodes,frames:state.stack.length}));
  process.exit(0);
 }
 if(mode!=='run')throw Error('Expected control, audit, or run');
 const maxMs=Number(process.argv[3]||15000),maxNodes=Number(process.argv[4]||1000);
 const result=joinedSearchSlice(P,state,maxNodes,maxMs),next=packFrontier(state);
 fs.writeFileSync(filename+'.tmp',JSON.stringify(next)+'\n');fs.renameSync(filename+'.tmp',filename);
 if(state.model){
  const model={status:state.status,base:10,period:240,width:23,clock:[1,0],mask:[1,0,0,0],right_word:[8],left_word:fixture.left_rows[0],junction:P.X.map(row=>row.map(v=>Math.log2(state.model[v]))),validation_status:'PENDING_ORIGINAL_INTEGER_AND_LEAN'};
  fs.writeFileSync(path.join(__dirname,'joined-model.json'),JSON.stringify(model,null,2)+'\n');
 }
 console.log(JSON.stringify(result));
}
