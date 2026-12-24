
function periodicBand(base, word, clock, period) {
  const out={rows:[],low:[],high:[],dl:[],dh:[]}; let w=word.slice(),m=w.length;
  for(let t=0;t<period;t++){
    let c=0; for(let k=0;k<2;k++)for(const x of w)c=Math.floor((x+c)/base);
    const cs=[],u=[]; for(const x of w){cs.push(c);u.push((x+c)%base);c=Math.floor((x+c)/base);}
    if(c!==cs[0])throw Error('low');
    let h=0;for(let k=0;k<2;k++)for(let i=m-1;i>=0;i--)h=Math.floor((w[i]+h)/base);
    const hs=Array(m),v=Array(m);for(let i=m-1;i>=0;i--){v[i]=(w[i]+h)%base;h=Math.floor((w[i]+h)/base);hs[i]=h;}
    out.rows.push(w);out.low.push(cs);out.high.push(hs);out.dl.push(u);out.dh.push(v);
    const g=clock[t%clock.length];w=u.map((x,i)=>x+v[(i-g+m)%m]);
  }
  if(w.some((x,i)=>x!==word[i]))throw Error('period');return out;
}
function capCSP(K, fixture, T=240, shiftPhase=0) {
 const left=periodicBand(10,fixture.left_rows[0],[1,0],T), right=periodicBand(10,[8],[1,0],T);
 const domains=[], names=[], inc=[], constraints=[], consts=new Map();
 function add(n,d){const v=domains.length;domains.push(d);names.push(n);inc.push([]);return v;}
 function fixed(x){if(!consts.has(x))consts.set(x,add('const'+x,1<<x));return consts.get(x);}
 function row(n,t,k,d){return Array.from({length:k},(_,i)=>add(n+'_'+t+'_'+i,d));}
 const X=Array.from({length:T},(_,t)=>row('x',t,K,(1<<19)-1));
 const U=Array.from({length:T},(_,t)=>row('u',t,K,(1<<10)-1));
 const V=Array.from({length:T},(_,t)=>row('v',t,K,(1<<10)-1));
 const C=Array.from({length:T},(_,t)=>row('c',t,K+1,3));
 const H=Array.from({length:T},(_,t)=>row('h',t,K+1,3));
 const norm=[];for(let x=0;x<19;x++)for(let c=0;c<2;c++)norm.push([x,c,(x+c)%10,Math.floor((x+c)/10)]);
 const sum=[];for(let a=0;a<10;a++)for(let b=0;b<10;b++)sum.push([a,b,a+b]);
 function con(vars,table,label){const j=constraints.length;constraints.push({vars,table,label});for(const v of vars)inc[v].push(j);}
 const masks=[],cuts=[0];
 for(let t=0;t<T;t++){masks.push(t%4===shiftPhase?1:0);cuts.push(cuts[t]+masks[t]);}
 for(let t=0;t<T;t++){
   const nt=(t+1)%T,a=masks[t],g=1-t%2,cut=cuts[t]%20;
   domains[C[t][0]]=1<<left.low[t][cut];domains[H[t][0]]=1<<left.high[t][cut];
   domains[C[t][K]]=1<<right.low[t][0];domains[H[t][K]]=1<<right.high[t][0];
   for(let i=0;i<K;i++){
     con([X[t][i],C[t][i],U[t][i],C[t][i+1]],norm,'low_'+t+'_'+i);
     con([X[t][i],H[t][i+1],V[t][i],H[t][i]],norm,'high_'+t+'_'+i);
     const partner=g?(i?V[t][i-1]:fixed(left.dh[t][(cut+19)%20])):V[t][i];
     const target=i>=a?X[nt][i-a]:fixed(left.rows[nt][(cut+i)%20]);
     con([U[t][i],partner,target],sum,'sum_'+t+'_'+i);
   }
   con([fixed(right.dl[t][0]),g?V[t][K-1]:fixed(right.dh[t][0]),a?X[nt][K-1]:fixed(right.rows[nt][0])],sum,'right_'+t);
 }
 return {K,T,domains,names,inc,constraints,X,U,V,C,H,cuts,masks,left,right};
}
function propagate(P,d,initial,maxEvents=10000000){
 const queue=initial?initial.slice():P.constraints.map((_,i)=>i),inQ=new Uint8Array(P.constraints.length);for(const i of queue)inQ[i]=1;
 let head=0,events=0,changes=0;while(head<queue.length){
  if(events++>=maxEvents)return{status:'budget',events,changes,pending:queue.slice(head)};
  const j=queue[head++];inQ[j]=0;const c=P.constraints[j], supports=Array(c.vars.length).fill(0);
  for(const tuple of c.table){let ok=true;for(let k=0;k<c.vars.length;k++)if(!(d[c.vars[k]]&(1<<tuple[k]))){ok=false;break;}if(ok)for(let k=0;k<c.vars.length;k++)supports[k]|=1<<tuple[k];}
  for(let k=0;k<c.vars.length;k++){const v=c.vars[k],next=d[v]&supports[k];if(!next)return{status:'contradiction',events,changes,constraint:j,label:c.label,variable:P.names[v]};if(next!==d[v]){d[v]=next;changes++;for(const h of P.inc[v])if(!inQ[h]){queue.push(h);inQ[h]=1;}}}
 }
 return {status:'consistent',events,changes};
}
function popcount(x){let s=0;while(x){x&=x-1;s++;}return s;}

function solveChunk(P, state, nodeBudget=5000, millis=15000){
 const start=Date.now();let nodes=0; const xvars=P.X.flat();
 function branch(d){let best=-1,bcount=99;for(const v of xvars){const n=popcount(d[v]);if(n>1&&n<bcount){best=v;bcount=n;if(n===2)break;}} if(best<0)return null; const vals=[];for(let k=0;k<19;k++)if(d[best]&(1<<k))vals.push(k); return{d,v:best,vals,at:0};}
 if(!state.stack.length){const f=branch(state.initial);if(!f)return {status:'sat',model:state.initial,nodes:0};state.stack.push(f);}
 while(state.stack.length && nodes<nodeBudget && Date.now()-start<millis){
  const f=state.stack[state.stack.length-1];if(f.at>=f.vals.length){state.stack.pop();continue;}
  const value=f.vals[f.at++], d=f.d.slice();d[f.v]=1<<value;nodes++;state.nodes++;
  const p=propagate(P,d,P.inc[f.v]); if(p.status==='contradiction'){state.failures++;continue;} if(p.status!=='consistent')throw Error('inner budget');
  const next=branch(d);if(!next){state.model=d;return{status:'sat',nodes,total:state.nodes,failures:state.failures,depth:state.stack.length};} state.stack.push(next);
 }
 return{status:state.stack.length?'unknown':'unsat',nodes,total:state.nodes,failures:state.failures,depth:state.stack.length,ms:Date.now()-start};
}

function restore(P, checkpoint) {
 const initial=P.domains.slice(); const r=propagate(P,initial);
 if(r.status!=='consistent')throw Error('initial propagation changed');
 const state={initial,stack:[],nodes:checkpoint.nodes,failures:checkpoint.contradictions};
 let d=initial;
 for(let i=0;i<checkpoint.trail.length;i++){
  const f=checkpoint.trail[i];
  if(!(d[f.v] & f.vals.reduce((a,v)=>a|(1<<v),0)))throw Error('invalid checkpoint domain');
  state.stack.push({d,v:f.v,at:f.at,vals:f.vals});
  if(i+1<checkpoint.trail.length){const child=d.slice();child[f.v]=1<<f.vals[f.at-1];const p=propagate(P,child,P.inc[f.v]);if(p.status!=='consistent')throw Error('checkpoint path contradiction');d=child;}
 }
 return state;
}
if(typeof module!=='undefined')module.exports={periodicBand,capCSP,propagate,solveChunk,restore};
if(typeof require!=='undefined'&&require.main===module){
 const fs=require('fs'),path=require('path');
 const fixture=JSON.parse(fs.readFileSync(path.resolve(__dirname,'../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'),'utf8'));
 const cp=JSON.parse(fs.readFileSync(path.join(__dirname,'checkpoint.json'),'utf8'));
 if(cp.status==='RETIRED_OVERLAP')throw Error('This cursor overlaps P8CentreDepthBound; resume is retired. Active construction width is 23.');
 const P=capCSP(cp.scope.width,fixture),state=restore(P,cp);
 const result=solveChunk(P,state,50000,15000);console.log(JSON.stringify(result));
 cp.nodes=state.nodes;cp.contradictions=state.failures;cp.depth=state.stack.length;
 cp.trail=state.stack.map(f=>({v:f.v,at:f.at,vals:f.vals}));cp.status=result.status.toUpperCase();
 fs.writeFileSync(path.join(__dirname,'checkpoint-next.json'),JSON.stringify(cp,null,2)+'\n');
 if(state.model)fs.writeFileSync(path.join(__dirname,'csp-model.json'),JSON.stringify(P.X.map(row=>row.map(v=>Math.log2(state.model[v]))),null,2));
}
