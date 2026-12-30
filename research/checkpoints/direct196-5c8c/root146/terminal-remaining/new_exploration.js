
function residualInverseToolkit(){
 const d=x=>x%10,c=x=>Math.floor(x/10),fm=new Map(),gm=new Map(),rm=new Map();
 function flat(a,b,rs){const key=JSON.stringify([a,b,rs]);if(fm.has(key))return fm.get(key);if(!rs.length)return[[]];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(q+bp)===b&&d(q+a)+d(q+bp)===r)
   for(const suffix of flat(ap,bp,tail))out.push([q,...suffix]);
  fm.set(key,out);return out;
 }
 function grow(p,a,b,rs){const key=JSON.stringify([p,a,b,rs]);if(gm.has(key))return gm.get(key);if(!rs.length)return[0,1].some(z=>c(p+z)===b)?[[]]:[];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(p+bp)===b&&d(q+a)+d(p+bp)===r)
   for(const suffix of grow(q,ap,bp,tail))out.push([q,...suffix]);
  gm.set(key,out);return out;
 }
 function roots(p){const key=JSON.stringify(p);if(rm.has(key))return rm.get(key);if(!p.length)return[[]];const out=flat(0,0,p).map(q=>q.slice());
  for(let q=0;q<=18;q++)if(d(q)+1===p[0])for(const suffix of grow(q,c(q),1,p.slice(1)))out.push([q,...suffix]);
  const positive=out.filter(q=>q[0]>0);rm.set(key,positive);return positive;
 }
 function layer(ps,cap){const out=[],seen=new Set();for(let i=ps.length-1;i>=0;i--){const r=roots(ps[i]);for(let j=r.length-1;j>=0;j--){const k=JSON.stringify(r[j]);if(!seen.has(k)){seen.add(k);out.push(r[j]);if(out.length>cap)return{status:"STATE_CAP",cap,partial_count:out.length};}}}return{status:"COMPLETE",values:out.reverse()};}
 return {roots,flat,grow,layer};
}
function investigateResiduals(targets,depth,cap){
 const kit=residualInverseToolkit(),results=[];
 for(const target of targets){let ps=[target],layers=[ps],counts=[1],status="DEPTH_LIMIT",seen=new Map(),repeat=null;
  for(let n=1;n<=depth;n++){const next=kit.layer(ps,cap);if(next.status!=="COMPLETE"){status="STATE_CAP";break;}ps=next.values;layers.push(ps);counts.push(ps.length);if(!ps.length){status="EMPTY";break;}const key=JSON.stringify(ps);if(seen.has(key)){repeat={first:seen.get(key),current:n};status="REPEATED_ABSTRACT_LAYER";break;}seen.set(key,n);}
  results.push({target,status,completed_depth:layers.length-1,counts,layers,repeat});
 }
 return {schema:"p196.terminal-two-prefix.bounded-exploration.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",depth_limit:depth,state_cap:cap,results,qualification:"New bounded terminal-aware original-equation calculation only. Surviving states are not actual occurrences. No accepted certificate or forward graph is evaluated."};
}


function continueAfterThirty(prior){
 const kit=residualInverseToolkit(),results=[];
 for(const prev of prior.results){
  const layers=prev.layers.map(x=>x),counts=prev.counts.slice();let ps=layers.at(-1),status="DEPTH_LIMIT",capEncounter=null;
  const end=prev.target[3]===4?50:40;
  for(let n=31;n<=end;n++){
   const next=kit.layer(ps,2000);
   if(next.status!=="COMPLETE"){status="STATE_CAP";capEncounter={attempted_depth:n,...next};break;}
   ps=next.values;layers.push(ps);counts.push(ps.length);
   if(!ps.length){status="EMPTY";break;}
  }
  results.push({...prev,status,completed_depth:layers.length-1,counts,layers,capEncounter});
 }
 return {schema:"p196.terminal-two-prefix.bounded-continuation.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",resumed_from_depth:30,state_cap:2000,results,qualification:"This continues the retained actual depth30 arrays; it does not rerun them. Surviving abstract states are inconclusive."};
}
function continueSecondAfterThirtyThree(previous){
 const kit=residualInverseToolkit(),prior=previous.results[1],added=[],counts=prior.counts.slice();let ps=prior.layers.at(-1),status="DEPTH_LIMIT",capEncounter=null;
 for(let n=34;n<=45;n++){
  const r=kit.layer(ps,5000);
  if(r.status!=="COMPLETE"){status="STATE_CAP";capEncounter={attempted_depth:n,...r};break;}
  ps=r.values;added.push(ps);counts.push(ps.length);
  if(!ps.length){status="EMPTY";break;}
 }
 return {schema:"p196.terminal-two-prefix.second-cap5000-continuation.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",target:prior.target,resumed_after_depth:33,retained_prior_counts:prior.counts,state_cap:5000,depth_limit:45,termination:status,completed_depth:33+added.length,new_layers:added,counts,capEncounter,qualification:"Resumes the exact depth33 layer after the explicitly preserved cap2000 stop. The old layers were not recalculated. A partial capped layer never supplies a certificate or exclusion."};
}
if(typeof module!=="undefined")module.exports={residualInverseToolkit,investigateResiduals,continueAfterThirty,continueSecondAfterThirtyThree};
