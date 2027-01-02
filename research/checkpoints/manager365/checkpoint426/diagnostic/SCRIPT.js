function run(input) {
 "use strict";
 const names=["w","v","u","p","h","g","e","a","b"];
 const modes=[1,0,0,1,0,1,0,0,0];
 const limits=input.limits, startedAt=Date.now();
 const count={initial_controls:0,distinct_states:0,expanded_states:0,transition_candidates:0,terminal_candidates:0,candidate_generators:0,valid_generated_cells:0,duplicate_targets:0,valid_terminal_blocks:0};
 let stop=null,witness=null,currentExpansion=null;
 const nodes=[],seen=new Map(),queue=[];
 let head=0;
 const clone=x=>JSON.parse(JSON.stringify(x));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const mk=(overflow,low,high,delay,started=true)=>({overflow,low,high,delay,started});
 const floor=x=>Math.floor(x/10);
 const emit=(s,q,b)=>s.overflow===0?(q+s.low)%10+(q+b)%10:(q+s.low)%10+Math.max(0,s.delay);
 const nextState=(s,q,b)=>mk(s.overflow,floor(q+s.low),b,s.overflow===0?-1:(q+b)%10);
 const transition=(s,q,t)=>Number.isInteger(q)&&q>=0&&q<=18&&(s.started||q>0)&&t.high>=0&&t.high<=1&&floor(q+t.high)===s.high&&eq(t,nextState(s,q,t.high));
 const originalCell=(s,q,t,y)=>transition(s,q,t)&&emit(s,q,t.high)===y;
 const terminal=(s,c)=>(s.started||(c??0)>0)&&(c===null?s.low===s.high:Number.isInteger(c)&&c>=0&&c<=18&&c%2===0&&floor(c+s.low)===s.high);
 const terminalExtra=(s,c)=>s.overflow===0||c===null?null:(c+s.low)%10+Math.max(0,s.delay);
 const terminalCenter=(s,c)=>s.overflow===0?(c===null?null:2*((c+s.low)%10)):(c===null?2*Math.max(0,s.delay):null);
 const link=(s,c,extra,center)=>terminal(s,c)&&terminalExtra(s,c)===extra&&terminalCenter(s,c)===center;
 const stateBound=(s,j)=>s.overflow===modes[j]&&s.started===true&&[0,1].includes(s.low)&&[0,1].includes(s.high)&&(modes[j]===0?s.delay===-1:Number.isInteger(s.delay)&&0<=s.delay&&s.delay<=9);
 const bounded=s=>s.length===9&&s.every(stateBound);
 const tick=(f,e,a,b)=>[f[0]||e>=10,f[1]||a>=10,f[2]||b>=10];
 const cut=b=>[
  mk(1,b.tau,b.xi,2-b.tau+b.xi),mk(0,1,0,-1),mk(0,0,0,-1),
  mk(1,1,b.rho,8+b.rho),mk(0,0,1,-1),mk(1,1,1,0),
  mk(0,0,b.epsilon,-1),mk(0,0,b.eta,-1),mk(0,1,b.theta,-1)
 ];
 function guardBudget(){
  if(Date.now()-startedAt>=limits.milliseconds)throw {controlledStop:"time_limit"};
  if(count.candidate_generators>=limits.candidate_generators)throw {controlledStop:"candidate_limit"};
 }
 function consume(kind){guardBudget();count.candidate_generators++;count[kind]++;}
 function drive(s,q,mask){
  const x=[q],next=[],bits=[];
  for(let j=0;j<9;j++){
   const beta=(mask>>j)&1;bits.push(beta);
   if(x[j]>18||floor(x[j]+beta)!==s[j].high)return null;
   next.push(nextState(s[j],x[j],beta));
   x.push(emit(s[j],x[j],beta));
  }
  if(x[9]>9)return null;
  if(!bounded(next))throw Error("generated bounds mismatch");
  return {input:q,bit_mask:mask,bits,labels:x,next};
 }
 function pairNone(s,q){
  const t=nextState(s,q,floor(q+s.low)),out=emit(s,q,t.high);
  if(!originalCell(s,q,t,out)||!terminal(t,null))return null;
  return {t,out};
 }
 function pairCenter(s,q,c){
  const t=nextState(s,q,floor(c+floor(q+s.low))),out=emit(s,q,t.high);
  if(!originalCell(s,q,t,out)||!terminal(t,c))return null;
  return {t,out,extra:terminalExtra(t,c),center:terminalCenter(t,c)};
 }
 function twoPairsNone(s,x,y){
  const low1=floor(x+s.low),low2=floor(y+low1),high2=low2,high1=floor(y+high2);
  const t=nextState(s,x,high1),z=nextState(t,y,high2),out=emit(s,x,high1),extra=emit(t,y,high2);
  if(!originalCell(s,x,t,out)||!originalCell(t,y,z,extra)||!terminal(z,null))return null;
  return {t,z,out,extra};
 }
 function verifyEven(s,f,T){
  const {next:t,labels:x,center:c,after}=T;
  return bounded(t)&&
   link(s[0],null,null,x[1])&&link(s[1],x[1],null,x[2])&&
   link(s[2],x[2],null,x[3])&&link(s[3],x[3],x[4],null)&&
   originalCell(s[4],x[4],t[4],x[5])&&originalCell(s[5],x[5],t[5],x[6])&&
   originalCell(s[6],x[6],t[6],x[7])&&originalCell(s[7],x[7],t[7],x[8])&&
   originalCell(s[8],x[8],t[8],x[9])&&
   link(t[4],null,null,null)&&link(t[5],null,null,c[0])&&
   link(t[6],c[0],null,c[1])&&link(t[7],c[1],null,c[2])&&
   link(t[8],c[2],null,c[3])&&x[9]<=9&&c[3]<=9&&c[3]%2===0&&
   eq(after,tick(tick(f,x[6],x[7],x[8]),c[0],c[1],c[2]));
 }
 function evenCandidate(s,f,unusedW){
  if(!terminal(s[0],null))return null;
  const x=[unusedW],t=clone(s),c=[];
  x[1]=terminalCenter(s[0],null);
  if(!link(s[0],null,null,x[1])||!terminal(s[1],x[1]))return null;
  x[2]=terminalCenter(s[1],x[1]);
  if(!link(s[1],x[1],null,x[2])||!terminal(s[2],x[2]))return null;
  x[3]=terminalCenter(s[2],x[2]);
  if(!link(s[2],x[2],null,x[3])||!terminal(s[3],x[3]))return null;
  x[4]=terminalExtra(s[3],x[3]);
  if(!link(s[3],x[3],x[4],null))return null;
  let r=pairNone(s[4],x[4]);if(!r)return null;t[4]=r.t;x[5]=r.out;
  r=pairNone(s[5],x[5]);if(!r)return null;t[5]=r.t;x[6]=r.out;c[0]=terminalCenter(t[5],null);
  for(let j=6;j<9;j++){r=pairCenter(s[j],x[j],c[j-6]);if(!r)return null;t[j]=r.t;x[j+1]=r.out;c[j-5]=r.center;}
  const T={parity:"even",labels:x,next:t,center:c,after:tick(tick(f,x[6],x[7],x[8]),c[0],c[1],c[2]),inactive_coordinates:"next.w/v/u/p copied only as bounded representatives; terminal predicate imposes no invented transitions on them"};
  return verifyEven(s,f,T)?T:null;
 }
 function verifyOdd(s,f,T){
  const {next:t,final:z,labels:x,h_center:hc,g_center:gc,last,after}=T;
  return bounded(t)&&bounded(z)&&link(s[0],x[0],x[1],null)&&
   names.slice(1).every((_,l)=>{const j=l+1;return originalCell(s[j],x[j],t[j],x[j+1]);})&&
   link(t[1],null,null,null)&&link(t[2],null,null,null)&&link(t[3],null,null,hc)&&
   link(t[4],hc,null,gc)&&link(t[5],gc,last[0],null)&&
   originalCell(t[6],last[0],z[6],last[1])&&originalCell(t[7],last[1],z[7],last[2])&&originalCell(t[8],last[2],z[8],last[3])&&
   link(z[6],null,null,null)&&link(z[7],null,null,null)&&link(z[8],null,null,null)&&
   x[9]<=9&&last[3]<=9&&eq(after,tick(tick(f,x[6],x[7],x[8]),last[0],last[1],last[2]));
 }
 function oddCandidate(s,f,wCenter){
  if(!terminal(s[0],wCenter))return null;
  const x=[wCenter,terminalExtra(s[0],wCenter)],t=clone(s),z=clone(s),last=[];
  let r;
  for(let j=1;j<=3;j++){r=pairNone(s[j],x[j]);if(!r)return null;t[j]=r.t;x[j+1]=r.out;}
  const hc=terminalCenter(t[3],null);
  r=pairCenter(s[4],x[4],hc);if(!r)return null;t[4]=r.t;x[5]=r.out;const gc=r.center;
  r=pairCenter(s[5],x[5],gc);if(!r)return null;t[5]=r.t;x[6]=r.out;last[0]=r.extra;
  for(let j=6;j<=8;j++){r=twoPairsNone(s[j],x[j],last[j-6]);if(!r)return null;t[j]=r.t;z[j]=r.z;x[j+1]=r.out;last[j-5]=r.extra;}
  for(let j=0;j<6;j++)z[j]=clone(t[j]);
  const T={parity:"odd",labels:x,next:t,final:z,h_center:hc,g_center:gc,last,after:tick(tick(f,x[6],x[7],x[8]),last[0],last[1],last[2]),inactive_coordinates:"next.w and final.w/v/u/p/h/g copied only as bounded representatives, with no invented finished-row transitions"};
  return verifyOdd(s,f,T)?T:null;
 }
 function stateKey(s,f,positive){return JSON.stringify([s.map(x=>[x.low,x.high,x.delay]),f,positive]);}
 function makeWitness(id,T){
  const path=[];let cur=id;
  while(cur!==null){path.push(nodes[cur]);cur=nodes[cur].parent;}
  path.reverse();
  const n=3+nodes[id].depth,J=T.parity==="even"?2*n:2*n+1;
  return {terminal_index:n,widths:{w:J,v:J+1,u:J+1,p:J+1,h:J+2,g:J+2,e:J+3,a:J+3,b:J+3,d:J+3},initial_control_id:path[0].initial_control_id,mode_tags:input.initial_controls[path[0].initial_control_id].mode_tags,path:clone(path),terminal:clone(T),verified_literal_terminal:T.parity==="even"?verifyEven(nodes[id].state,nodes[id].flags,T):verifyOdd(nodes[id].state,nodes[id].flags,T),scope:"Necessary finite projection only; no actual196 orbit/clock/minimality or all-width exclusion."};
 }
 function initialPrefixValidation(root){
  const b=root.bits,sigma=0,b2=8+2*b.epsilon+b.eta,betaB2=floor(b2+b.theta);
  const origin=modes.map(h=>mk(h,0,h,h===0?-1:1,false));
  const one=[mk(1,1,sigma,2+sigma),mk(0,0,1,-1),mk(0,0,0,-1),mk(1,1,0,4),mk(0,0,0,-1),mk(1,1,1,1),mk(0,0,0,-1),mk(0,0,0,-1),mk(0,0,1,-1)];
  const two=[mk(1,sigma,b.tau,7-sigma+b.tau),mk(0,1,0,-1),mk(0,0,0,-1),mk(1,0,1,1),mk(0,0,1,-1),mk(1,1,1,2),mk(0,0,0,-1),mk(0,0,0,-1),mk(0,1,betaB2,-1)];
  const labels=[[12,3,7,14,5,10,1,2,4,9],[7+9*sigma,10,0,0,5,11,3,6,12,4+betaB2],[2+9*b.tau,9,9,18,9,9,2,4+b.epsilon,b2,(b2+1)%10+(b2+b.theta)%10]];
  const states=[origin,one,two,root.state],checks=[];
  for(let i=0;i<3;i++)for(let j=0;j<9;j++)checks.push(originalCell(states[i][j],labels[i][j],states[i+1][j],labels[i][j+1]));
  const f=labels.reduce((z,x)=>tick(z,x[6],x[7],x[8]),[false,false,false]);
  return {sigma,states,labels,checks:checks.length,passed:checks.every(Boolean)&&labels.every(x=>x[9]<=9)&&eq(f,[false,false,true]),final_flags:f};
 }
 try {
  if(limits.distinct_states!==2000||limits.candidate_generators!==1000000||limits.milliseconds!==20000)throw Error("unexpected caps");
  if(input.initial_controls.length!==48)throw Error("exact48 initial controls required");
  for(let id=0;id<input.initial_controls.length;id++){
   const r=input.initial_controls[id],s=cut(r.bits),f=[false,false,true];
   if(!eq(s,r.state)||!bounded(s)||![[0,1],[1,0],[1,1]].some(p=>eq(p,[r.bits.epsilon,r.bits.eta])))throw Error("bad cut3 input");
   const key=stateKey(s,f,false);if(seen.has(key))throw Error("duplicate initial control");
   seen.set(key,nodes.length);nodes.push({id:nodes.length,state:s,flags:f,depth:0,parent:null,edge:null,initial_control_id:id});queue.push(nodes.length-1);
  }
  count.initial_controls=48;count.distinct_states=nodes.length;
  search:while(head<queue.length){
   guardBudget();
   const id=queue[head++],node=nodes[id],s=node.state,f=node.flags;
   currentExpansion={node_id:id,input:0,bit_mask:0};
   if(node.depth>0){
    consume("terminal_candidates");
    let T=evenCandidate(s,f,node.edge.labels[0]);
    if(T){count.valid_terminal_blocks++;if(T.after.every(Boolean)){witness=makeWitness(id,T);stop="first_all_three_high_terminal";break search;}}
    for(let c=0;c<=18;c+=2){
     consume("terminal_candidates");T=oddCandidate(s,f,c);
     if(T){count.valid_terminal_blocks++;if(T.after.every(Boolean)){witness=makeWitness(id,T);stop="first_all_three_high_terminal";break search;}}
    }
   }
   for(let q=0;q<=18;q++)for(let mask=0;mask<512;mask++){
    currentExpansion={node_id:id,input:q,bit_mask:mask};
    consume("transition_candidates");const d=drive(s,q,mask);if(!d)continue;
    count.valid_generated_cells++;
    const flags=tick(f,d.labels[6],d.labels[7],d.labels[8]),key=stateKey(d.next,flags,true);
    if(seen.has(key)){count.duplicate_targets++;continue;}
    const nextId=nodes.length;seen.set(key,nextId);
    nodes.push({id:nextId,state:d.next,flags,depth:node.depth+1,parent:id,edge:{input:d.input,bit_mask:d.bit_mask,bits:d.bits,labels:d.labels},initial_control_id:node.initial_control_id});queue.push(nextId);
    count.distinct_states=nodes.length;
    if(nodes.length>=limits.distinct_states)throw {controlledStop:"state_limit"};
   }
   count.expanded_states++;currentExpansion=null;
  }
  if(stop===null)stop="frontier_exhausted";
 }catch(e){if(e&&e.controlledStop)stop=e.controlledStop;else throw e;}
 const elapsed=Date.now()-startedAt;
 let prefix=null;
 if(witness){prefix=initialPrefixValidation(input.initial_controls[witness.initial_control_id]);if(!prefix.passed)throw Error("saved witness prefix validation failed");witness.fixed_sigma_zero_prefix=prefix;}
 return {schema:"KFourNineMapResidualRelation.single-diagnostic.v1",input_identity:input.identity,limits,stop,truncated:["state_limit","candidate_limit","time_limit"].includes(stop),elapsed_ms:elapsed,counters:count,frontier:{queue_head:head,queued_ids:queue.slice(head),current_expansion:currentExpansion},visited:nodes,witness,qualification:"One capped necessary-projection diagnostic; no Lean/native admission. A truncated search proves no exclusion. A reached terminal is not an actual196 witness.",execution:{diagnostic_runs:1,lean:0,native:0,provider:0,parent_replay:0,search_replay:0}};
}