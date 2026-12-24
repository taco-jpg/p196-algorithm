function neutralPredecessorTraceSupportLibrary(cycle,boundary) {
"use strict";
const WIDTH=20,FULL=(1<<19)-1,NINE=1<<9,ALL=(1n<<40n)-1n,NONE=3n<<38n;
function must(ok,message){if(!ok)throw Error(message);}
function dense(a,n){return Array.isArray(a)&&a.length===n&&Array.from({length:n},(_,i)=>Object.prototype.hasOwnProperty.call(a,i)).every(Boolean);}
function mask(n){return (1n<<BigInt(n))-1n;}
function bigMask(x,n){return typeof x==="bigint"&&x>=0n&&(x&~mask(n))===0n;}
function pin(t,x,w){
 if(t%2!==0)return true;
 if(x===5)return w===8||w===17;
 if(x===7)return w===2||w===11;
 if(x===11)return w===7||w===16;
 if(x===13)return w===1||w===10;
 return true;
}
function option(id){return id<38?{previous:Math.floor(id/2),inlet:id%2}:{previous:null,inlet:id-38};}
function prefixForward(row,inlet){
 const f=Array(WIDTH+1).fill(0);f[0]=1<<inlet;
 for(let j=0;j<WIDTH;j++)for(let c=0;c<2;c++)if(f[j]&(1<<c))
  for(let v=0;v<19;v++)if(row[j]&(1<<v))f[j+1]|=1<<Math.floor((v+c)/10);
 return f;
}
function prefixProject(row,forward,n,exit){
 if(!(forward[n]&(1<<exit)))return null;
 const back=Array(n+1).fill(0),out=Array(n).fill(0);back[n]=1<<exit;
 for(let j=n-1;j>=0;j--)for(let c=0;c<2;c++)for(let v=0;v<19;v++)
  if((row[j]&(1<<v))&&(back[j+1]&(1<<Math.floor((v+c)/10))))back[j]|=1<<c;
 for(let j=0;j<n;j++)for(let c=0;c<2;c++)if(forward[j]&(1<<c))
  for(let v=0;v<19;v++)if((row[j]&(1<<v))&&(back[j+1]&(1<<Math.floor((v+c)/10))))out[j]|=1<<v;
 return out;
}
must(cycle&&typeof cycle.analyzeCycle==="function"&&typeof cycle.boundaryEdge==="function"&&typeof cycle.ids==="function","Missing reviewed cycle library");
must(boundary&&typeof boundary.prepare==="function"&&typeof boundary.rowStateMask==="function","Missing reviewed row support");
/* No original graph is generated. The supplied topology keeps its state
   IDs; each state gets a forty-bit optional-predecessor domain. Actual use
   requires accepted PredecessorTrace, Positive and Entering proofs plus
   exact original frame move/low-inlet/high-prefix-head bindings.
   Arc support remains a necessary relaxation. */
function prepare(graph,moves,lowIn,rootMask,enteringPads){
 const checked=boundary.prepare(graph,rootMask),T=checked.phaseCount;
 must(T>=2&&T%2===0,"Expected even phase count");
 must(dense(moves,T)&&moves.every(x=>x===0||x===1),"Invalid actual move sequence");
 must(dense(lowIn,T)&&lowIn.every(x=>x===0||x===1),"Invalid actual low-inlet sequence");
 must(dense(enteringPads,T)&&enteringPads.every(p=>dense(p,2)&&p.every(x=>Number.isInteger(x)&&x>=0&&x<=9)),"Exact original high-prefix heads required");
 const sizes=checked.sizes.slice(),roots=checked.rootMask,ms=moves.slice(),inputs=lowIn.slice(),pads=enteringPads.map(p=>p.slice());
 const states=graph.states.map(row=>row.map(s=>({run:s.run,defect:s.defect,carry:s.carry})));
 const topology=graph.adjacency.map(row=>row.slice()),relations=new Map();
 function relation(t,s,z){
  const even=t%2===0,zero=z.run===s.run+ms[t];
  const gain=z.run-s.run-ms[t];
  const key=even?"e:"+t+":"+s.defect+":"+s.carry:zero?"o:"+s.defect+":"+s.carry+":"+z.defect:gain>=2?"g:"+s.carry:"g1";
  if(relations.has(key))return relations.get(key);
  const table=Array(40).fill(ALL);
  for(let id=0;id<40;id++){
   const p=option(id),w=p.previous,a=p.inlet;
   if(!even&&!zero){
    if(gain>=2&&(w!==4+10*s.carry||a!==1-s.carry))table[id]=0n;
    continue;
   }
   const into=w===null?a:Math.floor((w+a)/10);
   if(!even&&z.defect!==(s.defect+into)%10+(s.defect+(1-s.carry))%10){table[id]=0n;continue;}
   if(w===null){
    if(even&&ms[t]===0){
     const j=Math.floor((s.defect+1-s.carry)/10),v=(s.defect+inputs[t])%10+pads[t][j];
     table[id]=1n<<BigInt(2*v+inputs[(t+1)%T]);
    }
    continue;
   }
   const v=even?(s.defect+Math.floor((w+a)/10))%10+(w+s.carry)%10:
    (w+a)%10+(w+Math.floor((s.defect+(1-s.carry))/10))%10;
   table[id]=NONE|(3n<<BigInt(2*v));
  }
  relations.set(key,table);return table;
 }
 const edges=topology.map((row,t)=>row.map((targets,u)=>cycle.ids(targets).map(v=>{
  must(cycle.boundaryEdge(t,states[t][u],states[(t+1)%T][v],ms[t]),"Edge violates original boundary relation");
  return {v,relation:relation(t,states[t][u],states[(t+1)%T][v])};
 })));
 function filter(rows,carries,requestedRoots){
  must(dense(rows,T)&&dense(carries,T),"Invalid input phase count");
  must(rows.every(row=>dense(row,WIDTH)),"Expected exactly20 free coefficients per row");
  const selected=requestedRoots===undefined?roots:requestedRoots;
  must(bigMask(selected,sizes[0])&&(selected&~roots)===0n,"Invalid requested roots");
  const current=rows.map((row,t)=>boundary.rowStateMask(row,carries[t],states[t]));
  const zero=()=>({closedRoots:0n,stateMasks:Array(T).fill(0n),predecessorMasks:sizes.map(n=>Array(n).fill(0n)),
   rowMasks:rows.map(()=>Array(WIDTH).fill(0)),carryMasks:Array(T).fill(0),
   edgeMasks:sizes.map(n=>Array(n).fill(0n)),iterations:0,exact_predecessor_cycle_support:false});
  if(current.some(x=>x===0n)||(selected&current[0])===0n)return zero();
  const forward=rows.map((row,t)=>prefixForward(row,inputs[t]));
  const domains=states.map((row,t)=>row.map((s,u)=>{
   if(!(current[t]&(1n<<BigInt(u)))||(t===0&&!(selected&(1n<<BigInt(u)))))return 0n;
   const d=19-s.run;
   if(d===0){
    const a=inputs[t];
    return Math.floor((s.defect+a)/10)===s.carry?1n<<BigInt(38+a):0n;
   }
   let result=0n;
   for(let w=0;w<19;w++)if((rows[t][d-1]&(1<<w))&&pin(t,s.defect,w))
    for(let a=0;a<2;a++)if((forward[t][d-1]&(1<<a))&&
     Math.floor((s.defect+Math.floor((w+a)/10))/10)===s.carry)result|=1n<<BigInt(2*w+a);
   return result;
  }));
  const active=topology.map(row=>row.slice());let iterations=0,answer;
  while(true){
   iterations++;
   if(domains.some(row=>row.every(x=>x===0n)))return {...zero(),iterations};
   const incoming=sizes.map(n=>Array(n).fill(0n)),outgoing=sizes.map(n=>Array(n).fill(0n));
   let changed=false;
   for(let t=0;t<T;t++)for(let u=0;u<sizes[t];u++){
    const sourceIds=cycle.ids(domains[t][u]);
    for(const edge of edges[t][u]){
     const v=edge.v,b=1n<<BigInt(v);if(!(active[t][u]&b))continue;
     const target=domains[(t+1)%T][v];let ss=0n,tt=0n;
     for(const id of sourceIds){const support=edge.relation[id]&target;if(support){ss|=1n<<BigInt(id);tt|=support;}}
     if(!ss){active[t][u]&=~b;changed=true;continue;}
     outgoing[t][u]|=ss;incoming[(t+1)%T][v]|=tt;
    }
   }
   for(let t=0;t<T;t++)for(let u=0;u<sizes[t];u++){
    const next=domains[t][u]&incoming[t][u]&outgoing[t][u];
    if(next!==domains[t][u]){domains[t][u]=next;changed=true;}
   }
   if(changed)continue;
   const rootDomains=domains[0].reduce((m,p,u)=>p?m|(1n<<BigInt(u)):m,0n);
   answer=cycle.analyzeCycle({sizes,adjacency:active},selected&rootDomains);
   if(!answer.closedRoots)return {...zero(),iterations};
   for(let t=0;t<T;t++)for(let u=0;u<sizes[t];u++){
    if(!(answer.vertexMasks[t]&(1n<<BigInt(u)))&&domains[t][u]){domains[t][u]=0n;changed=true;}
    const supported=active[t][u]&answer.edgeMasks[t][u];
    if(supported!==active[t][u]){active[t][u]=supported;changed=true;}
   }
   if(!changed)break;
  }
  const rowMasks=rows.map(()=>Array(WIDTH).fill(0)),carryMasks=Array(T).fill(0);
  for(let t=0;t<T;t++){
   const prefixCache=new Map();
   for(let u=0;u<sizes[t];u++)for(const id of cycle.ids(domains[t][u])){
    const s=states[t][u],p=option(id),d=19-s.run,out=rows[t].slice();
    if(p.previous!==null){
     const n=d-1,key=n+":"+p.inlet;
     if(!prefixCache.has(key))prefixCache.set(key,prefixProject(rows[t],forward[t],n,p.inlet));
     const prefix=prefixCache.get(key);must(prefix!==null,"Missing actual prefix-carry support");
     for(let j=0;j<n;j++)out[j]=prefix[j];
     out[d-1]=1<<p.previous;
    }
    out[d]=1<<s.defect;for(let j=d+1;j<WIDTH;j++)out[j]=NINE;
    for(let j=0;j<WIDTH;j++)rowMasks[t][j]|=out[j];
    carryMasks[t]|=1<<s.carry;
   }
  }
  return {closedRoots:answer.closedRoots,stateMasks:answer.vertexMasks.slice(),
   predecessorMasks:domains.map(row=>row.slice()),rowMasks,carryMasks,
   edgeMasks:active.map(row=>row.slice()),iterations,exact_predecessor_cycle_support:false};
 }
 return {phaseCount:T,sizes:sizes.slice(),rootMask:roots,filter};
}
return {prepare,WIDTH,FULL,scope:"Necessary predecessor arc support plus exact base-state closure; no physical witness or exact lifted-cycle completeness claim."};
}
