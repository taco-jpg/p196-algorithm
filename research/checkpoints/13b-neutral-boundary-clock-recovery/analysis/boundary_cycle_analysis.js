function neutralBoundaryCycleLibrary() {
"use strict";
const STATE_SOURCE_SHA256="1d7476543bee83ef428249215f0772c2773eeef20c63cf4b9f8bf62ec2f68957";
const TAIL_DATA_SOURCE_SHA256="fb9184925222fc980e92e4042e3e76e505a6f5bb87e674c66099728d67e4e2bf";
const MOVE_ONES76=Object.freeze([7,15,22,30,37,45,53,60,68,75]);
const MOVES76=Object.freeze(Array.from({length:76},(_,i)=>MOVE_ONES76.includes(i)?1:0));
function requireThat(ok,message){if(!ok)throw new Error(message);}
function natural(x){return Number.isSafeInteger(x)&&x>=0;}
function mask(n){return (1n<<BigInt(n))-1n;}
function ids(bits){const a=[];for(let i=0;bits;i++,bits>>=1n)if(bits&1n)a.push(i);return a;}
function validMask(bits,n){return typeof bits==="bigint"&&bits>=0n&&(bits&~mask(n))===0n;}
function validHash(s){return typeof s==="string"&&/^[0-9a-f]{64}$/.test(s);}
function goodBoundary(t,s){
 if(!natural(t)||!s||!natural(s.run)||!natural(s.defect)||!natural(s.carry))return false;
 if(s.run>19||s.defect>18||s.defect===9||s.carry>1)return false;
 return t%2===0
  ? (s.carry===0&&s.defect>=4&&s.defect<=8)||(s.carry===1&&s.defect>=10&&s.defect<=14)
  : (s.carry===0&&s.defect<=4)||(s.carry===1&&s.defect>=14);
}
function boundaryEdge(t,s,z,m){
 requireThat(natural(t)&&natural(m)&&m<=1,"bad phase/move");
 if(t%2===0){
  const opposite=s.defect<9?s.defect+10:s.defect-10;
  return z.carry===1-s.carry&&z.run+1===s.run+m&&z.defect===opposite;
 }
 if(z.carry!==s.carry)return false;
 if(s.defect===4+10*s.carry)return s.run+m<z.run;
 if(z.run!==s.run+m)return false;
 for(let a=0;a<2;a++){
  if(Math.floor((s.defect+a)/10)===s.carry&&
    z.defect===(s.defect+a)%10+(s.defect+(1-s.carry))%10)return true;
 }
 return false;
}
/* This constructor is deliberately gated. No actual BoundaryState graph is
   built merely by loading this source or by the artificial graph tests. */
function makeBoundaryGraph(initialCarry,gate){
 requireThat(initialCarry===0||initialCarry===1,"bad initial carry");
 requireThat(gate&&gate.status==="STRICT_LEAN_BUILD_KERNEL_REPLAY_AND_AXIOM_AUDIT_PASS",
  "actual State build/replay gate required");
 requireThat(gate.state_source_sha256===STATE_SOURCE_SHA256,"State source mismatch");
 requireThat(gate.tail_data_source_sha256===TAIL_DATA_SOURCE_SHA256,"move definition mismatch");
 requireThat(validHash(gate.state_object_sha256)&&validHash(gate.final_manifest_sha256),
  "actual State object/manifest binding required");
 requireThat(Array.isArray(gate.moves76)&&gate.moves76.length===76&&
  gate.moves76.every((v,i)=>v===MOVES76[i]),"original move table mismatch");
 const carries=[initialCarry];
 for(let t=0;t<228;t++)carries.push(t%2===0?1-carries[t]:carries[t]);
 requireThat(carries[228]===initialCarry,"carry endpoint mismatch");
 const states=[];
 for(let t=0;t<228;t++){
  const c=carries[t],base=t%2===0?(c===0?4:10):(c===0?0:14),row=[];
  for(let r=0;r<20;r++)for(let d=0;d<5;d++){
   const s={run:r,defect:base+d,carry:c};
   requireThat(goodBoundary(t,s),"invalid constructed boundary state");
   row.push(s);
  }
  states.push(row);
 }
 const adjacency=[];
 for(let t=0;t<228;t++){
  const next=(t+1)%228,row=[];
  for(const s of states[t]){
   let targets=0n;
   for(let j=0;j<100;j++)if(boundaryEdge(t,s,states[next][j],MOVES76[t%76]))
    targets|=1n<<BigInt(j);
   row.push(targets);
  }
  adjacency.push(row);
 }
 return {
  kind:"neutral-left20-boundary-State1d747",
  sizes:Array(228).fill(100),adjacency,states,carries,
  binding:{initial_carry:initialCarry,state_source_sha256:STATE_SOURCE_SHA256,
   state_object_sha256:gate.state_object_sha256,final_manifest_sha256:gate.final_manifest_sha256,
   tail_data_source_sha256:TAIL_DATA_SOURCE_SHA256,moves76:MOVES76.slice()},
  scope:"Necessary boundary projection only; a closed walk is not a cap witness."
 };
}
/* Exact finite-time closure, retaining the identity of every phase0 start.
   Forward/backward masks contain phase0 labels, never merely SCC membership. */
function analyzeCycle(graph,rootMask){
 requireThat(graph&&Array.isArray(graph.sizes)&&Array.isArray(graph.adjacency),"bad graph");
 const sizes=graph.sizes.slice(),T=sizes.length;
 requireThat(T>=1&&T<=1024&&graph.adjacency.length===T,"bad phase count");
 requireThat(sizes.every(n=>Number.isSafeInteger(n)&&n>=1&&n<=512),"bad layer size");
 const n0=sizes[0];
 if(rootMask===undefined)rootMask=mask(n0);
 requireThat(validMask(rootMask,n0),"bad root mask");
 const adjacency=graph.adjacency.map((row,t)=>{
  requireThat(Array.isArray(row)&&row.length===sizes[t],"bad adjacency row count");
  const targets=sizes[(t+1)%T];
  requireThat(row.every(b=>validMask(b,targets)),"bad target mask");
  return row.slice();
 });
 const nextIds=adjacency.map(row=>row.map(ids));
 const forward=Array.from({length:T+1},(_,t)=>Array(sizes[t%T]).fill(0n));
 for(let i=0;i<n0;i++)if(rootMask&(1n<<BigInt(i)))forward[0][i]=1n<<BigInt(i);
 for(let t=0;t<T;t++)for(let u=0;u<sizes[t];u++){
  const starts=forward[t][u];
  if(starts)for(const v of nextIds[t][u])forward[t+1][v]|=starts;
 }
 let closedRoots=0n;
 for(let i=0;i<n0;i++)if(forward[T][i]&(1n<<BigInt(i)))closedRoots|=1n<<BigInt(i);
 const backward=Array.from({length:T+1},(_,t)=>Array(sizes[t%T]).fill(0n));
 for(let i=0;i<n0;i++)if(closedRoots&(1n<<BigInt(i)))backward[T][i]=1n<<BigInt(i);
 for(let t=T-1;t>=0;t--)for(let u=0;u<sizes[t];u++)
  for(const v of nextIds[t][u])backward[t][u]|=backward[t+1][v];
 const vertexMasks=[],edgeMasks=[],vertexRootMasks=[];
 for(let t=0;t<T;t++){
  let vertices=0n;const erow=[],rrow=[];
  for(let u=0;u<sizes[t];u++){
   const roots=forward[t][u]&backward[t][u];rrow.push(roots);
   if(roots)vertices|=1n<<BigInt(u);
   let edges=0n;
   for(const v of nextIds[t][u])
    if(forward[t][u]&backward[t+1][v])edges|=1n<<BigInt(v);
   erow.push(edges);
  }
  vertexMasks.push(vertices);edgeMasks.push(erow);vertexRootMasks.push(rrow);
 }
 function witness(root){
  requireThat(Number.isSafeInteger(root)&&root>=0&&root<n0&&
   (closedRoots&(1n<<BigInt(root)))!==0n,"root has no exact closed walk");
  const b=1n<<BigInt(root),path=[root];let u=root;
  for(let t=0;t<T;t++){
   const v=nextIds[t][u].find(v=>(backward[t+1][v]&b)!==0n);
   requireThat(v!==undefined,"internal closed-walk extraction failure");
   path.push(v);u=v;
  }
  requireThat(u===root,"closed walk has different endpoint");
  return path;
 }
 return {phaseCount:T,sizes,requestedRoots:rootMask,closedRoots,
  vertexMasks,edgeMasks,vertexRootMasks,forward,backward,witness};
}
function summary(result){
 return {phase_count:result.phaseCount,layer_sizes:result.sizes.slice(),
  requested_roots_hex:result.requestedRoots.toString(16),
  closed_roots_hex:result.closedRoots.toString(16),
  closed_root_ids:ids(result.closedRoots),
  supported_vertices_by_phase:result.vertexMasks.map(b=>ids(b).length),
  supported_edges_by_phase:result.edgeMasks.map(row=>row.reduce((n,b)=>n+ids(b).length,0))};
}
return {STATE_SOURCE_SHA256,TAIL_DATA_SOURCE_SHA256,MOVE_ONES76,MOVES76,
 goodBoundary,boundaryEdge,makeBoundaryGraph,analyzeCycle,summary,ids};
}
