function stationaryTripleProbe() {
 const started=Date.now(),U=[2,4,8,16,14,10],K=19*19*19*2,N=6*K;
 const id=(p,w,z,x,b)=>p*K+(((w*19+z)*19+x)*2+b);
 const row=n=>{const p=Math.floor(n/K);n%=K;const b=n%2;n=Math.floor(n/2);const x=n%19;n=Math.floor(n/19);const z=n%19;return {p,w:Math.floor(n/19),z,x,b};};
 const valid=new Uint8Array(N),nodes=[],byPhase=Array(6).fill(0);
 function terms(r) {
  const {p,w,z,x,b}=r,u=U[p],az=Math.floor((w+b)/10),ax=Math.floor((z+az)/10);
  const hx=Math.floor((x+Math.floor(u/10))/10),hz=Math.floor((z+hx)/10);
  return {u,az,ax,hx,hz,lw:(w+b)%10,lz:(z+az)%10,lx:(x+ax)%10,
   highx:(x+Math.floor(u/10))%10,highz:(z+hx)%10,highw:(w+hz)%10,
   earlierHighCarry:Math.floor((w+hz)/10),lowIntoU:Math.floor((x+ax)/10)};
 }
 for(let p=0;p<6;p++)for(let w=0;w<=18;w++)for(let z=0;z<=18;z++)
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++) {
   const r={p,w,z,x,b},a=terms(r);
   const known=(a.u+a.lowIntoU)%10+(p%2===0?a.highx:(a.u+Math.floor(a.u/10))%10);
   if(known===U[(p+1)%6]){const n=id(p,w,z,x,b);valid[n]=1;nodes.push(n);byPhase[p]++;}
  }
 const boundary={};
 for(let b=0;b<2;b++)for(let q=0;q<2;q++) {
  const choices=new Map();
  for(let v=0;v<=18;v++)for(let inlet=0;inlet<=1;inlet++)
   if(Math.floor((v+inlet)/10)===b){const d=(v+q)%10;if(!choices.has(d))choices.set(d,{v,inlet,d});}
  boundary[b+","+q]=[...choices.values()].sort((a,b)=>a.d-b.d);
 }
 const adj=Array(N),rev=Array(N);for(const n of nodes){adj[n]=[];rev[n]=[];}
 let edges=0;
 for(const n of nodes) {
  const r=row(n),a=terms(r),even=r.p%2===0,p=(r.p+1)%6;
  const nx=a.lx+(even?a.highz:a.highx),nz=a.lz+(even?a.highw:a.highz);
  const choices=even?boundary[r.b+","+a.earlierHighCarry]:[{d:a.highw}];
  for(const choice of choices) {
   const nw=a.lw+choice.d;
   for(let nb=0;nb<2;nb++){const target=id(p,nw,nz,nx,nb);if(valid[target]){adj[n].push(target);rev[target].push(n);edges++;}}
  }
  if(edges>N*20)throw Error("edge resource bound");
 }
 const visited=new Uint8Array(N),order=[];
 for(const start of nodes)if(!visited[start]){
  visited[start]=1;const stack=[start],indices=[0];
  while(stack.length){
   const j=stack.length-1,u=stack[j],k=indices[j];
   if(k<adj[u].length){const v=adj[u][k];indices[j]++;if(!visited[v]){visited[v]=1;stack.push(v);indices.push(0);}}
   else{order.push(u);stack.pop();indices.pop();}
  }
 }
 const component=new Int32Array(N);component.fill(-1);const components=[];
 for(let j=order.length-1;j>=0;j--){
  const start=order[j];if(component[start]!==-1)continue;
  const c=components.length,members=[],stack=[start];component[start]=c;
  while(stack.length){const u=stack.pop();members.push(u);for(const v of rev[u])if(component[v]===-1){component[v]=c;stack.push(v);}}
  members.sort((a,b)=>a-b);components.push(members);
 }
 const summaries=components.map((members,c)=>{
  let nonreference=0;for(const n of members){const r=row(n);if(r.x!==U[r.p])nonreference++;}
  return {id:c,nodes:members.length,cyclic:members.length>1||adj[members[0]].includes(members[0]),
   nonreference_nodes:nonreference,min_state_id:members[0]};
 });
 const candidate=summaries.filter(s=>s.cyclic&&s.nonreference_nodes>0).sort((a,b)=>a.nodes-b.nodes||a.min_state_id-b.min_state_id)[0];
 let cycle=null;
 if(candidate){
  const c=candidate.id,origin=components[c].find(n=>{const r=row(n);return r.x!==U[r.p];});
  const first=adj[origin].find(n=>component[n]===c);
  const previous=new Int32Array(N);previous.fill(-2);previous[first]=-1;const queue=[first];
  for(let head=0;head<queue.length&&previous[origin]===-2;head++){
   const u=queue[head];for(const v of adj[u])if(component[v]===c&&previous[v]===-2){previous[v]=u;queue.push(v);}
  }
  if(previous[origin]===-2)throw Error("SCC path failure");
  const path=[];for(let n=origin;n!==-1;n=previous[n])path.push(n);path.reverse();
  let ids=[origin,...path.slice(0,-1)];
  if(ids.length%6!==0)throw Error("phase closure");
  const at=ids.findIndex(n=>row(n).p===0);if(at<0)throw Error("no phase0");
  ids=ids.slice(at).concat(ids.slice(0,at));
  const rows=ids.map((n,j)=>{
   const r=row(n),next=row(ids[(j+1)%ids.length]),a=terms(r),even=r.p%2===0;let witness=null;
   for(let v=0;v<=18&&!witness;v++)for(let inlet=0;inlet<=1;inlet++){
    if(Math.floor((v+inlet)/10)!==r.b)continue;
    const nw=a.lw+(even?(v+a.earlierHighCarry)%10:a.highw);
    const nz=a.lz+(even?a.highw:a.highz),nx=a.lx+(even?a.highz:a.highx);
    if(next.w===nw&&next.z===nz&&next.x===nx){witness={v,inlet};break;}
   }
   if(!witness||!adj[n].includes(ids[(j+1)%ids.length]))throw Error("literal witness failure");
   return {...r,...witness};
  });
  cycle={length:rows.length,rows,component:c,nonreference_indices:rows.flatMap((r,i)=>r.x!==U[r.p]?[i]:[]),exact_graph_edges_checked:true};
 }
 return {schema:"p196-stationary-triple-graph-probe-1",
  status:cycle?"COMPUTED_NONREFERENCE_CYCLE_LEAN_PENDING":"COMPUTED_NO_NONREFERENCE_RECURRENT_COMPONENT_LEAN_PENDING",
  clock:U,crop:false,coordinate_scope:"fixed absolute w,z,x",
  domain:{w:[0,18],z:[0,18],x:[0,18],b:[0,1],v:[0,18],inlet:[0,1]},
  candidate_state_count:N,valid_state_count:nodes.length,valid_by_phase:byPhase,edge_count:edges,component_count:components.length,
  cyclic_component_count:summaries.filter(x=>x.cyclic).length,
  nonreference_cyclic_component_count:summaries.filter(x=>x.cyclic&&x.nonreference_nodes>0).length,
  boundary_digit_witnesses:boundary,components:summaries,cycle,
  graph:{nodes,adjacency:nodes.map(n=>adj[n]),component_ids:nodes.map(n=>component[n])},
  elapsed_ms:Date.now()-started,execution:"V8 function; no OS process or native solver exit code",
  lean_verified:false,p196:"UNDECIDED"};
}
