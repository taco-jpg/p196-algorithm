function sha256Utf8(str) {
 const bytes=[];
 for(const ch of str){const n=ch.codePointAt(0);if(n<128)bytes.push(n);else if(n<2048)bytes.push(192|(n>>6),128|(n&63));else if(n<65536)bytes.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else bytes.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}
 const bits=bytes.length*8;bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(let s=24;s>=0;s-=8)bytes.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)bytes.push((lo>>>s)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const r=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let p=0;p<bytes.length;p+=64){
  const w=new Uint32Array(64);for(let i=0;i<16;i++)w[i]=(bytes[p+4*i]<<24)|(bytes[p+4*i+1]<<16)|(bytes[p+4*i+2]<<8)|bytes[p+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(r(a,7)^r(a,18)^(a>>>3))+w[i-7]+(r(b,17)^r(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const s1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+s1+ch+K[i]+w[i])>>>0,s0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
  const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return H.map(n=>n.toString(16).padStart(8,"0")).join("");
}




function savedElevenSixteenModule() {
"use strict";
const INPUTS=[["172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",9570],["642a5de5fa93045b2b7ec841391702f179562c58","ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],["2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647",679615],["e995dff877f8c4c6074ba3030758bfd49302cbe0","d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1",384813],["749a6f1783e562b0767369e6525e1386cc59146a","dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920",480699]];
const SOURCES=[
["P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenTurn","ed0b6790194add5bac40be0da68d3d31e9882f8b0099538dac9a978a0d998aaf",17525,2],
["P196.UniformSixRelaxationProbe.FiniteElevenSixteenMaskProjection","6c74935da874954a81b82424ec2a81eecf8454847f15ec62aff45aa718b4d335",4118,4],
["P196.UniformSixRelaxationProbe.ElevenNinthProductCycle","285b792f80409e2ac624f73a5a75fffa54563c7081e91a66522e2286095e2613",10602,6]];
const LIMIT={nodes:65536,transitions:262144,overall_ms:55000,result_bytes:16777216};
const V=[11,8,17,16,14,9],L=[0,1,0,1,0,null],COL=["w","z","x"],U=[2,4,8,16,14,10];
const need=(b,m)=>{if(!b)throw Error(m);},nat=x=>Number.isSafeInteger(x)&&x>=0,bytes=s=>unescape(encodeURIComponent(s)).length,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let consumed=false;
function directSix(xs){return xs.length>=6&&xs.slice(-6).every((s,j)=>s.p===j%2&&s.v===V[j]&&(L[j]===null||s.l===L[j]));}

function syntheticControls(){
 let inletCases=0,coefficientCases=0;
 for(let parity=0;parity<2;parity++)for(let bits=0;bits<64;bits++)for(let target=0;target<=18;target++){
  const xs=V.map((v,j)=>({v:j===5?target:v,l:(bits>>j)&1,p:(parity+j)%2}));
  need(directSix(xs)===(parity===0&&target===9&&[0,1,2,3,4].every(j=>((bits>>j)&1)===L[j])),"six exact source inlets and free target inlet");inletCases++;
 }
 for(let at=0;at<6;at++)for(let value=0;value<=18;value++)for(let targetLow=0;targetLow<2;targetLow++){
  const xs=V.map((v,j)=>({v:j===at?value:v,l:j===5?targetLow:L[j],p:j%2}));
  need(directSix(xs)===(value===V[at]),"all six coefficient positions");coefficientCases++;
 }
 for(let len=0;len<6;len++)need(!directSix(V.slice(0,len).map((v,j)=>({v,l:L[j],p:j%2}))),"no short prefix cut");
 return{inlet_phase_target_cases:inletCases,coefficient_cases:coefficientCases,source_offsets:[0,1,2,3,4],target_inlet_free:true,even_start_only:true,new_products:0,new_graph_filters:0,new_scc_analyses:0,support_searches:0};
}

function mapSixthInputs(rawBase,rawSix,rawParent){
const raw=[rawBase,rawSix,rawParent];raw.forEach((s,i)=>need(typeof s==="string"&&bytes(s)===INPUTS[i][2]&&sha256Utf8(s)===INPUTS[i][1],"immutable input "+i));
const [input,six,parent]=raw.map(JSON.parse),g=parent.graph,rows=input.rows,five=six.graph.five_row_nodes;
need(input.schema==="p196-saved-scc-history-input-v1"&&input.node_count===159&&input.edge_count===421&&same(input.clock,U),"base identity");
need(six.schema==="p196-saved-six-row-support-lift-v1"&&six.lifted_five_row_states===2911&&six.remaining_six_row_arrows===5453,"saved six identity");
need(parent.schema==="p196-saved-fifth-gap-interval-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.mode==="binary_last"&&parent.product_nodes===2929&&parent.remaining_product_transitions===5463,"sixth identity");
need(same(g.node_fields,["fifth_parent_id","new_interval_prefix_code"])&&same(g.parent_node_fields,["parent_id","twelve_prefix_code"])&&same(g.middle_node_fields,["parent_product_id","new_prefix_code"])&&same(g.ancestor_node_fields,["parent_five_row_id","prefix_code"]),"payload schemas");
need(g.nodes.length===2929&&g.adjacency.length===2929&&g.parent_node_payloads.length===2921&&g.middle_node_payloads.length===2915&&g.ancestor_node_payloads.length===2913&&rows.length===159&&five.length===2911,"payload sizes");
const lows=rows.map(r=>{need(nat(r.p)&&r.p<6&&COL.every(c=>nat(r[c])&&r[c]<=18)&&(r.b===0||r.b===1),"row bounds");const z=Math.floor((r.w+r.b)/10),x=Math.floor((r.z+z)/10);need(z<=1&&x<=1,"derived ports");return [r.b,z,x];});
const base=g.nodes.map(n=>{const f=g.parent_node_payloads[n[0]],m=g.middle_node_payloads[f[0]],a=g.ancestor_node_payloads[m[0]],b=five[a[0]];need(b&&b.path.length===5,"inherited history");return b;});
let edges=0;for(let u=0;u<2929;u++){const a=g.adjacency[u];need(new Set(a).size===a.length,"saved edge uniqueness");edges+=a.length;for(const v of a){need(nat(v)&&v<2929,"saved target");for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"saved overlap");need(rows[base[v].path[4]].p===(rows[base[u].path[4]].p+1)%6,"clock edge");}}
need(edges===5463,"saved edge total");return {input,six,parent,g,rows,lows,base};
}



function mapSeventhInputs(rawBase,rawSix,rawSixth,rawParent){
 const prior=mapSixthInputs(rawBase,rawSix,rawSixth),s=INPUTS[3];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"seventh immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-sixth-triple-zero-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2933&&parent.remaining_product_transitions===5472,"seventh identity");
 need(same(g.node_fields,["sixth_parent_id","triple_zero_prefix_code"])&&same(g.parent_graph,prior.g),"exact sixth parent payload");
 need(g.nodes.length===2933&&g.adjacency.length===2933,"seventh payload size");
 const base=g.nodes.map(n=>{need(nat(n[0])&&n[0]<2929&&nat(n[1])&&n[1]<2097152,"seventh state bounds");return prior.base[n[0]];});
 let edges=0;
 for(let u=0;u<2933;u++){need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"seventh unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){need(nat(v)&&v<2933,"seventh target");need(prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"seventh retained parent edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"seventh five-history overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"seventh clock");
  }
 }
 need(edges===5472,"seventh edge total");
 return{input:prior.input,six:prior.six,sixth:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}
function mapInputs(rawBase,rawSix,rawSixth,rawSeventh,rawParent){
 const prior=mapSeventhInputs(rawBase,rawSix,rawSixth,rawSeventh),s=INPUTS[4];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"eighth immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-seventh-eleven-ninth-product-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2943&&parent.remaining_product_transitions===5489,"eighth identity");
 need(same(g.node_fields,["seventh_parent_id","ninth_prefix_code"])&&same(g.parent_graph,prior.g),"exact seventh parent payload");
 need(g.nodes.length===2943&&g.adjacency.length===2943,"eighth payload size");
 const base=g.nodes.map(n=>{need(nat(n[0])&&n[0]<2933&&nat(n[1])&&n[1]<68719476736,"eighth state bounds");return prior.base[n[0]];});
 let edges=0;
 for(let u=0;u<2943;u++){need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"eighth unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){need(nat(v)&&v<2943,"eighth target");need(prior.g.adjacency[g.nodes[u][0]].includes(g.nodes[v][0]),"eighth retained parent edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"eighth five-history overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"eighth clock");
  }
 }
 need(edges===5489,"eighth edge total");
 return{input:prior.input,six:prior.six,sixth:prior.sixth,seventh:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}
function preflight(a,b,c,d,e){const x=mapInputs(a,b,c,d,e);return{status:"PASS_STATIC_NO_NEW_QUERY",inputs:INPUTS,required_sources:SOURCES,controls:syntheticControls(),parent_nodes:x.g.nodes.length,parent_edges:5489,new_products:0,new_graph_filters:0,new_scc_analyses:0,support_searches:0};}

function accept(bundle){
 need(bundle&&bundle.status==="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED"&&bundle.entries.length===SOURCES.length,"actual acceptance required");
 for(let i=0;i<SOURCES.length;i++){const a=bundle.entries[i],s=SOURCES[i];
  need(a.module===s[0]&&a.source_sha256===s[1]&&a.source_bytes===s[2]&&a.audited_endpoints===s[3],"exact accepted source");
  need(a.status==="passed"&&a.strict_exit===0&&a.replay_exit===0&&a.audit_exit===0,"three actual stages");
  need(/^[0-9a-f]{64}$/.test(a.object_sha256)&&nat(a.object_bytes)&&a.object_bytes>0&&/^[0-9a-f]{40}$/.test(a.receipt_commit)&&/^[0-9a-f]{64}$/.test(a.target_receipt_sha256),"actual object receipt");
  need(a.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&a.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","accepted runtime");
 }
 return bundle;
}

function refine(rawBase,rawSix,rawSixth,rawSeventh,rawParent,bundle){
 need(!consumed,"query already consumed");consumed=true;
 const started=Date.now();let stage="inputs",evaluations=0;
 try{
 const accepted=accept(bundle),ctx=mapInputs(rawBase,rawSix,rawSixth,rawSeventh,rawParent),controls=syntheticControls(),{input,parent,g,rows,lows,base}=ctx;
 const deadline=()=>need(Date.now()-started<=LIMIT.overall_ms,"fixed deadline");
 const token=(d,c)=>({v:rows[d][COL[c]],l:lows[d][c],p:rows[d].p%2});
 const sixMask=ds=>{let mask=0;for(let c=0;c<3;c++)if(directSix(ds.map(d=>token(d,c))))mask|=1<<c;return mask;};
 need(g.nodes.length<LIMIT.nodes,"node bound");
 const nodes=g.nodes.map((_,i)=>[i]),adj=nodes.map(()=>[]),cuts=[];
 stage="one_new_graph_filter";
 for(let u=0;u<nodes.length;u++){
  deadline();
  for(const v of g.adjacency[u]){
   need(++evaluations<=LIMIT.transitions,"transition bound");
   const word=base[u].path.concat([base[v].path[4]]),mask=sixMask(word);
   if(mask)cuts.push([u,v,mask]);else adj[u].push(v);
  }
 }
 const endRow=u=>base[nodes[u][0]].path[4],edgeCount=adj.reduce((n,a)=>n+a.length,0);
 need(evaluations===5489&&evaluations===edgeCount+cuts.length,"complete edge accounting");
 for(let u=0;u<nodes.length;u++)for(const v of adj[u]){
  need(g.adjacency[u].includes(v),"exact retained parent edge");
  need(sixMask(base[u].path.concat([endRow(v)]))===0,"exact six edge exclusion");
 }
 const oldCycle=parent.analysis.cycle,ip=oldCycle.row_fields.indexOf("product_id"),oldIds=oldCycle.rows.map(r=>r[ip]),oldRejected=[];
 need(ip>=0&&oldCycle.length===12&&oldIds.length===12,"prior literal identity");
 for(let rotation=0;rotation<12;rotation++){
  let hit=null;
  for(let step=0;step<12;step++){
   const u=oldIds[(rotation+step)%12],v=oldIds[(rotation+step+1)%12];
   need(g.adjacency[u].includes(v),"old cycle parent edge");
   const word=base[u].path.concat([base[v].path[4]]),mask=sixMask(word);
   if(mask){need(!adj[u].includes(v),"old cycle cut absent");hit={rotation,edge_offset:step,source:u,target:v,column_mask:mask,word};break;}
  }
  need(hit!==null,"every eighth cycle rotation rejected");oldRejected.push(hit);
 }
 const uniformParent=parent.controls.uniform_reference_six_cycle_product_ids,uniformProduct=uniformParent.slice();
 need(uniformParent.length===6,"uniform cycle length");
 for(let i=0;i<6;i++){const p=uniformParent[i],r=rows[base[p].path[4]];need(r.w===U[r.p]&&r.z===U[r.p]&&r.x===U[r.p],"uniform labels");need(adj[uniformProduct[i]].includes(uniformProduct[(i+1)%6]),"uniform seam retained");}
 deadline();stage="one_new_scc";

  const count=nodes.length, reverse=Array.from({length:count},()=>[]);
  for(let u=0;u<count;u++) {
    need(new Set(adj[u]).size===adj[u].length,"product adjacency uniqueness");
    for(const v of adj[u])reverse[v].push(u);
  }
  const visited=new Uint8Array(count), order=[];
  let visits=0;
  for(let root=0;root<count;root++)if(!visited[root]) {
    visited[root]=1;
    const stack=[[root,0]];
    while(stack.length) {
      if((++visits&2047)===0)deadline();
      const top=stack[stack.length-1], u=top[0];
      if(top[1]<adj[u].length) {
        const v=adj[u][top[1]++];
        if(!visited[v]) { visited[v]=1; stack.push([v,0]); }
      } else { order.push(u); stack.pop(); }
    }
  }
  need(order.length===count,"complete product finishing order");
  const component=new Int32Array(count); component.fill(-1);
  const members=[];
  for(let oi=order.length-1;oi>=0;oi--) {
    const root=order[oi];
    if(component[root]>=0)continue;
    const id=members.length, current=[], stack=[root];
    component[root]=id;
    while(stack.length) {
      const u=stack.pop(); current.push(u);
      if((++visits&2047)===0)deadline();
      for(const v of reverse[u])if(component[v]<0) { component[v]=id; stack.push(v); }
    }
    members.push(current);
  }


const nonreference=u=>{const r=rows[endRow(u)];return r.x!==U[r.p];};
const summaries=members.map((m,id)=>({id,nodes:m.length,cyclic:m.length>1||adj[m[0]].includes(m[0]),nonreference_x_nodes:m.reduce((n,u)=>n+(nonreference(u)?1:0),0)})),cyclic=summaries.filter(s=>s.cyclic),nonref=cyclic.filter(s=>s.nonreference_x_nodes>0);
let cycle=null,rank=null;
if(nonref.length){
let first=-1;for(let u=0;u<count;u++)if(summaries[component[u]].cyclic&&nonreference(u)){first=u;break;}
const cid=component[first],next=adj[first].find(v=>component[v]===cid);need(next!==undefined,"internal cycle edge");let ids;
if(next===first)ids=[first];
else{const previous=new Int32Array(count);previous.fill(-1);const queue=[next];previous[next]=next;
for(let at=0;at<queue.length&&previous[first]<0;at++)for(const v of adj[queue[at]])if(component[v]===cid&&previous[v]<0){previous[v]=queue[at];queue.push(v);}
need(previous[first]>=0,"actual SCC return");const path=[first];for(let u=first;u!==next;){u=previous[u];path.push(u);}path.reverse();ids=[first].concat(path.slice(0,-1));}
const dense=ids.map(endRow),n=ids.length;need(n>0&&n%6===0,"six-clock closure");
for(let i=0;i<n;i++){const u=ids[i],v=ids[(i+1)%n],pu=nodes[u][0],pv=nodes[v][0];
need(adj[u].includes(v)&&g.adjacency[pu].includes(pv),"cycle exact parent edge");
need(rows[dense[(i+1)%n]].p===(rows[dense[i]].p+1)%6,"cycle clock seam");
for(let j=0;j<5;j++)need(base[pu].path[j]===dense[((i-4+j)%n+n)%n],"cycle history wraps");
need(sixMask(Array.from({length:6},(_,j)=>dense[(i+j)%n]))===0,"all six-mask wraps");
}
cycle={length:n,component_id:cid,row_fields:["product_id","eighth_parent_id","seventh_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","ninth_prefix_code"],rows:ids.map(u=>{const d=endRow(u),r=rows[d];return [u,nodes[u][0],g.nodes[nodes[u][0]][0],d,input.original_ids[d],r.p,r.w,r.z,r.x,r.b,lows[d][1],lows[d][2],g.nodes[nodes[u][0]][1]];}),all_parent_edges:true,all_five_row_wraps:true,all_sixteen_mask_wraps:true,all_old_masks_retained_by_parent_edges:true,nonreference_x_positions:ids.flatMap((u,i)=>nonreference(u)?[i]:[]),lean_verified:false,hidden_period_assumed:false,physical_realization_claimed:false};
}else{
const edges=Array.from({length:members.length},()=>new Set()),indegree=new Int32Array(members.length);
for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])edges[component[u]].add(component[v]);
for(const a of edges)for(const v of a)indegree[v]++;
const queue=[];for(let i=0;i<indegree.length;i++)if(indegree[i]===0)queue.push(i);
for(let at=0;at<queue.length;at++)for(const v of edges[queue[at]])if(--indegree[v]===0)queue.push(v);
need(queue.length===members.length,"condensation acyclic");const values=new Int32Array(members.length);
for(let i=queue.length-1;i>=0;i--)for(const v of edges[queue[i]])values[queue[i]]=Math.max(values[queue[i]],values[v]+1);
for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])need(values[component[u]]>values[component[v]],"strict cross-component rank");
need(cyclic.every(s=>s.nonreference_x_nodes===0),"reference-only recurrence");
rank={status:"COMPUTATIONAL_CERTIFICATE_CANDIDATE_PENDING_LEAN",component_values:Array.from(values),every_cyclic_component_has_reference_x:true,physical_coverage_claimed:false};
}



 deadline();stage="serialization";
 const cutCounts=[0,0,0];for(const r of cuts)for(let c=0;c<3;c++)if(r[2]&(1<<c))cutCounts[c]++;
 const result={
 schema:"p196-saved-eighth-eleven-sixteen-filter-v1",status:"COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN",
 inputs:INPUTS,accepted_prerequisites:accepted,
 new_predicates:{six:{coefficients:V,source_low_inlets:L,source_offsets:[0,1,2,3,4],target_inlet_free:true,only_even_start:true},
  columns:COL,actual_lows:["b","floor((w+b)/10)","floor((z+floor((w+b)/10))/10)"],
  history:"exact saved five-row source history plus the retained parent's actual next row",
  memory:"no new automaton or product; every exact eighth-parent state retained"},
 parent_nodes:2943,parent_arrows:5489,product_nodes:count,candidate_product_transitions:evaluations,
 rejected_transitions:cuts.length,remaining_product_transitions:edgeCount,cuts_by_column:cutCounts,
 graph:{node_fields:["eighth_parent_id"],nodes,adjacency:adj,parent_graph:g,
  all_parent_ids_preserved:true,identity_parent_embedding:true,
  rejected_fields:["source_product_id","target_parent_id","sixteen_column_mask"],rejected:cuts,
  every_edge_projects_to_exact_retained_parent_edge:true},
 analysis:{component_count:members.length,component_ids:Array.from(component),component_summaries:summaries,
  cyclic_component_count:cyclic.length,nonreference_x_cyclic_component_count:nonref.length,cycle,rank,
  nonreference_definition:"observed x differs from uniform clock[phase]",old_SCC_repeated:false},
 controls:{synthetic:controls,old_cycle_all_rotations_rejected:oldRejected,
  uniform_reference_six_cycle_parent_ids:uniformParent,uniform_reference_six_cycle_product_ids:uniformProduct,
  all_retained_edges_exact_subrelation:true},
 coordinate_scope:{observed_columns:"w=K,z=K+1,x=K+2",core_c:["K+1","K+2","K+3"],
  common_width:"K+5<M",common_origin:"origin(u)+6<=K through each nine-row window",
  six_only_origin:"origin(u)+3<=K through each six-row window",horizon:"t+8<=T for combined consumer; t+5<=T for six alone",
  source_rows:"new six-row mask uses0..4; target5 may equal T and its inlet is free",
  inherited_premises:"All saved-parent, uniform-right, coordinate/time/origin/width conditions remain separate",
  finite_absolute_columns_only:true,all_time_fixed_K_claimed:false,physical_graph_coverage_or_converse_claimed:false},
 execution:{invocations:1,new_products:0,new_graph_filters:1,new_scc_analyses:1,old_support_searches:0,old_queries_repeated:0,
  old_gap_filter_repeated:0,compiler_or_checker_calls:0,external_durable_consumed_guard_required:true},
 resources:{limits:LIMIT,elapsed_ms:Date.now()-started},
 scope:"Necessary local edge filter of one exact finite relaxation; graph conclusions remain computational pending separate Lean certificates.",
 lean_verified:false,physical_realization_claimed:false,P196_decided:false};
 const encoded=JSON.stringify(result);need(bytes(encoded)<=LIMIT.result_bytes,"result bound");deadline();return result;
 }catch(error){return{schema:"p196-saved-eighth-eleven-sixteen-filter-v1",status:"INCOMPLETE",stage,reason:String(error&&error.message||error),evaluations,execution:{invocations:1,automatic_retry_permitted:false,no_adoptable_adjacency:true},elapsed_ms:Date.now()-started};}
}
return Object.freeze({preflight,refine,syntheticControls});
}
