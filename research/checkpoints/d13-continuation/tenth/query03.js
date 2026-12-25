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





function savedElevenSixteenHighTailModule() {
"use strict";
const INPUTS=[["172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",9570],["642a5de5fa93045b2b7ec841391702f179562c58","ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],["2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647",679615],["e995dff877f8c4c6074ba3030758bfd49302cbe0","d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1",384813],["749a6f1783e562b0767369e6525e1386cc59146a","dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920",480699],["9aa2d749216a53908b3b2e452b7b8ebae33adde0","203cee02881776001a202135fa23020dfbff754c16134aa84c5a2aa97d0b4eb6",532624]];
const SOURCES=[["P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenHighTailTurn","833ebb8feb18f03da386e94340fdce2cb30cda9ff829674c696d76daafdf15ca",27690,4],["P196.UniformSixRelaxationProbe.FiniteElevenSixteenHighTailMaskProjection","5afaf96695856cdadb5559294bb68b0f436ec86f3d08075d95e091ed40dddfe5",6773,4],["P196.UniformSixRelaxationProbe.ElevenSixteenProductCycle","8b2f452e7ec4b20a5783bebedff2c56de4dafdb0f370d8b21262b74fc9c1846e",10282,6]];
const LIMIT={nodes:65536,transitions:262144,overall_ms:55000,result_bytes:16777216};
const V=[11,8,17,16,14,9,0,0],L=[0,1,0,null,null,null,null,null],COL=["w","z","x"],U=[2,4,8,16,14,10];
const CODES=2097152;
const need=(b,m)=>{if(!b)throw Error(m);},nat=x=>Number.isSafeInteger(x)&&x>=0,bytes=s=>unescape(encodeURIComponent(s)).length,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let consumed=false;
function matches(s,j){return s.p===j%2&&s.v===V[j]&&(L[j]===null||s.l===L[j]);}
function directEight(xs){return xs.length>=8&&xs.slice(-8).every((s,j)=>matches(s,j));}
function advance(q,s){
 need(nat(q)&&q<128,"prefix bits");
 let out=0;
 for(let j=0;j<8;j++)if((j===0||(q&(1<<(j-1))))&&matches(s,j)){
  if(j===7)return -1;
  out|=1<<j;
 }
 return out;
}
function pack(q){need(q.length===3&&q.every(x=>nat(x)&&x<128),"three prefix masks");return q[0]+128*q[1]+16384*q[2];}
function unpack(code){need(nat(code)&&code<CODES,"packed prefix");return[code%128,Math.floor(code/128)%128,Math.floor(code/16384)];}
function syntheticControls(){
 let sequences=0,tokens=0,rejected=0,packCases=0;
 function check(xs){
  sequences++;let q=0;
  for(let i=0;i<xs.length;i++){
   tokens++;const nq=advance(q,xs[i]),bad=directEight(xs.slice(0,i+1));
   need((nq<0)===bad,"direct eight-row rejection equivalence");
   if(bad){rejected++;return;}
   let exact=0;
   for(let length=1;length<=7&&length<=i+1;length++)
    if(xs.slice(i+1-length,i+1).every((s,j)=>matches(s,j)))exact|=1<<(length-1);
   need(nq===exact,"all exact proper suffix prefixes retained");q=nq;
  }
 }
 for(let parity=0;parity<2;parity++)for(let bits=0;bits<256;bits++)for(let last=0;last<=18;last++){
  const xs=V.map((v,j)=>({v:j===7?last:v,l:(bits>>j)&1,p:(parity+j)%2}));
  const wanted=parity===0&&last===0&&[0,1,2].every(j=>((bits>>j)&1)===L[j]);
  need(directEight(xs)===wanted,"three constrained ports; inlets3..7 free");check(xs);
 }
 for(let pos=0;pos<8;pos++)for(let value=0;value<=18;value++){
  const xs=V.map((v,j)=>({v:j===pos?value:v,l:L[j]===null?0:L[j],p:j%2}));
  need(directEight(xs)===(value===V[pos]),"exact coefficient contract");check(xs);
 }
 const values=[0,1,2,4,64,127];
 for(const a of values)for(const b of values)for(const c of values){const q=[a,b,c];need(same(unpack(pack(q)),q),"lossless three-column pack");packCases++;}
 const word=V.map((v,j)=>({v,l:L[j]===null?0:L[j],p:j%2}));
 for(let cut=0;cut<8;cut++)for(let gap=0;gap<8;gap++){
  const vals=word.slice(0,cut).concat(Array.from({length:gap},()=>({v:11,l:0,p:0})),word);
  check(vals.map((s,j)=>({...s,p:j%2})));
 }
 let seed=159;
 for(let n=0;n<512;n++){
  const xs=[];
  for(let j=0;j<40;j++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;xs.push({v:(seed>>>4)%19,l:seed%2,p:j%2});}
  check(xs);
 }
 return{sequences,tokens,rejected,pack_cases:packCases,all_prefixes_retained:true,free_inlets:[3,4,5,6,7],actual_source_ports_only:true,query_calls:0};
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
function mapEighthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawParent){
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

function mapInputs(rawBase,rawSix,rawSixth,rawSeventh,rawEighth,rawParent){
 const prior=mapEighthInputs(rawBase,rawSix,rawSixth,rawSeventh,rawEighth),s=INPUTS[5];
 need(typeof rawParent==="string"&&bytes(rawParent)===s[2]&&sha256Utf8(rawParent)===s[1],"ninth immutable input");
 const parent=JSON.parse(rawParent),g=parent.graph;
 need(parent.schema==="p196-saved-eighth-eleven-sixteen-filter-v1"&&parent.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN"&&parent.product_nodes===2943&&parent.remaining_product_transitions===5486,"ninth identity");
 need(same(g.node_fields,["eighth_parent_id"])&&same(g.parent_graph,prior.g)&&g.all_parent_ids_preserved===true&&g.identity_parent_embedding===true,"exact identity eighth parent");
 need(g.nodes.length===2943&&g.adjacency.length===2943,"ninth payload size");
 const base=g.nodes.map((n,i)=>{need(n.length===1&&n[0]===i,"identity ninth coordinates");return prior.base[i];});
 let edges=0;
 for(let u=0;u<2943;u++){
  need(new Set(g.adjacency[u]).size===g.adjacency[u].length,"ninth unique edges");edges+=g.adjacency[u].length;
  for(const v of g.adjacency[u]){
   need(nat(v)&&v<2943&&prior.g.adjacency[u].includes(v),"exact ninth retained edge");
   for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"ninth five-row overlap");
   need(prior.rows[base[v].path[4]].p===(prior.rows[base[u].path[4]].p+1)%6,"ninth clock");
  }
 }
 need(edges===5486,"ninth edge total");
 return{input:prior.input,six:prior.six,sixth:prior.sixth,seventh:prior.seventh,eighth:prior.parent,parent,g,rows:prior.rows,lows:prior.lows,base};
}
function preflight(a,b,c,d,e,f){
 const x=mapInputs(a,b,c,d,e,f);
 return{status:"PASS_STATIC_NO_NEW_QUERY",inputs:INPUTS,required_sources:SOURCES,controls:syntheticControls(),parent_nodes:x.g.nodes.length,parent_edges:5486,new_products:0,new_scc_analyses:0,support_searches:0};
}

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


function refine(rawBase,rawSix,rawSixth,rawSeventh,rawEighth,rawParent,bundle){
 need(!consumed,"query already consumed");consumed=true;
 const started=Date.now();let stage="inputs",evaluations=0;
 try{
 const accepted=accept(bundle),ctx=mapInputs(rawBase,rawSix,rawSixth,rawSeventh,rawEighth,rawParent),controls=syntheticControls(),{input,parent,g,rows,lows,base}=ctx;
 const deadline=()=>need(Date.now()-started<=LIMIT.overall_ms,"fixed deadline");
 const token=(d,c)=>({v:rows[d][COL[c]],l:lows[d][c],p:rows[d].p%2});
 const eightMask=ds=>{let mask=0;for(let c=0;c<3;c++)if(directEight(ds.map(d=>token(d,c))))mask|=1<<c;return mask;};
 const nodes=[],adj=[],cuts=[],index=new Map(),seed=[],discovery=[],copies=Array(2943).fill(0);
 function intern(p,code,from){
  need(nat(p)&&p<2943&&nat(code)&&code<CODES,"product coordinates");
  const key=p*CODES+code;need(Number.isSafeInteger(key),"lossless integer key");
  if(index.has(key))return index.get(key);
  need(nodes.length<LIMIT.nodes,"node bound");const id=nodes.length;
  index.set(key,id);nodes.push([p,code]);adj.push([]);discovery.push(from);copies[p]++;return id;
 }
 stage="one_new_product";
 for(let p=0;p<2943;p++){
  let q=[0,0,0];for(const d of base[p].path)q=q.map((v,c)=>advance(v,token(d,c)));
  need(q.every(v=>v>=0),"five-row fresh seed");seed.push(intern(p,pack(q),-1));
 }
 for(let u=0;u<nodes.length;u++){
  deadline();const[p,code]=nodes[u],q=unpack(code);
  for(const v of g.adjacency[p]){
   need(++evaluations<=LIMIT.transitions,"transition bound");
   const d=base[v].path[4],nq=q.map((v,c)=>advance(v,token(d,c)));
   let mask=0;for(let c=0;c<3;c++)if(nq[c]<0)mask|=1<<c;
   if(mask){cuts.push([u,v,mask]);continue;}
   adj[u].push(intern(v,pack(nq),u));
  }
 }
 const endRow=u=>base[nodes[u][0]].path[4],edgeCount=adj.reduce((n,a)=>n+a.length,0);
 need(evaluations===edgeCount+cuts.length,"complete edge accounting");
 let discoveryChecks=0;
 for(let u=0;u<nodes.length;u++){
  const chain=[u];for(let v=u;chain.length<8&&discovery[v]>=0;){v=discovery[v];chain.push(v);}
  if(chain.length===8){const ds=chain.reverse().map(endRow);need(eightMask(ds)===0,"direct discovery window");discoveryChecks++;}
  for(const v of adj[u]){
   need(g.adjacency[nodes[u][0]].includes(nodes[v][0]),"exact retained parent edge");
   const qs=unpack(nodes[u][1]).map((q,c)=>advance(q,token(endRow(v),c)));
   need(qs.every(v=>v>=0)&&pack(qs)===nodes[v][1],"exact eight-row automaton edge");
  }
 }
 const oldCycle=parent.analysis.cycle,ip=oldCycle.row_fields.indexOf("product_id"),oldIds=oldCycle.rows.map(r=>r[ip]),oldRejected=[];
 need(ip>=0&&oldCycle.length===12&&oldIds.length===12,"prior literal identity");
 for(let rotation=0;rotation<12;rotation++){
  const p=oldIds[rotation];let q=unpack(nodes[seed[p]][1]),history=base[p].path.slice(),hit=null;
  for(let step=1;step<=20;step++){
   const p0=oldIds[(rotation+step-1)%12],p1=oldIds[(rotation+step)%12];
   need(g.adjacency[p0].includes(p1),"prior cycle is exact parent edge");
   const d=base[p1].path[4];history.push(d);
   const nq=q.map((v,c)=>advance(v,token(d,c)));let mask=0;
   for(let c=0;c<3;c++)if(nq[c]<0)mask|=1<<c;
   if(mask){need(eightMask(history)===mask,"old cycle direct eight-row exclusion");hit={rotation,appended_rows:step,column_mask:mask,word:history.slice(-8)};break;}
   q=nq;
  }
  need(hit!==null,"every ninth cycle rotation rejected");oldRejected.push(hit);
 }
 const uniformParent=parent.controls.uniform_reference_six_cycle_product_ids,uniformProduct=uniformParent.map(p=>seed[p]);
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
need(eightMask(Array.from({length:8},(_,j)=>dense[(i+j)%n]))===0,"all eight-row mask wraps");
}
cycle={length:n,component_id:cid,
 row_fields:["product_id","ninth_parent_id","eighth_parent_id","seventh_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","ninth_prefix_code","high_tail_prefix_code"],
 rows:ids.map(u=>{const p=nodes[u][0],e=g.nodes[p][0],old=g.parent_graph.nodes[e],d=endRow(u),r=rows[d];return[u,p,e,old[0],d,input.original_ids[d],r.p,r.w,r.z,r.x,r.b,lows[d][1],lows[d][2],old[1],nodes[u][1]];}),
 all_parent_edges:true,all_five_row_wraps:true,all_high_tail_mask_wraps:true,all_old_masks_retained_by_parent_edges:true,
 nonreference_x_positions:ids.flatMap((u,i)=>nonreference(u)?[i]:[]),lean_verified:false,hidden_period_assumed:false,physical_realization_claimed:false};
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
 schema:"p196-saved-ninth-eleven-sixteen-high-tail-product-v1",status:"COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN",
 inputs:INPUTS,accepted_prerequisites:accepted,
 new_predicate:{coefficients:V,source_low_inlets:L,source_offsets:[0,1,2],free_inlets:[3,4,5,6,7],target_inlet_free:true,only_even_start:true,
  columns:COL,actual_lows:["b","floor((w+b)/10)","floor((z+floor((w+b)/10))/10)"],
  automaton:"bits0..6 retain every matching proper prefix of length1..7; completing length8 rejects; each column has its own seven bits",
  seed:"fresh reset then exact saved five-row history for every parent; no earlier new-mask history assumed"},
 parent_nodes:2943,parent_arrows:5486,product_nodes:count,candidate_product_transitions:evaluations,
 rejected_transitions:cuts.length,remaining_product_transitions:edgeCount,cuts_by_column:cutCounts,
 graph:{node_fields:["ninth_parent_id","high_tail_prefix_code"],nodes,adjacency:adj,parent_graph:g,
  seed_product_ids_in_parent_order:seed,first_discovery_parent:discovery,all_parent_ids_preserved:copies.every(n=>n>=1),copies_per_parent:copies,
  rejected_fields:["source_product_id","target_parent_id","high_tail_column_mask"],rejected:cuts,
  every_edge_projects_to_exact_retained_parent_edge:true},
 analysis:{component_count:members.length,component_ids:Array.from(component),component_summaries:summaries,
  cyclic_component_count:cyclic.length,nonreference_x_cyclic_component_count:nonref.length,cycle,rank,
  nonreference_definition:"observed x differs from uniform clock[phase]",old_SCC_repeated:false},
 controls:{synthetic:controls,direct_discovery_windows:discoveryChecks,old_cycle_all_rotations_rejected:oldRejected,
  uniform_reference_six_cycle_parent_ids:uniformParent,uniform_reference_six_cycle_product_ids:uniformProduct,
  all_retained_edges_exact_updates:true},
 coordinate_scope:{observed_columns:"w=K,z=K+1,x=K+2",core_c:["K+1","K+2","K+3"],
  common_width:"K+5<M",common_origin:"origin(u)+6<=K through each nine-row window",
  eight_only_origin:"origin(u)+3<=K through each eight-row window",horizon:"t+8<=T for combined consumer; t+7<=T for eight alone",
  source_rows:"new eight-row mask specifies only source0,1,2; source3,5,6 are forced by actual updates; inlets3..7 free in the predicate; target7 may equal T",
  inherited_premises:"All saved-parent, uniform-right, coordinate/time/origin/width conditions remain separate",
  finite_absolute_columns_only:true,all_time_fixed_K_claimed:false,physical_graph_coverage_or_converse_claimed:false},
 execution:{invocations:1,new_products:1,new_scc_analyses:1,old_support_searches:0,old_queries_repeated:0,
  old_gap_filter_repeated:0,old_mask_searches_repeated:0,compiler_or_checker_calls:0,external_durable_consumed_guard_required:true},
 resources:{limits:LIMIT,elapsed_ms:Date.now()-started},
 scope:"Necessary local refinement of one exact finite relaxation. Graph/SCC conclusions remain computational pending separate Lean certificates.",
 lean_verified:false,physical_realization_claimed:false,P196_decided:false};
 const encoded=JSON.stringify(result);need(bytes(encoded)<=LIMIT.result_bytes,"result bound");deadline();return result;
 }catch(error){return{schema:"p196-saved-ninth-eleven-sixteen-high-tail-product-v1",status:"INCOMPLETE",stage,reason:String(error&&error.message||error),evaluations,execution:{invocations:1,automatic_retry_permitted:false,no_adoptable_adjacency:true},elapsed_ms:Date.now()-started};}
}
return Object.freeze({preflight,refine,syntheticControls});
}
