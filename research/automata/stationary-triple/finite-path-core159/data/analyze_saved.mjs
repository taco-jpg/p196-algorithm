import { readFileSync, writeFileSync, mkdirSync, existsSync } from "node:fs";
// Exact pure function executed once in functions V8; Node wrapper is for reproduction.
function sha256(s) {
  const a=[];
  for (const c of s) { const n=c.codePointAt(0);
    if(n<128)a.push(n); else if(n<2048)a.push(192|(n>>6),128|(n&63));
    else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
    else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));
  }
  const n=a.length; a.push(128); while(a.length%64!==56)a.push(0);
  const hi=Math.floor(n/536870912),lo=(n*8)>>>0;
  for(let k=3;k>=0;k--)a.push((hi>>>(8*k))&255);
  for(let k=3;k>=0;k--)a.push((lo>>>(8*k))&255);
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const rr=(x,n)=>(x>>>n)|(x<<(32-n)),w=new Uint32Array(64);
  for(let p=0;p<a.length;p+=64){
    for(let i=0;i<16;i++)w[i]=(a[p+4*i]<<24)|(a[p+4*i+1]<<16)|(a[p+4*i+2]<<8)|a[p+4*i+3];
    for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}
    let [a0,b,c,d,e,f,g,j]=h;
    for(let i=0;i<64;i++){const t1=(j+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;const t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;j=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}
    const q=[a0,b,c,d,e,f,g,j];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])>>>0;
  }
  return h.map(x=>x.toString(16).padStart(8,"0")).join("");
}

function analyzeSavedGraph(g,saved) {
  const must=(b,m)=>{if(!b)throw Error(m);}, equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ids=g.graph.nodes, adj=g.graph.adjacency, comp=g.graph.component_ids;
  const N=ids.length,CID=16786,ix=new Int32Array(82308);ix.fill(-1);
  must(N===24909 && adj.length===N && comp.length===N,"dimensions");
  for(let i=0;i<N;i++){must(Number.isInteger(ids[i])&&ids[i]>=0&&ids[i]<ix.length&&(i===0||ids[i-1]<ids[i]),"sorted IDs");ix[ids[i]]=i;}
  const core=[];for(let i=0;i<N;i++)if(comp[i]===CID)core.push(i);
  must(equal(core.map(i=>ids[i]),saved.original_ids)&&core.length===159,"exact159 IDs");
  const coreIndex=new Map(core.map((i,k)=>[i,k]));
  must(equal(core.map(i=>adj[i].filter(v=>comp[ix[v]]===CID).map(v=>coreIndex.get(ix[v]))),saved.adjacency),"exact159 adjacency");
  const decode=(n)=>{const p=Math.floor(n/13718);n%=13718;const b=n%2;n=Math.floor(n/2);const x=n%19;n=Math.floor(n/19);const z=n%19;return {p,w:Math.floor(n/19),z,x,b};};
  must(equal(core.map(i=>decode(ids[i])),saved.rows),"exact159 rows");
  const rev=Array.from({length:N},()=>[]), adjIx=Array.from({length:N},()=>[]);
  const orientation={less:0,equal:0,greater:0},regions={};
  let edges=0;
  const region=i=>comp[i]<CID?"B":comp[i]===CID?"C":"A";
  for(let i=0;i<N;i++){
    must(new Set(adj[i]).size===adj[i].length,"duplicate arrow");
    for(const v of adj[i]){
      const j=ix[v];must(j>=0,"arrow target");
      edges++;rev[j].push(i);adjIx[i].push(j);
      orientation[comp[i]<comp[j]?"less":comp[i]===comp[j]?"equal":"greater"]++;
      const k=region(i)+region(j);regions[k]=(regions[k]||0)+1;
      must(comp[i]<=comp[j],"component orientation");
      if(comp[i]===comp[j])must(comp[i]===CID,"noncore equal component edge");
    }
  }
  must(edges===65540&&orientation.equal===421,"arrow counts");
  const active=new Uint8Array(N);active.fill(1);
  const indeg=Uint32Array.from(rev,x=>x.length),outdeg=Uint32Array.from(adjIx,x=>x.length);
  const rank=new Uint32Array(N),out=new Uint8Array(N),layers=[];
  let pending=[];for(let i=0;i<N;i++)if(indeg[i]===0||outdeg[i]===0)pending.push(i);
  let layer=0;
  while(pending.length){
    layer++;
    const batch=pending,touched=new Set();
    let forwards=0;
    for(const i of batch){
      must(active[i]&&(indeg[i]===0||outdeg[i]===0),"peeling layer");
      rank[i]=layer;out[i]=outdeg[i]===0?1:0;forwards+=out[i];
    }
    for(const i of batch)active[i]=0;
    for(const i of batch){
      for(const j of adjIx[i])if(active[j]){must(indeg[j]>0,"indegree underflow");indeg[j]--;touched.add(j);}
      for(const j of rev[i])if(active[j]){must(outdeg[j]>0,"outdegree underflow");outdeg[j]--;touched.add(j);}
    }
    pending=[...touched].filter(i=>indeg[i]===0||outdeg[i]===0).sort((a,b)=>a-b);
    layers.push({rank:layer,count:batch.length,forward:forwards,backward:batch.length-forwards});
  }
  const surviving=[];for(let i=0;i<N;i++)if(active[i])surviving.push(i);
  must(equal(surviving,core),"peeling survivors exactly159");
  let fchecks=0,bchecks=0;
  for(let i=0;i<N;i++)for(const j of adjIx[i]){
    if(rank[i]>0&&out[i]===1){must(rank[j]>0&&rank[j]<rank[i],"forward certificate");fchecks++;}
    if(rank[j]>0&&out[j]===0){must(rank[i]>0&&rank[i]<rank[j],"backward certificate");bchecks++;}
  }
  for(let i=0;i<N;i++)must((rank[i]===0)===(comp[i]===CID),"rank zero exact core");

  // Supplied component order supports DAG dynamic programming, not a new SCC search.
  const noncore=Array.from({length:N},(_,i)=>i).filter(i=>comp[i]!==CID);
  const order=[...noncore].sort((a,b)=>comp[a]-comp[b]);
  must(new Set(order.map(i=>comp[i])).size===order.length,"singleton noncore classes");
  const din=new Uint32Array(N),dout=new Uint32Array(N),fromCore=new Uint8Array(N),toCore=new Uint8Array(N);
  const pin=new Int32Array(N),pout=new Int32Array(N);pin.fill(-1);pout.fill(-1);
  for(const i of order){
    for(const j of rev[i]){
      if(comp[j]===CID)fromCore[i]=1;
      else {
        if(fromCore[j])fromCore[i]=1;
        if(din[j]+1>din[i]||(din[j]+1===din[i]&&(pin[i]<0||ids[j]<ids[pin[i]]))){din[i]=din[j]+1;pin[i]=j;}
      }
    }
  }
  for(let k=order.length-1;k>=0;k--){
    const i=order[k];
    for(const j of adjIx[i]){
      if(comp[j]===CID)toCore[i]=1;
      else {
        if(toCore[j])toCore[i]=1;
        if(dout[j]+1>dout[i]||(dout[j]+1===dout[i]&&(pout[i]<0||ids[j]<ids[pout[i]]))){dout[i]=dout[j]+1;pout[i]=j;}
      }
    }
  }
  let B=0,entry=0,exit=0,before=0,after=0,fromCount=0,toCount=0,neither=0;
  for(const i of noncore){
    must(!(fromCore[i]&&toCore[i]),"noncore both core reachable");
    B=Math.max(B,din[i]);
    if(toCore[i])entry=Math.max(entry,din[i]+1);
    if(fromCore[i])exit=Math.max(exit,dout[i]+1);
    if(comp[i]<CID)before=Math.max(before,din[i]);else after=Math.max(after,dout[i]);
    fromCount+=fromCore[i];toCount+=toCore[i];if(!fromCore[i]&&!toCore[i])neither++;
  }
  const exactRight=new Uint32Array(B+2);
  for(const i of noncore)exactRight[din[i]]=Math.max(exactRight[din[i]],dout[i]+1);
  const suffixRight=new Uint32Array(B+3);
  for(let d=B;d>=0;d--)suffixRight[d]=Math.max(suffixRight[d+1],exactRight[d]);
  const frontier=[];
  for(let left=entry;left<=B+1;left++){
    const right=Math.max(exit,suffixRight[left]);
    if(!frontier.length||right<frontier.at(-1).right)frontier.push({left,right,sum:left+right,max:Math.max(left,right)});
  }
  const bestSum=[...frontier].sort((a,b)=>a.sum-b.sum||a.max-b.max||a.left-b.left)[0];
  const bestBalanced=[...frontier].sort((a,b)=>a.max-b.max||a.sum-b.sum||a.left-b.left)[0];
  const back=i=>{const v=[ids[i]];while(pin[i]>=0){i=pin[i];v.push(ids[i]);}return v.reverse();};
  const forward=i=>{const v=[ids[i]];while(pout[i]>=0){i=pout[i];v.push(ids[i]);}return v;};
  let longest=noncore[0];for(const i of noncore)if(din[i]>din[longest])longest=i;
  const longestPath=back(longest);
  must(longestPath.length===B+1,"longest witness");
  for(let i=1;i<longestPath.length;i++)must(adj[ix[longestPath[i-1]]].includes(longestPath[i]),"longest witness edge");
  const H=layer;
  const bad=noncore.find(i=>(fromCore[i]||din[i]>=H-1)&&(toCore[i]||dout[i]>=H-1));
  const tightness=bad===undefined?null:{vertex:ids[bad],prefix_unbounded_via_core:!!fromCore[bad],suffix_unbounded_via_core:!!toCore[bad],noncore_prefix_edges:din[bad],noncore_suffix_edges:dout[bad],noncore_prefix:back(bad),noncore_suffix:forward(bad)};
  const codes=Array.from(rank,(r,i)=>2*r+out[i]);
  must(codes.every(c=>c<255),"one-byte encoding");
  const dense=Array(82308).fill(255);for(let i=0;i<N;i++)dense[ids[i]]=codes[i];
  const maxRankVertices=ids.filter((v,i)=>rank[i]===H);
  return {
    report:{
      status:"COMPUTATIONAL_CANDIDATE_NO_LEAN",graph_generation_runs:0,scc_search_runs:0,source_bound_analysis_runs:1,
      valid_vertices:N,arrows_checked:edges,component_rank_orientation:orientation,edge_regions:regions,
      selected_core_vertices:core.length,selected_core_edges:421,selected159_ids_rows_adjacency_match:true,
      component_ids_min:Math.min(...comp),component_ids_max:Math.max(...comp),
      before_component_vertices:noncore.filter(i=>comp[i]<CID).length,
      after_component_vertices:noncore.filter(i=>comp[i]>CID).length,
      longest_noncore_path_edges:B,max_entry_edges:entry,max_exit_edges:exit,
      longest_before_component_path_edges:before,longest_after_component_path_edges:after,
      from_core_transient_vertices:fromCount,to_core_transient_vertices:toCount,neither_reachable_transient_vertices:neither,
      pareto_margin_bounds:frontier,best_sum:bestSum,best_balanced:bestBalanced,
      rank_max:H,peeling_layers:layers,
      forward_implications_checked:fchecks,backward_implications_checked:bchecks,
      local_deletion_certificate_checks:"PASS_ALL65540_SAVED_ARROWS",
      rank_zero_exactly_saved159:true,max_rank_vertex_count:maxRankVertices.length,
      radius_H_minus_one_counterexample_available:bad!==undefined,
      claim_scope:"Saved-graph computational certificate only. No Step coverage, physical cap, First228 witness, Lean theorem or P196 verdict."
    },
    certificate:{
      schema:"p196.saved-graph-deletion-rank-candidate.v1",verification:"COMPUTATIONAL_ONLY_NOT_LEAN",
      graph_blob:"c14527b3b8c114b9f526bc932aa2b290580a8974",
      graph_sha256:"a46eafac2e1f072151d95fb669a9fe2408064af6f5cc06cd6b4d241f95750d7a",
      core_blob:"172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f",
      core_sha256:"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",
      ids,core_ids:core.map(i=>ids[i]),rank:Array.from(rank),removed_out:Array.from(out),maximum_rank:H,
      code_encoding:"2*rank+removed_out; dense invalid IDs use255",rank_codes:codes
    },
    dense_codes:dense,
    tightness_candidate:tightness,
    longest_noncore_path:longestPath,
    max_rank_vertices:maxRankVertices
  };
}

const [graphPath,corePath,outDir]=process.argv.slice(2);
if(!graphPath||!corePath||!outDir)throw Error("Usage: node analyze_saved.mjs graph.json saved159.json NEW_OUTPUT_DIR");
if(existsSync(outDir+"/analysis_complete.json"))throw Error("Completed analysis exists; do not rerun.");
const graphRaw=readFileSync(graphPath,"utf8"),coreRaw=readFileSync(corePath,"utf8");
if(sha256(graphRaw)!=="a46eafac2e1f072151d95fb669a9fe2408064af6f5cc06cd6b4d241f95750d7a"||sha256(coreRaw)!=="97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df")throw Error("Input identity mismatch");
const result=analyzeSavedGraph(JSON.parse(graphRaw),JSON.parse(coreRaw));
mkdirSync(outDir,{recursive:true});
for(const name of ["certificate","dense_codes","tightness_candidate","longest_noncore_path","max_rank_vertices"])writeFileSync(outDir+"/"+name+".json",JSON.stringify(result[name])+"\n");
writeFileSync(outDir+"/analysis_complete.json",JSON.stringify(result.report,null,2)+"\n");
process.stdout.write(JSON.stringify(result.report,null,2)+"\n");
