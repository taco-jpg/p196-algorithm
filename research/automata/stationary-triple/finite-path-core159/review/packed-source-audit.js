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

function auditPackedSource(source, certificateText) {
  const certificate=JSON.parse(certificateText);
  const rankMap=new Map(certificate.ids.map((id,k)=>[id,certificate.rank_codes[k]]));
  function assert(x,m){if(!x)throw new Error(m);}
  function natDef(name){const m=source.match(new RegExp("def "+name+" : Nat := ([0-9]+)"));assert(m,"missing "+name);return Number(m[1]);}
  function parsePages(name){
    const marker="def "+name+" : Pages := ",start=source.indexOf(marker);
    assert(start>=0,"missing "+name);
    const end=source.indexOf("\ndef ",start+marker.length);
    const expr=source.slice(start+marker.length,end);
    const tokens=expr.match(/[()]|\.split|\.leaf|[0-9]+/g)||[];
    assert(tokens.join("")===expr.replace(/\s/g,""),"unknown token");
    let pos=0,leaves=0,splits=0,maxDepth=0;
    function take(x){assert(tokens[pos++]===x,"unexpected token");}
    function natural(){const t=tokens[pos++];assert(/^[0-9]+$/.test(t),"invalid numeral");return BigInt(t);}
    function go(depth){
      maxDepth=Math.max(maxDepth,depth);take("(");const kind=tokens[pos++];
      if(kind===".leaf"){const i=natural(),v=natural();take(")");leaves++;return {kind:"leaf",i,v};}
      assert(kind===".split","invalid node");const pivot=natural(),left=go(depth+1),right=go(depth+1);take(")");splits++;return {kind:"split",pivot,left,right};
    }
    const tree=go(1);assert(pos===tokens.length,"unconsumed tokens");
    return {tree,leaves,splits,maxDepth};
  }
  function page(n,i){while(n.kind==="split")n=i<n.pivot?n.left:n.right;return i===n.i?n.v:0n;}
  function read(bits,tree,i){const n=BigInt(i),b=BigInt(bits);return Number((page(tree,n/16n)/(2n**(b*(n%16n))))%(2n**b));}
  const count=natDef("count"),coreCount=natDef("coreCount");
  assert(count===82308&&coreCount===159,"wrong domain");
  const m=source.match(/def coreIds : List Nat := \[([0-9,\s]+)\]/);assert(m,"no core IDs");
  const coreIds=m[1].split(",").map(x=>Number(x.trim()));
  assert(JSON.stringify(coreIds)===JSON.stringify(certificate.core_ids),"coreIds mismatch");
  assert(new Set(coreIds).size===coreCount,"duplicate core IDs");
  const coreMap=new Map(coreIds.map((id,j)=>[id,j+1]));
  const rankTree=parsePages("rankPages"),coreTree=parsePages("corePages");
  let rankMismatches=0,coreMismatches=0,inverseMismatches=0,rankZeroMismatches=0;
  let boundFalseMax=0,boundTrueMax=0,zeroCount=0,invalidPositive=0;
  const directions={false:0,true:0};
  for(let i=0;i<count;i++){
    const code=read(4,rankTree.tree,i),v=read(8,coreTree.tree,i);
    const expected=rankMap.has(i)?rankMap.get(i):2;
    if(code!==expected)rankMismatches++;
    if(v!==(coreMap.get(i)||0))coreMismatches++;
    const candidate=(0<v&&v<=coreCount)?v-1:null;
    const checked=(candidate!==null&&coreIds[candidate]===i)?candidate:null;
    const rawRank=Math.floor(code/2),out=(code%2===1);
    const rank=rawRank===0?(checked===null?1:0):rawRank;
    if(rank===0)zeroCount++;
    if((rank===0)!==coreMap.has(i))rankZeroMismatches++;
    if(out){directions.true++;boundTrueMax=Math.max(boundTrueMax,rank);}
    else{directions.false++;boundFalseMax=Math.max(boundFalseMax,rank);}
    if(!rankMap.has(i)&&rawRank>0)invalidPositive++;
  }
  for(let j=0;j<coreCount;j++)if(read(8,coreTree.tree,coreIds[j])!==j+1)inverseMismatches++;
  assert(rankMismatches===0&&coreMismatches===0&&inverseMismatches===0&&rankZeroMismatches===0,"source correspondence failed");
  assert(zeroCount===159&&boundFalseMax===2&&boundTrueMax===6,"rank partition changed");
  return {
    schema:"p196-packed-source-correspondence-v1",
    verification:"COMPUTATIONAL_DATA_INTEGRITY_ONLY_NOT_A_LEAN_THEOREM",
    source_blob:"b337b2891276594dc343116fd51a7847010977f3",source_sha256:sha256(source),
    certificate_blob:"f1cb29f56bba3f03565530009ff45d2c550ddfa9",certificate_sha256:sha256(certificateText),
    count,coreCount,graph_vertex_count:rankMap.size,
    semantics:"Full .split/.leaf parse and branch/leaf-guard evaluation; read(bits,p,i)=(page(p,floor(i/16))/2^(bits*(i mod16))) mod2^bits; certifiedRank uses exact checked candidate.",
    rank_pages:{leaves:rankTree.leaves,splits:rankTree.splits,maxDepth:rankTree.maxDepth},
    core_pages:{leaves:coreTree.leaves,splits:coreTree.splits,maxDepth:coreTree.maxDepth},
    comparisons:{rank_ids:count,core_lookup_ids:count,inverse_core_ids:coreCount,rank_mismatches:rankMismatches,core_mismatches:coreMismatches,inverse_mismatches:inverseMismatches,rank_zero_mismatches:rankZeroMismatches},
    certified_rank:{zero_count:zeroCount,removedOut_false_count:directions.false,removedOut_true_count:directions.true,removedOut_false_max:boundFalseMax,removedOut_true_max:boundTrueMax},
    invalid_ids_positive_rank:invalidPositive,
    generated_graph:false,reran_scc:false,repeated_edge_census:false,
    scope:"The frozen candidate Lean literal expresses the saved rank certificate and159 lookup exactly. This audit does not establish the graph predicate, edge conditions, or P196."
  };
}
