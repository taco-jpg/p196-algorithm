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

function auditChunkedRankSources(inputs, originalSource, certificateText) {
  const certificate=JSON.parse(certificateText), baseNS="UniformSixRelaxationProbe.StationaryTripleRankData";
  function check(x,m){if(!x)throw new Error(m);}
  const declarations=new Map(),modules=[];
  function parseExpr(text,start,namespace) {
    let p=start;
    function ws(){while(/\s/.test(text[p]||"")&&p<text.length)p++;}
    function token(){ws();const m=text.slice(p).match(/^(?:[()]|[0-9]+|\.?[A-Za-z_][A-Za-z0-9_'.]*)/);check(m,"unknown expression token at"+p);p+=m[0].length;return m[0];}
    function natural(){const t=token();check(/^[0-9]+$/.test(t),"expected natural");return BigInt(t);}
    function go(){
      const t=token();
      if(t==="("){const k=token();let n;
        if(k===".leaf"||k==="Pages.leaf")n={k:"leaf",i:natural(),v:natural()};
        else if(k===".split"||k==="Pages.split"){const pivot=natural(),left=go(),right=go();n={k:"split",pivot,left,right};}
        else throw new Error("unsupported constructor"+k);
        check(token()===")","missing close");return n;
      }
      check(/^[A-Za-z_]/.test(t),"expected reference");return {k:"ref",name:t,namespace};
    }
    const tree=go();return {tree,end:p};
  }
  for(const input of inputs){
    check(typeof input.source==="string","no source");
    if(input.source_sha256)check(sha256(input.source)===input.source_sha256,"source digest mismatch "+input.module);
    const nss=[...input.source.matchAll(/^namespace ([A-Za-z_][A-Za-z0-9_.]*)\s*$/gm)].map(m=>m[1]);
    check(nss.length===1,"requires one explicit full namespace "+input.module);
    const ns=nss[0],names=[];
    for(const m of input.source.matchAll(/^def ([A-Za-z_][A-Za-z0-9_']*) : Pages :=\s*/gm)){
      const name=ns+"."+m[1];check(!declarations.has(name),"duplicate declaration");
      const parsed=parseExpr(input.source,m.index+m[0].length,ns);
      const rest=input.source.slice(parsed.end).trimStart();
      check(rest===""||/^(?:def |theorem |end(?: |\n)|#print |\/[-*]|--)/.test(rest),"trailing non-declaration expression");
      declarations.set(name,parsed.tree);names.push(name);
    }
    modules.push({module:input.module,source_blob:input.source_blob||null,source_sha256:sha256(input.source),pages_declarations:names});
  }
  const used=new Set(),active=new Set(),expanded=new Map();
  function resolve(tree){
    if(tree.k==="leaf")return tree;
    if(tree.k==="split")return {...tree,left:resolve(tree.left),right:resolve(tree.right)};
    let name=tree.name;
    if(!declarations.has(name))name=tree.namespace+"."+name;
    check(declarations.has(name),"unknown referenced Pages "+name);
    used.add(name);if(expanded.has(name))return expanded.get(name);
    check(!active.has(name),"recursive Pages reference");active.add(name);
    const out=resolve(declarations.get(name));active.delete(name);expanded.set(name,out);return out;
  }
  function root(name){const fq=baseNS+"."+name;check(declarations.has(fq),"missing main "+name);used.add(fq);return resolve(declarations.get(fq));}
  const rankTree=root("rankPages"),coreTree=root("corePages");
  function orig(name){
    const m=originalSource.match(new RegExp("def "+name+" : Pages :=\\s*"));check(m,"missing original");
    return parseExpr(originalSource,m.index+m[0].length,baseNS).tree;
  }
  function canonical(t){
    if(t.k==="leaf")return "L("+t.i+","+t.v+")";
    check(t.k==="split","unexpanded node");return "S("+t.pivot+","+canonical(t.left)+","+canonical(t.right)+")";
  }
  const rankCanonical=canonical(rankTree),coreCanonical=canonical(coreTree);
  check(rankCanonical===canonical(orig("rankPages")),"expanded original rank tree differs");
  check(coreCanonical===canonical(orig("corePages")),"expanded original core tree differs");
  const main=inputs.find(x=>x.module==="P196.UniformSixRelaxationProbe.StationaryTripleRankData");
  check(main,"missing Data module");
  function natDef(name){const m=main.source.match(new RegExp("def "+name+" : Nat := ([0-9]+)"));check(m,"missing nat");return Number(m[1]);}
  const count=natDef("count"),coreCount=natDef("coreCount");check(count===82308&&coreCount===159,"counts");
  const coreMatch=main.source.match(/def coreIds : List Nat := \[([0-9,\s]+)\]/);check(coreMatch,"missing coreIds");
  const coreIds=coreMatch[1].split(",").map(x=>Number(x.trim()));check(JSON.stringify(coreIds)===JSON.stringify(certificate.core_ids),"core IDs changed");
  const rankMap=new Map(certificate.ids.map((id,k)=>[id,certificate.rank_codes[k]])),coreMap=new Map(coreIds.map((id,j)=>[id,j+1]));
  function page(t,i){while(t.k==="split")t=i<t.pivot?t.left:t.right;check(t.k==="leaf","bad leaf");return t.i===i?t.v:0n;}
  function read(bits,t,i){const n=BigInt(i);return Number(page(t,n/16n)/(2n**(BigInt(bits)*(n%16n)))%(2n**BigInt(bits)));}
  let zeroCount=0,backMax=0,forwardMax=0,backCount=0,forwardCount=0;
  for(let i=0;i<count;i++){
    const code=read(4,rankTree,i),v=read(8,coreTree,i);
    check(code===(rankMap.has(i)?rankMap.get(i):2),"rank code mismatch at"+i);
    check(v===(coreMap.get(i)||0),"core lookup mismatch at"+i);
    const candidate=0<v&&v<=coreCount?v-1:null;
    const checked=candidate!==null&&coreIds[candidate]===i?candidate:null;
    const raw=Math.floor(code/2),rank=raw===0?(checked===null?1:0):raw,out=code%2===1;
    check((rank===0)===coreMap.has(i),"zero set mismatch");
    if(rank===0)zeroCount++;
    if(out){forwardCount++;forwardMax=Math.max(forwardMax,rank);}else{backCount++;backMax=Math.max(backMax,rank);}
  }
  const chunkModules=modules.filter(x=>x.module.includes(".StationaryTripleRankDataChunks."));
  const unused=chunkModules.flatMap(x=>x.pages_declarations).filter(x=>!used.has(x));
  check(unused.length===0,"unused chunk declarations");
  return {
    schema:"p196-chunked-data-source-correspondence-v1",verification:"COMPUTATIONAL_DATA_INTEGRITY_ONLY_NOT_A_LEAN_THEOREM",
    original_source_blob:"b337b2891276594dc343116fd51a7847010977f3",original_source_sha256:sha256(originalSource),
    saved_certificate_blob:"f1cb29f56bba3f03565530009ff45d2c550ddfa9",saved_certificate_sha256:sha256(certificateText),
    source_bindings:modules,chunk_modules:chunkModules.length,used_pages_declarations:used.size,unused_chunk_declarations:unused,
    expanded_rank_tree_identical:true,expanded_core_tree_identical:true,expanded_rank_tree_sha256:sha256(rankCanonical),expanded_core_tree_sha256:sha256(coreCanonical),
    compared_rank_ids:count,compared_core_lookup_ids:count,exact_core_ids:coreCount,mismatches:0,
    certified_rank:{zero_count:zeroCount,removedOut_false_count:backCount,removedOut_false_max:backMax,removedOut_true_count:forwardCount,removedOut_true_max:forwardMax},
    generated_graph:false,regenerated_rank_certificate:false,reran_scc:false,queried_edges:false,
    scope:"Only repaired literal source integrity and exact correspondence with the frozen saved rank certificate; actual compilation, replay and axiom audit are separate gates."
  };
}
