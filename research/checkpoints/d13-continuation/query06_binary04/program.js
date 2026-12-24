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

function savedGapIntervalModule(gapModule) {
  "use strict";
  const LIMIT=Object.freeze({nodes:23368,transitions:43792,product_ms:20000,overall_ms:55000,result_bytes:8388608});
  const INPUTS=[
    {name:"original159",blob:"172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f",sha256:"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",bytes:9570},
    {name:"savedSix",blob:"642a5de5fa93045b2b7ec841391702f179562c58",sha256:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",bytes:1412837},
    {name:"fifthParent",blob:"2391bdd08bb968944f1ee521346b67cd1f5dc36b",sha256:"e4a28bbcf8c83769989838e5fbcce156ce4e89b0d3e8d7b410ba9af996dc124c",bytes:805512}
  ];
  const MODES={
    binary_last:{
      module:"P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet",
      source_blob:"70e760a0cbd77d62195104303b54ba6a164c1b77",
      source_sha256:"1dba78ca76468431613bb1ecd1eb2fb81a9eb22d5850cf289d2a5e95406c137f",
      source_bytes:35891,
      endpoints:["coefficient_prefix_high_last_bounds","first228_coefficient_prefix_high_last_bounds","coefficient_prefix_binary_last_bounds","first228_coefficient_prefix_binary_last_bounds"],
      lows:[null,null,null,null,null,null,null],
      terminal_source_inlet_index:6,
      terminal_bounds:{lower_offset:2,lower_inlet_factor:4,upper_offset:6,upper_inlet_factor:2}
    }
  };
  const COL=["w","z","x"],U=[2,4,8,16,14,10],V=[8,16,14,9,0,0,0];
  const N=159,S=2911,O=2913,MIDDLE=2915,B=2921,OLD_EDGES=5474;
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bytes=s=>unescape(encodeURIComponent(s)).length;
  const jsonEqual=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  function canonical(x){
    if(Array.isArray(x))return x.map(canonical);
    if(x&&typeof x==="object"){const y={};for(const k of Object.keys(x).sort())y[k]=canonical(x[k]);return y;}
    return x;
  }
  function inputMapping(rawBase,rawSix,rawParent){
    const raw=[rawBase,rawSix,rawParent];
    raw.forEach((s,i)=>need(typeof s==="string"&&bytes(s)===INPUTS[i].bytes&&sha256Utf8(s)===INPUTS[i].sha256,"exact raw input "+INPUTS[i].name));
    const [input,savedSix,saved]=raw.map(JSON.parse);
    need(input.schema==="p196-saved-scc-history-input-v1"&&input.node_count===N&&input.edge_count===421,"base identity");
    need(jsonEqual(input.clock,U)&&input.base_graph_regenerated===false,"base clock/provenance");
    need(savedSix.schema==="p196-saved-six-row-support-lift-v1"&&savedSix.lifted_five_row_states===S&&savedSix.remaining_six_row_arrows===5453,"saved six identity");
    need(saved.schema==="p196-saved-high-inlet-twelve-hidden-product-v1"&&saved.product_nodes===B&&saved.remaining_product_transitions===OLD_EDGES,"current parent identity");
    need(saved.input_sha256===INPUTS[0].sha256&&saved.label_source_sha256===INPUTS[1].sha256,"parent input bindings");
    need(saved.status==="COMPUTATIONAL_ONLY_PENDING_LEAN"&&saved.graph.every_parent_id_preserved===true&&saved.graph.all_parent_payloads_preserved===true&&saved.graph.all_inherited_contexts_and_masks_retained===true,"saved inherited contexts");
    const rows=input.rows,original=input.original_ids,five=savedSix.graph.five_row_nodes;
    const parentNodes=saved.graph.nodes,parentAdj=saved.graph.adjacency;
    const middleNodes=saved.graph.parent_node_payloads,ancestorNodes=saved.graph.ancestor_node_payloads;
    need(rows.length===N&&original.length===N&&new Set(original).size===N,"base label lengths");
    need(five.length===S&&savedSix.graph.old_history_codes.length===2314&&savedSix.graph.adjacency.length===S,"saved six lengths");
    need(parentNodes.length===B&&parentAdj.length===B&&middleNodes.length===MIDDLE&&ancestorNodes.length===O,"full inherited payload lengths");
    need(jsonEqual(saved.graph.node_fields,["parent_id","twelve_prefix_code"])&&jsonEqual(saved.graph.parent_node_fields,["parent_product_id","new_prefix_code"])&&jsonEqual(saved.graph.ancestor_node_fields,["parent_five_row_id","prefix_code"]),"exact inherited payload schemas");
    const lows=rows.map(r=>{
      need(nat(r.p)&&r.p<6&&COL.every(c=>nat(r[c])&&r[c]<=18)&&(r.b===0||r.b===1),"base row bounds");
      const lz=Math.floor((r.w+r.b)/10),lx=Math.floor((r.z+lz)/10);need(lz<=1&&lx<=1,"derived low bounds");return [r.b,lz,lx];
    });
    const origAdj=input.adjacency.map((a,u)=>{
      need(Array.isArray(a)&&new Set(a).size===a.length,"base edge uniqueness");
      for(const v of a)need(nat(v)&&v<N&&rows[v].p===(rows[u].p+1)%6,"base clock edge");
      return new Set(a);
    });
    need(origAdj.length===N&&input.adjacency.reduce((n,a)=>n+a.length,0)===421,"base edge count");
    const code4=p=>((p[0]*N+p[1])*N+p[2])*N+p[3],pathKeys=new Set();
    for(let i=0;i<S;i++){
      const f=five[i],p=f.path;
      need(Array.isArray(p)&&p.length===5&&p.every(v=>nat(v)&&v<N),"saved five-row path");
      need(nat(f.old_source_history_id)&&nat(f.old_target_history_id)&&f.old_source_history_id<2314&&f.old_target_history_id<2314,"original history ID");
      need(savedSix.graph.old_history_codes[f.old_source_history_id]===code4(p.slice(0,4))&&savedSix.graph.old_history_codes[f.old_target_history_id]===code4(p.slice(1,5)),"original history projection");
      for(let j=0;j<4;j++)need(origAdj[p[j]].has(p[j+1]),"saved base edge");
      const k=p.join(",");need(!pathKeys.has(k),"saved five path uniqueness");pathKeys.add(k);
    }
    function payloads(a,target,radix,label){
      const keys=new Set();
      for(const q of a){
        need(Array.isArray(q)&&q.length===2&&nat(q[0])&&q[0]<target&&nat(q[1])&&q[1]<radix,label+" payload");
        const k=q[0]*radix+q[1];need(!keys.has(k),label+" uniqueness");keys.add(k);
      }
    }
    payloads(ancestorNodes,S,512,"old eight");
    payloads(middleNodes,O,512,"old successor");
    payloads(parentNodes,MIDDLE,1728,"old twelve");
    const base=parentNodes.map(q=>five[ancestorNodes[middleNodes[q[0]][0]][0]]);
    const parentSets=parentAdj.map((a,u)=>{
      need(Array.isArray(a)&&new Set(a).size===a.length,"current edge uniqueness");
      for(const v of a){
        need(nat(v)&&v<B,"current target ID");
        for(let j=0;j<4;j++)need(base[u].path[j+1]===base[v].path[j],"current five-row overlap");
        const su=ancestorNodes[middleNodes[parentNodes[u][0]][0]][0],sv=ancestorNodes[middleNodes[parentNodes[v][0]][0]][0];
        need(savedSix.graph.adjacency[su].includes(sv),"current exact saved-six edge");
      }
      return new Set(a);
    });
    need(parentAdj.reduce((n,a)=>n+a.length,0)===OLD_EDGES,"current edge count");
    need(savedSix.support_checks.length===1805,"saved case count");
    return {input,savedSix,saved,rows,original,lows,five,parentNodes,parentAdj,parentSets,middleNodes,ancestorNodes,base};
  }
  function validateInterval(entry,mode){
    need(entry&&typeof entry==="object","actual interval acceptance required");
    for(const k of ["master_raw","target_raw","source_raw","audit_source_raw","build_log_raw","replay_log_raw","audit_log_raw"])need(typeof entry[k]==="string","interval raw "+k);
    need(/^[0-9a-f]{64}$/.test(entry.expected_master_sha256)&&/^[0-9a-f]{64}$/.test(entry.expected_target_sha256),"reviewed actual receipt pins");
    need(sha256Utf8(entry.master_raw)===entry.expected_master_sha256&&sha256Utf8(entry.target_raw)===entry.expected_target_sha256,"interval receipt byte pins");
    need(bytes(entry.source_raw)===mode.source_bytes&&sha256Utf8(entry.source_raw)===mode.source_sha256,"actual exact interval source");
    const m=JSON.parse(entry.master_raw),t=JSON.parse(entry.target_raw);
    const ep=mode.endpoints.map(e=>mode.module.slice(5)+"."+e);
    need(t.status==="passed"&&t.stage==="complete"&&t.module===mode.module&&t.source_sha256===mode.source_sha256&&/^[0-9a-f]{64}$/.test(t.object_sha256),"passed interval source/object target");
    need(jsonEqual(m.targets[mode.module],t)&&jsonEqual(t.endpoints,ep),"raw interval target selector and endpoints");
    for(const k of ["source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"])need(t[k]===true,"unchanged interval "+k);
    need(m.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&m.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&m.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f","official interval runtime");
    const logs=[entry.build_log_raw,entry.replay_log_raw,entry.audit_log_raw],acts=[t.build,t.replay,t.endpoint_audit];
    for(let i=0;i<3;i++){
      const a=acts[i];
      need(a&&a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false,"actual interval zero action");
      need(a.LEAN_NUM_THREADS==="1"&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&Array.isArray(a.cpu_affinity)&&a.cpu_affinity.length===1,"interval action resources");
      need(a.LEAN_PATH===m.LEAN_PATH&&sha256Utf8(logs[i])===a.log_sha256,"interval logs/context");
      need(m.actions.some(x=>jsonEqual(x,a)),"original interval action selector");
    }
    need(jsonEqual(t.build.command,[m.compiler,"-j1","-DwarningAsError=true","-o",t.object,t.source]),"strict actual object build");
    need(jsonEqual(t.replay.command,[m.checker,mode.module]),"official same-object replay");
    need(t.endpoint_audit.command.length===4&&jsonEqual(t.endpoint_audit.command.slice(0,3),[m.compiler,"-j1","-DwarningAsError=true"]),"import-only endpoint audit");
    const audit="import "+mode.module+"\n"+ep.map(e=>"#print axioms "+e+"\n").join("");
    need(entry.audit_source_raw===audit&&sha256Utf8(audit)===t.audit_source_sha256,"exact imported endpoint source");
    const parseAxioms=log=>{
      const found={};let match;
      const re=/'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms/g;
      while((match=re.exec(log))!==null){
        const name=match[1]||match[3];need(!Object.prototype.hasOwnProperty.call(found,name),"duplicate audit declaration");
        found[name]=match[1]?match[2].split(",").map(x=>x.trim()).filter(Boolean):[];
      }
      need(jsonEqual(Object.keys(found).sort(),ep.slice().sort()),"complete imported endpoint inventory");
      for(const names of Object.values(found))need(names.every(x=>["propext","Quot.sound","Classical.choice"].includes(x)),"allowed axiom inventory");
      return found;
    };
    need(jsonEqual(parseAxioms(entry.build_log_raw),t.build_axioms)&&jsonEqual(parseAxioms(entry.audit_log_raw),t.axioms)&&jsonEqual(t.axioms,t.build_axioms),"actual interval axiom maps");
    return {module:mode.module,source_sha256:mode.source_sha256,object_sha256:t.object_sha256,master_sha256:entry.expected_master_sha256,target_sha256:entry.expected_target_sha256,master_status_preserved:m.status,selected_target_status:t.status,endpoint_count:ep.length,axioms:t.axioms};
  }

  function verifyFiltered(f,ctx){
    need(f&&f.status==="COMPLETE"&&Array.isArray(f.adjacency)&&f.adjacency.length===B,"complete gap filter required");
    need(Array.isArray(f.rejected)&&Array.isArray(f.cases)&&f.cases.length===1797,"bounded exact filter certificates");
    const rejected=new Map();
    for(const r of f.rejected){
      need(r&&nat(r.u)&&r.u<B&&nat(r.v)&&r.v<B&&nat(r.column_mask)&&r.column_mask>0&&r.column_mask<8,"gap cut shape");
      const key=r.u*B+r.v;need(!rejected.has(key)&&ctx.parentSets[r.u].has(r.v),"gap cut exact old edge");
      need(ctx.rows[ctx.base[r.u].path[0]].p%2===0,"gap cut even-start edge only");
      need(Array.isArray(r.case_ids)&&r.case_ids.length===3&&r.case_ids.every(i=>nat(i)&&i<1805),"gap cut three saved-case references");rejected.set(key,r);
    }
    let count=0,previous=-1;
    for(const c of f.cases){
      need(c&&nat(c.saved_case_index)&&c.saved_case_index>previous&&c.saved_case_index<1805&&c.complete===true,"ordered complete gap cases");
      previous=c.saved_case_index;
      need(jsonEqual(c.parameters,ctx.savedSix.support_checks[previous].parameters),"gap case exact original ports");
      need(["SUPPORTED","UNSUPPORTED"].includes(c.status),"gap status");
      if(c.status==="UNSUPPORTED")need(c.witness===null&&c.method==="EXHAUSTIVE_FALSE","only complete exhaustive failure cuts");
      else need(["SAVED_WITNESS","ALTERNATIVE_WITNESS"].includes(c.method)&&Array.isArray(c.witness)&&c.witness.length===10&&c.witness.every((v,i)=>nat(v)&&v<((i%2)?2:19)),"bounded saved or alternative same witness");
    }
    const caseMap=new Map(f.cases.map(c=>[c.saved_case_index,c]));
    const byPorts=new Map(f.cases.map(c=>[c.parameters.join(","),c]));
    need(byPorts.size===f.cases.length,"unique exact port cases");
    const highs=ctx.rows.map(r=>{
      const hx=Math.floor((r.x+Math.floor(U[r.p]/10))/10),hz=Math.floor((r.z+hx)/10);
      return [Math.floor((r.w+hz)/10),hz,hx];
    });
    for(let u=0;u<B;u++){
      const a=f.adjacency[u];need(Array.isArray(a)&&new Set(a).size===a.length,"gap adjacency uniqueness");
      let order=-1;
      for(const v of a){need(ctx.parentSets[u].has(v),"gap never adds edge");const pos=ctx.parentAdj[u].indexOf(v);need(pos>order,"gap preserves old edge order");order=pos;}
      const keep=new Set(a);count+=a.length;
      for(const v of ctx.parentAdj[u]){
        need(keep.has(v)!==rejected.has(u*B+v),"gap exact retained/rejected partition");
        if(ctx.rows[ctx.base[u].path[0]].p%2===0){
          const ids=ctx.base[u].path.concat([ctx.base[v].path[4]]),caseIds=[];let mask=0;
          for(let c=0;c<3;c++){
            const ports=ids.map(i=>ctx.rows[i][COL[c]]).concat(ids.slice(0,5).map(i=>ctx.lows[i][c]),ids.slice(0,5).map(i=>highs[i][c]));
            const cert=byPorts.get(ports.join(","));need(cert!==undefined,"every even edge/column has its exact certified ports");
            caseIds.push(cert.saved_case_index);if(cert.status==="UNSUPPORTED")mask|=1<<c;
          }
          need(keep.has(v)===(mask===0),"gap retains exactly the fully supported even arrows");
          if(mask){const cut=rejected.get(u*B+v);need(cut.column_mask===mask&&jsonEqual(cut.case_ids,caseIds),"exact w/z/x cut mask and case IDs");}
        }
      }
      if(ctx.rows[ctx.base[u].path[0]].p%2===1)need(jsonEqual(a,ctx.parentAdj[u]),"gap odd arrows unchanged");
    }
    for(const r of f.rejected){
      need(r.case_ids.every(i=>nat(i)&&caseMap.has(i)),"gap cut references certified cases");
      need(r.case_ids.some(i=>caseMap.get(i).status==="UNSUPPORTED"),"gap cut has an exhaustive unsupported case");
    }
    need(count+f.rejected.length===OLD_EDGES,"gap edge accounting");
    return count;
  }
  let consumed=false;
  function preflightSavedFifthGapInterval(rawBase,rawSix,rawParent){
    const x=inputMapping(rawBase,rawSix,rawParent);
    return {status:"MAPPING_ONLY_NO_PREDICATE_OR_SEARCH",inputs:INPUTS,parent_nodes:B,parent_edges:OLD_EDGES,original_rows:x.rows.length,saved_five_row_paths:x.five.length,
      modes:Object.fromEntries(Object.entries(MODES).map(([k,v])=>[k,{module:v.module,source_sha256:v.source_sha256,lows:v.lows,terminal_source_inlet_index:v.terminal_source_inlet_index,terminal_bounds:v.terminal_bounds}])),
      limits:LIMIT,query_invocations:0};
  }

  function refineSavedFifthByGapAndInterval(rawBase,rawSix,rawParent,acceptanceBundle){
    need(!consumed,"combined module already consumed");
    consumed=true;
    const overallStarted=Date.now();
    let stage="input_and_acceptance",gapCalls=0,statistics={};
    try {
      need(gapModule&&typeof gapModule.filterSavedFifthBySameWitnessGap==="function","pinned gap module dependency");
      need(acceptanceBundle&&acceptanceBundle.mode==="binary_last","explicit reviewed binary_last mode; no weaker fallback");
      const mode=MODES[acceptanceBundle.mode],L=mode.lows;
      const ctx=inputMapping(rawBase,rawSix,rawParent);
      const acceptedInterval=validateInterval(acceptanceBundle.interval,mode);
      const {input,savedSix,saved,rows,original,lows,base,parentNodes,parentAdj,middleNodes,ancestorNodes}=ctx;
      stage="same_witness_gap_filter";
      gapCalls++;
      const filtered=gapModule.filterSavedFifthBySameWitnessGap(rawBase,rawSix,rawParent,acceptanceBundle);
      if(!filtered||filtered.status!=="COMPLETE")return {schema:"p196-saved-fifth-gap-interval-product-v1",status:"INCOMPLETE",stage,reason:filtered&&filtered.reason||"gap component did not complete",statistics:filtered&&filtered.statistics||{},bindings:{inputs:INPUTS,interval:acceptedInterval,gap:filtered&&filtered.bindings||null},execution:{combined_calls:1,gap_calls:gapCalls,product_started:false,analysis_started:false,no_adoptable_adjacency:true}};
      const gapEdges=verifyFiltered(filtered,ctx),filteredAdj=filtered.adjacency;
      statistics={gap_edges:gapEdges,gap_rejected:filtered.rejected.length};
      stage="interval_product";
      const productStarted=Date.now();
      const deadline=()=>need(Date.now()-productStarted<=LIMIT.product_ms&&Date.now()-overallStarted<=LIMIT.overall_ms,"combined resource deadline");
      const token=(id,c)=>({v:rows[id][COL[c]],l:lows[id][c],p:rows[id].p%2});
      const prefixMatch=(q,s)=>s.v===V[q]&&s.p===q%2;
      const startToken=s=>s.v===8&&s.p===0;
      const outside=(sourceLow,v)=>v<2+4*sourceLow||v>6+2*sourceLow;
      // States0..6 record the matched prefix length. States7/8 are q7 with
      // the actual last SOURCE inlet0/1. The incoming TARGET inlet is not read.
      function advance(q,s){
        need(nat(q)&&q<9&&(s.l===0||s.l===1),"DFA state and actual binary inlet range");
        if(q>=7&&s.p===1&&outside(q-7,s.v))return -1;
        if(q<7&&prefixMatch(q,s))return q===6?7+s.l:q+1;
        return startToken(s)?1:0;
      }
      function directMask(ids){
        need(ids.length===8,"direct eight-row length");
        let mask=0;
        for(let c=0;c<3;c++){
          let match=true;
          for(let k=0;k<7;k++)if(!prefixMatch(k,token(ids[k],c)))match=false;
          const sourceLow=token(ids[6],c).l,end=token(ids[7],c);
          if(match&&end.p===1&&outside(sourceLow,end.v))mask|=1<<c;
        }
        return mask;
      }
      const scan=ts=>{
        let q=0;for(let i=0;i<ts.length;i++){q=advance(q,ts[i]);if(q<0)return i;}return -1;
      };
      function directTokenFailure(ts){
        for(let end=7;end<ts.length;end++){
          const begin=end-7;let matches=true;
          for(let k=0;k<7;k++)if(ts[begin+k].v!==V[k]||ts[begin+k].p!==k%2)matches=false;
          if(matches&&ts[end].p===1&&
            (ts[end].v<2+4*ts[begin+6].l||ts[end].v>6+2*ts[begin+6].l))return end;
        }
        return -1;
      }

      let syntheticControls=0;
      const prefix=V.map((v,i)=>({v,l:0,p:i%2}));
      for(let n=0;n<=7;n++){need(scan(prefix.slice(0,n))===-1,"proper prefix retained");syntheticControls++;}
      for(let first=0;first<=1;first++)for(let sourceLow=0;sourceLow<=1;sourceLow++)
        for(let v=0;v<=18;v++)for(let last=0;last<=1;last++){
          const p=prefix.map(s=>({...s}));p[0].l=first;p[6].l=sourceLow;
          const word=p.concat([{v,l:last,p:1}]),expected=outside(sourceLow,v)?7:-1;
          need(scan(word)===expected&&directTokenFailure(word)===expected,"all19 targets x low6 x first/final bits");
          need(advance(6,p[6])===7+sourceLow,"q7 stores the actual source low6");
          need(advance(7+sourceLow,word[7])===(outside(sourceLow,v)?-1:0),"target inlet never substitutes for stored low6");
          syntheticControls+=3;
          for(let rotation=0;rotation<8;rotation++){
            const ring=Array.from({length:16},(_,i)=>word[(rotation+i)%8]);
            need(scan(ring)===directTokenFailure(ring),"all terminal cases across every cyclic eight-row seam");
            syntheticControls++;
          }
        }
      for(let sourceLow=0;sourceLow<=1;sourceLow++)for(let i=0;i<7;i++){
        const p=prefix.map(s=>({...s}));p[6].l=sourceLow;p[i].v=(p[i].v+1)%19;
        need(scan(p.concat([{v:1,l:0,p:1}]))===-1,"coefficient mismatch retained");syntheticControls++;
      }
      for(let sourceLow=0;sourceLow<=1;sourceLow++)for(let sourceBits=0;sourceBits<64;sourceBits++){
        const p=prefix.map((s,i)=>({...s,l:i===6?sourceLow:(sourceBits>>i)&1}));
        for(let last=0;last<=1;last++){
          need(scan(p.concat([{v:1,l:last,p:1}]))===7,"every first-six source-inlet assignment is free");
          need(scan(p.map(s=>({...s,p:1-s.p})).concat([{v:1,l:last,p:0}]))===-1,"odd start ignored for every source inlet assignment");
          syntheticControls+=2;
        }
      }
      for(let q=0;q<9;q++)for(let inlet=0;inlet<=1;inlet++){
        need(advance(q,{v:8,l:inlet,p:0})===1,"fresh even eight restarts with either inlet");
        need(advance(q,{v:8,l:inlet,p:1})===(q===7?-1:0),"odd eight cannot start; q7 uses its stored bit");
        syntheticControls+=2;
      }
      need(V.slice(1).every(v=>v!==8),"unique prefix start value");
      need(V.slice(1,6).join(",")!==V.slice(2,7).join(","),"long suffix six/seven distinct");
      const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
      const compat=base.map(f=>COL.map((_,c)=>{
        let mask=0;
        // Initial7/8 are the two existential choices for an unknown prehistory
        // source inlet. After five known rows, any surviving q7 bit is actual.
        for(let initial=0;initial<9;initial++){
          let q=initial;
          for(const id of f.path){q=advance(q,token(id,c));if(q<0)break;}
          if(q>=0)mask|=1<<q;
        }
        need(pop(mask)>=1&&pop(mask)<=2,"at most two states per column after the actual five-row suffix");
        need(pop(mask&((1<<6)|(1<<7)|(1<<8)))<=1,"at most one long prefix, including its actual terminal bit");
        const actualLastLow=lows[f.path[4]][c];
        if(mask&(1<<7))need(actualLastLow===0,"compatible q7-low0 is bound to the actual last source row");
        if(mask&(1<<8))need(actualLastLow===1,"compatible q7-low1 is bound to the actual last source row");
        return mask;
      }));
      const unpack=code=>[code%9,Math.floor(code/9)%9,Math.floor(code/81)];
      const pack=q=>q[0]+9*q[1]+81*q[2];
      const nodes=[],adj=[],discovery=[],depth=[],seedIds=[],byKey=new Map(),copies=new Uint8Array(B);
      function intern(parent,code,previous){
        need(nat(parent)&&parent<B&&nat(code)&&code<729,"product node bounds");
        const key=parent*729+code;if(byKey.has(key))return byKey.get(key);
        const q=unpack(code);
        for(let c=0;c<3;c++){
          need((compat[parent][c]&(1<<q[c]))!==0,"true saved suffix compatibility");
          if(q[c]>=7)need(q[c]===7+lows[base[parent].path[4]][c],"terminal state uses the prior/source row inlet");
        }
        const id=nodes.length;need(id<LIMIT.nodes&&++copies[parent]<=8,"eight-copy product bound");
        nodes.push([parent,code]);adj.push([]);discovery.push(previous);depth.push(previous<0?0:depth[previous]+1);byKey.set(key,id);return id;
      }
      for(let i=0;i<B;i++){
        const q=[0,0,0];
        for(const id of base[i].path)for(let c=0;c<3;c++){q[c]=advance(q[c],token(id,c));need(q[c]>=0,"five rows cannot finish a new eight-row window");}
        need(q.every(x=>x<=5),"canonical five-row seed has no unknown terminal inlet");
        seedIds.push(intern(i,pack(q),-1));
      }

      function context7(id){
        const extra=[];let a=id;
        for(let k=0;k<2&&discovery[a]>=0;k++){extra.push(base[nodes[a][0]].path[4]);a=discovery[a];}
        return base[nodes[a][0]].path.concat(extra.reverse());
      }
      const cuts=[];let evaluations=0,directChecks=0;
      for(let at=0;at<nodes.length;at++){
        if((at&127)===0)deadline();
        const [parent,code]=nodes[at],current=unpack(code);
        for(const next of filteredAdj[parent]){
          need(++evaluations<=LIMIT.transitions,"candidate product arrow bound");
          const last=base[next].path[4],nq=[];let mask=0;
          for(let c=0;c<3;c++){nq[c]=advance(current[c],token(last,c));if(nq[c]<0)mask|=1<<c;}
          const word=context7(at);
          if(word.length===7){need(directMask(word.concat([last]))===mask,"DFA equals direct rule on actual discovery history");directChecks++;}
          if(mask){need(word.length===7,"cut has a real eight-row history");cuts.push([at,next,mask,word.concat([last])]);}
          else adj[at].push(intern(next,pack(nq),at));
        }
      }
      const edgeCount=adj.reduce((n,a)=>n+a.length,0);
      need(evaluations===edgeCount+cuts.length,"complete interval accounting");
      const oldCycle=saved.analysis.cycle;
      need(oldCycle&&oldCycle.length===12&&oldCycle.rows.length===12,"exact saved current twelve-cycle");
      const expectedFields=["product_id","parent_id","ancestor_95053_id","parent_five_row_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","old_eight_prefix_code","eight_sixteen_prefix_code","twelve_prefix_code"];
      need(jsonEqual(oldCycle.row_fields,expectedFields),"current literal schema");
      const oldCycleIds=oldCycle.rows.map(r=>r[0]),oldDense=oldCycle.rows.map(r=>r[4]);
      need(jsonEqual(oldCycleIds,[2,756,1177,1957,2436,2572,543,846,1474,2097,2379,2738]),"current complete literal IDs");
      need(jsonEqual(oldDense,[127,139,25,45,77,109,125,148,0,41,60,100]),"current literal dense rows");
      for(let i=0;i<12;i++){
        const u=oldCycleIds[i],v=oldCycleIds[(i+1)%12],r=oldCycle.rows[i],d=oldDense[i],middle=parentNodes[u][0],a=middleNodes[middle][0],s=rows[d];
        need(base[u].path[4]===d&&middle===r[1]&&parentNodes[u][1]===r[15],"current literal parent context");
        need(a===r[2]&&middleNodes[middle][1]===r[14]&&ancestorNodes[a][0]===r[3]&&ancestorNodes[a][1]===r[13],"current literal all ancestor contexts");
        need(jsonEqual(r.slice(5,13),[original[d],s.p,s.w,s.z,s.x,s.b,lows[d][1],lows[d][2]]),"current literal recorded coefficients and ports");
        need(parentAdj[u].includes(v),"current literal true old closing edge");
        for(let j=0;j<5;j++)need(base[u].path[j]===oldDense[((i-4+j)%12+12)%12],"current literal actual five-row wraps");
      }
      const literalMasks=oldDense.map((_,i)=>directMask(Array.from({length:8},(_,j)=>oldDense[(i+j)%12])));
      need(literalMasks[4]===1&&literalMasks.every((m,i)=>i===4||m===0),"saved literal exact even w-only interval violation");
      const literalRotations=[];
      for(let rotation=0;rotation<12;rotation++){
        let q=unpack(nodes[seedIds[oldCycleIds[rotation]]][1]),rejected=null;
        const history=base[oldCycleIds[rotation]].path.slice();
        for(let step=1;step<=19;step++){
          const next=oldCycleIds[(rotation+step)%12],last=base[next].path[4];history.push(last);
          const nq=q.map((s,c)=>advance(s,token(last,c)));let mask=0;
          for(let c=0;c<3;c++)if(nq[c]<0)mask|=1<<c;
          if(mask){need(history.length>=8&&directMask(history.slice(-8))===mask,"rotated saved literal direct interval control");rejected={rotation,appended_rows:step,mask,word:history.slice(-8)};break;}
          q=nq;
        }
        need(rejected!==null,"every saved literal rotation fails the new DFA");literalRotations.push(rejected);
      }

      const uniformDense=U.map((v,p)=>rows.findIndex(r=>r.p===p&&r.w===v&&r.z===v&&r.x===v&&r.b===Math.floor(v/10)));
      need(uniformDense.every(i=>i>=0),"uniform reference fixed row lookup");
      const uniformParent=saved.controls.uniform_reference_six_cycle_product_ids;
      need(jsonEqual(uniformParent,[70,827,1445,2122,2417,2784]),"exact uniform current parent IDs");
      const uniformProduct=[];
      for(let p=0;p<6;p++){
        const b=uniformParent[p];
        for(let j=0;j<5;j++)need(base[b].path[j]===uniformDense[(p+j)%6],"uniform current parent five-row context");
        uniformProduct.push(seedIds[b]);
      }
      for(let p=0;p<6;p++){
        need(filteredAdj[uniformParent[p]].includes(uniformParent[(p+1)%6]),"same-witness guard retains uniform seam");
        need(adj[uniformProduct[p]].includes(uniformProduct[(p+1)%6]),"interval DFA retains uniform seam and contexts");
      }
      need(uniformProduct.some(u=>nodes[u][1]!==0),"uniform control exercises nonzero DFA progress");
      deadline();stage="single_scc_analysis";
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

      const endRow=u=>base[nodes[u][0]].path[4];
      const nonreference=u=>{const r=rows[endRow(u)];return r.x!==U[r.p];};
      const summaries=members.map((m,id)=>({id,nodes:m.length,cyclic:m.length>1||adj[m[0]].includes(m[0]),nonreference_x_nodes:m.reduce((s,u)=>s+(nonreference(u)?1:0),0)}));
      const cyclicSummaries=summaries.filter(s=>s.cyclic),nonrefComponents=cyclicSummaries.filter(s=>s.nonreference_x_nodes>0);
      let cycle=null,rank=null;
      if(nonrefComponents.length){
        let first=-1;
        for(let u=0;u<count;u++)if(summaries[component[u]].cyclic&&nonreference(u)){first=u;break;}
        need(first>=0,"nonreference cyclic witness");
        const cid=component[first],next=adj[first].find(v=>component[v]===cid);
        need(next!==undefined,"internal cyclic successor");
        let ids;
        if(next===first)ids=[first];
        else{
          const previous=new Int32Array(count);previous.fill(-1);
          const queue=[next];previous[next]=next;
          for(let at=0;at<queue.length&&previous[first]<0;at++)for(const v of adj[queue[at]])if(component[v]===cid&&previous[v]<0){previous[v]=queue[at];queue.push(v);}
          need(previous[first]>=0,"SCC return path");
          const path=[first];
          for(let u=first;u!==next;){u=previous[u];path.push(u);}
          path.reverse();ids=[first].concat(path.slice(0,-1));
        }
        const dense=ids.map(endRow),length=ids.length;
        need(length>0&&length%6===0,"actual six-clock cycle closure");
        for(let i=0;i<length;i++){
          const u=ids[i],v=ids[(i+1)%length],pu=nodes[u][0],pv=nodes[v][0];
          need(adj[u].includes(v)&&filteredAdj[pu].includes(pv)&&parentAdj[pu].includes(pv),"cycle all exact retained projections");
          need(rows[dense[(i+1)%length]].p===(rows[dense[i]].p+1)%6,"cycle absolute parity/clock seam");
          const expected=unpack(nodes[u][1]).map((s,c)=>advance(s,token(dense[(i+1)%length],c)));
          need(expected.every(s=>s>=0)&&pack(expected)===nodes[v][1],"cycle DFA seam");
          for(let j=0;j<5;j++)need(base[pu].path[j]===dense[((i-4+j)%length+length)%length],"cycle original five-row overlaps");
          need(directMask(Array.from({length:8},(_,j)=>dense[(i+j)%length]))===0,"cycle every new eight-row wrap");
        }
        need(ids.some(nonreference),"cycle nonreference x");
        cycle={length,component_id:cid,
          row_fields:["product_id","fifth_parent_id","older_parent_id","ancestor_95053_id","parent_five_row_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","old_eight_prefix_code","eight_sixteen_prefix_code","twelve_prefix_code","new_interval_prefix_code"],
          rows:ids.map(u=>{
            const d=endRow(u),r=rows[d],p=nodes[u][0],middle=parentNodes[p][0],a=middleNodes[middle][0],old=ancestorNodes[a];
            return [u,p,middle,a,old[0],d,original[d],r.p,r.w,r.z,r.x,r.b,lows[d][1],lows[d][2],old[1],middleNodes[middle][1],parentNodes[p][1],nodes[u][1]];
          }),
          all_parent_edges:true,all_guard_filtered_edges:true,all_history_wraps:true,all_clock_and_dfa_seams:true,all_new_interval_windows:true,
          nonreference_x_positions:ids.flatMap((u,i)=>nonreference(u)?[i]:[]),
          coherent_hidden_stream_claimed:false,hidden_period_assumed:false,physical_realization_claimed:false,lean_verified:false};
      }else{
        const edges=Array.from({length:members.length},()=>new Set()),indegree=new Int32Array(members.length);
        for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])edges[component[u]].add(component[v]);
        for(const a of edges)for(const v of a)indegree[v]++;
        const queue=[];for(let i=0;i<indegree.length;i++)if(indegree[i]===0)queue.push(i);
        for(let at=0;at<queue.length;at++)for(const v of edges[queue[at]])if(--indegree[v]===0)queue.push(v);
        need(queue.length===members.length,"condensation acyclic");
        const values=new Int32Array(members.length);
        for(let i=queue.length-1;i>=0;i--)for(const v of edges[queue[i]])values[queue[i]]=Math.max(values[queue[i]],values[v]+1);
        for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])need(values[component[u]]>values[component[v]],"cross-component rank strictly decreases");
        need(cyclicSummaries.every(s=>s.nonreference_x_nodes===0),"only reference x can recur in this graph");
        rank={status:"COMPUTATIONAL_CERTIFICATE_CANDIDATE_PENDING_LEAN",component_values:Array.from(values),strict_on_cross_component_edges:true,every_cyclic_component_has_reference_x:true,physical_coverage_claimed:false};
      }

      deadline();stage="serialization";
      const cutCounts=[0,0,0];for(const c of cuts)for(let j=0;j<3;j++)if(c[2]&(1<<j))cutCounts[j]++;
      const copyHistogram=Array(9).fill(0);for(const n of copies){need(n>=1&&n<=8,"every full parent retained");copyHistogram[n]++;}
      need(jsonEqual(input,JSON.parse(rawBase))&&jsonEqual(savedSix,JSON.parse(rawSix))&&jsonEqual(saved,JSON.parse(rawParent)),"all parsed inputs unchanged");
      const result={
        schema:"p196-saved-fifth-gap-interval-product-v1",status:"COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN",
        mode:acceptanceBundle.mode,inputs:INPUTS,
        accepted_interval:acceptedInterval,accepted_gap_bindings:filtered.bindings,
        new_predicate:{observed_prefix:V,source_low_inlets:L,all_source_inlets_free:true,first_inlet_free:true,
          terminal_source_inlet_offset:6,terminal_interval:{lower:"2+4*l",upper:"6+2*l",l:"actual source low6",branches:[[0,2,6],[1,6,8]]},
          terminal_inlet_free:true,only_even_start:true,columns:COL,
          actual_lows:["b","floor((w+b)/10)","floor((z+floor((w+b)/10))/10)"],
          counter:"qw+9*qz+81*qx; states0..6 are matched lengths,7 is q7-low0,8 is q7-low1",
          meaning:"Reject only a completed even eight-row word outside the interval selected by its actual source-row low6; the target inlet is unrestricted."},
        parent_nodes:B,parent_arrows:OLD_EDGES,gap_retained_arrows:gapEdges,gap_rejected_arrows:filtered.rejected.length,
        product_nodes:count,candidate_product_transitions:evaluations,interval_rejected_transitions:cuts.length,remaining_product_transitions:edgeCount,
        interval_cuts_by_column:cutCounts,copies_per_parent_histogram:copyHistogram,
        gap_filter:{status:filtered.status,adjacency:filtered.adjacency,rejected:filtered.rejected,cases:filtered.cases,statistics:filtered.statistics,bindings:filtered.bindings},
        graph:{node_fields:["fifth_parent_id","new_interval_prefix_code"],nodes,adjacency:adj,
          parent_node_fields:saved.graph.node_fields,parent_node_payloads:parentNodes,
          middle_node_fields:saved.graph.parent_node_fields,middle_node_payloads:middleNodes,
          ancestor_node_fields:saved.graph.ancestor_node_fields,ancestor_node_payloads:ancestorNodes,
          seed_product_ids_in_parent_order:seedIds,first_discovery_parent:discovery,
          every_parent_id_and_all_inherited_payloads_preserved:true,every_edge_projects_to_a_guard_retained_exact_parent_edge:true,
          rejected_fields:["source_product_id","target_parent_id","column_mask","dense_eight_row_word"],rejected:cuts},
        analysis:{component_count:members.length,component_ids:Array.from(component),component_summaries:summaries,cyclic_component_count:cyclicSummaries.length,
          nonreference_x_cyclic_component_count:nonrefComponents.length,cycle,rank,
          nonreference_definition:"Current x differs from the six-phase uniform boundary.",
          one_combined_graph_only:true,old_SCC_repeated:false},
        controls:{synthetic_token_checks:syntheticControls,proper_prefixes_checked:8,
          all19_terminal_values_x_both_source_low6_x_first_and_final_bits_checked:true,
          every_first_six_source_inlet_assignment_checked:true,every_terminal_case_all_eight_wrap_rotations_checked:true,
          stored_source_inlet_distinct_from_target_inlet_checked:true,odd_starts_ignored:true,unique_start_restart_checked:true,
          true_parent_five_row_history_checked:true,canonical_seeds_have_no_unknown_terminal_bit:true,
          unknown_initial_q7_low0_and_low1_both_represented:true,terminal_bit_fixed_by_actual_suffix:true,
          at_most_two_states_per_column_checked:true,
          saved_literal_window_masks:literalMasks,saved_literal_all_rotations_rejected:literalRotations,
          uniform_reference_six_cycle_parent_ids:uniformParent,uniform_reference_six_cycle_product_ids:uniformProduct,
          uniform_nonzero_progress_exercised:true,all_uniform_guard_and_DFA_seams_retained:true,
          direct_eight_row_discovery_checks:directChecks,all_three_inputs_unchanged:true},
        coordinate_scope:{observed_columns:"w at K, z at K+1, x at K+2",theorem_c:["K+1","K+2","K+3"],common_width:"K+5<M",
          interval_common_origin:"origin(u)+4<=K on the eight rows",interval_horizon:"t+7<=T; source rows0..6 and target7",
          gap_common_origin:"origin(u)+3<=K on each six-row window",gap_horizon:"t+5<=T",
          inherited_premises:"Exact saved-parent membership, actual uniform-right boundary, all inherited coordinate/time/origin/width premises remain separate. A chosen horizon does not prove any of these.",
          finite_absolute_columns_only:true,all_time_fixed_K_claimed:false,hidden_period_assumed:false,physical_graph_coverage_or_converse_claimed:false},
        resources:{declared_limits:LIMIT,measured_nodes:count,candidate_product_transitions:evaluations,maximum_discovery_depth:depth.reduce((a,b)=>Math.max(a,b),0),
          gap_statistics:filtered.statistics,product_ms:Date.now()-productStarted,total_ms:Date.now()-overallStarted,memory_measured:false},
        execution:{combined_calls:1,gap_calls:gapCalls,new_DFA_products:1,new_SCC_analyses:1,external_durable_one_shot_guard_required:true,
          original_graph_regenerated:false,old_history_or_support_query_repeated:false,separate_candidate_query:false,compiler_or_checker_run:false},
        scope:"Necessary local filters on one exact saved finite product. Per-window witnesses need not form a single hidden trajectory. Counts/rank/cycles remain computational until separately formalized.",
        lean_verified:false,physical_realization_claimed:false,P196_decided:false
      };
      const encoded=JSON.stringify(result);need(bytes(encoded)<=LIMIT.result_bytes,"combined result byte bound");deadline();return result;
    }catch(error){
      return {schema:"p196-saved-fifth-gap-interval-product-v1",status:"INCOMPLETE",stage,reason:String(error&&error.message||error),statistics,
        bindings:{inputs:INPUTS,mode:acceptanceBundle&&acceptanceBundle.mode||null},
        execution:{combined_calls:1,gap_calls:gapCalls,no_adoptable_adjacency:true,automatic_retry_permitted:false},elapsed_ms:Date.now()-overallStarted};
    }
  }
  return Object.freeze({preflightSavedFifthGapInterval,refineSavedFifthByGapAndInterval});
}
