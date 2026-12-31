function check(I,R) {
  const H=(function(){function utf8(s) {
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  return out;
}
function sha256(s) {
  const data=utf8(s),n=data.length,bit=n*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let j=3;j>=0;j--)data.push((high>>>(8*j))&255);
  for(let j=3;j>=0;j--)data.push((low>>>(8*j))&255);
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const s0=ro(w[i-15],7)^ro(w[i-15],18)^(w[i-15]>>>3);
      const s1=ro(w[i-2],17)^ro(w[i-2],19)^(w[i-2]>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^((~e)&g);
      const t1=(h+s1+ch+K[i]+w[i])>>>0;
      const s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
return {utf8,sha256};})();
  function gitBlob(text) {
  const bytes=H.utf8(text),head=H.utf8("blob "+bytes.length+"\0"),data=[...head,...bytes];
  const bits=data.length*8;data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(const x of [hi,lo])for(let s=24;s>=0;s-=8)data.push((x>>>s)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])|0;
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else{f=b^c^d;k=0xca62c1d6;}
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
  const checks=[];
  const need=(id,ok,detail)=>checks.push({id,passed:!!ok,detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const samePin=(s,p)=>{const a=pin(s);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob===p.git_blob;};
  const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const P=JSON.parse(I.plan_text),B=JSON.parse(I.pending_parent_plan_text);
  need("status.source_only",I.status==="SOURCE_ONLY_UNCOMPILED"&&P.status===I.status,"No native acceptance.");
  need("actions.zero",I.native_actions===0&&I.accepted_rebuilds===0&&I.accepted_replays===0&&I.object_acquisitions===0,"No native, proof replay or object action.");
  for(const [k,s]of Object.entries(I.sources)){
    need("source.pin."+k,samePin(s,I.pins[k+"_source"]),"Complete UTF-8/SHA256/Git identity.");
    need("audit.pin."+k,samePin(I.audits[k],I.pins[k+"_audit"]),"Complete audit identity.");
    need("source.no_admission."+k,!/\b(sorry|admit)\b|^axiom\s/m.test(s),"No source admission.");
    need("source.no_bare_by_contra."+k,!/\bby_contra\b/.test(s),"Explicit cases avoid unavailable tactic syntax.");
    need("source.fixed_options."+k,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"),"Explicit source options.");
  }
  need("plan.pin",samePin(I.plan_text,I.plan_pin),"Complete selected plan.");
  need("parent.source.literal",I.pending_parent_source===R.source&&samePin(R.source,I.pending_parent_pins.source),"Unchanged selected pending scalar supplier.");
  need("parent.audit.literal",I.pending_parent_audit===R.audit&&samePin(R.audit,I.pending_parent_pins.audit),"Unchanged full3 parent audit.");
  need("parent.plan.literal",I.pending_parent_plan_text===R.selected_plan_text&&samePin(R.selected_plan_text,I.pending_parent_pins.plan),"Full original parent plan retained.");
  need("accepted136.literal",eq(P.providers,B.providers),"All original accepted metadata rows retained without qualification changes.");
  need("counts.exact",P.accepted_provider_count===136&&P.pending_provider_count===1&&P.target_count===2&&P.node_count===139,"136 accepted + one pending + two targets.");
  for(const [m,row]of Object.entries(P.providers)){
    const s=R.provider_sources[m];
    need("provider.source."+m,typeof s==="string"&&samePin(s,row.source),"Exact existing defining source.");
    need("provider.imports."+m,typeof s==="string"&&eq(imports(s),row.imports),"Actual imports agree with inherited row.");
    need("provider.row."+m,eq(row,B.providers[m]),"Whole inherited row equality.");
  }
  const parentModule="P196.Direct196Overflow.BFourNineFifteenFiveSixteenImpossible";
  need("pending.one",Object.keys(P.pending_providers).length===1&&P.pending_providers[parentModule].status==="SOURCE_ONLY_UNCOMPILED","No promotion of pending supplier.");
  need("pending.contract",eq(P.pending_providers[parentModule].theorem_endpoints,B.targets[0].theorem_endpoints)&&eq(P.pending_providers[parentModule].source,B.targets[0].source)&&eq(P.pending_providers[parentModule].audit,B.targets[0].audit),"Whole frozen parent endpoints/source/audit.");
  const sources={...R.provider_sources,[parentModule]:R.source};
  for(let i=0;i<P.targets.length;i++){
    const row=P.targets[i],k=i===0?"nongrowing":"growing";sources[row.module]=I.sources[k];
    need("target.imports."+i,eq(imports(I.sources[k]),row.imports),"Direct imported module graph.");
    need("target.source."+i,samePin(I.sources[k],row.source),"Selected full source pin.");
    need("target.audit."+i,samePin(I.audits[k],row.audit),"Selected full audit pin.");
  }
  const seen=new Set(),active=new Set(),order=[],external=new Set();let cycle=false,missing=false;
  function visit(m){
    if(!P.graph[m]){external.add(m);return;}
    if(active.has(m)){cycle=true;return;}if(seen.has(m))return;
    active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);
  }
  visit(P.targets[1].module);
  for(const [m,deps]of Object.entries(P.graph)){
    need("graph.imports."+m,typeof sources[m]==="string"&&eq(deps,imports(sources[m])),"Graph reads the complete actual defining source.");
    for(const d of deps)if(d.startsWith("P196.")&&!P.graph[d])missing=true;
  }
  need("graph.acyclic",!cycle&&!missing,"No project cycle or missing project module.");
  need("graph.minimal",seen.size===139&&seen.size===Object.keys(P.graph).length,"All139 nodes reachable from the final target.");
  need("graph.order",eq(order,P.topological_order),"Dependency order exact.");
  need("graph.standard_roots",eq([...external].sort(),["Lean","Std"])&&eq(P.standard_roots,["Lean","Std"]),"Only declared standard roots.");
  need("graph.edges",Object.values(P.graph).flat().filter(x=>x.startsWith("P196.")).length===210&&P.project_import_edges===210,"210 actual project edges.");
  for(const a of I.api_declarations){
    const s=sources[a.module];
    need("api.source."+a.module+"."+a.name,typeof s==="string"&&samePin(s,a.source),"Complete original defining body pin.");
    need("api.slice."+a.module+"."+a.name,typeof s==="string"&&s.slice(a.start,a.end)===a.text&&samePin(a.text,a.declaration_pin),"Whole consulted declaration, exact offsets.");
    need("api.visibility."+a.module+"."+a.name,new RegExp("^"+(a.private?"private ":"")+"(?:theorem|def) "+a.name+"\\b").test(a.text),"Exact public/private status.");
  }
  const aliases=[
    [I.sources.nongrowing,"reuse49151Previous","P196.Direct196Overflow.BFourNineFifteenFiveSixteenImpossible","Direct196Overflow.BFourNineFifteenFiveSixteenImpossible"],
    [I.sources.nongrowing,"reuse49151Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
    [I.sources.nongrowing,"reuse49151Nine","P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"],
    [I.sources.growing,"reuse49151ReturnTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],
    [I.sources.growing,"reuse49151ReturnNine","P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"]
  ];
  for(const[s,n,m,ns]of aliases)need("alias."+n,s.includes('macro "'+n+'["')&&s.includes("let supplier := "+String.fromCharCode(96)+m)&&s.includes("let space := "+String.fromCharCode(96)+ns)&&s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"),"Official module/private namespace construction; zero copied accepted proofs.");
  const specs=[["nongrowing",I.expected_public_ng],["growing",I.expected_public_g]];
  for(const[k,names]of specs){
    const s=I.sources[k],audit=I.audits[k];
    need("public.count."+k,[...s.matchAll(/^theorem (\w+)/gm)].length===names.length,"All new public theorem declarations counted.");
    for(const full of names){
      const n=full.split(".").pop(),st=s.indexOf("theorem "+n+"\n"),end=s.indexOf(" := by",st);
      let hd=s.slice(st,end).replace("theorem "+n,"example");
      if(k==="growing")hd=hd.replace(/\bFourNineFifteenFiveElevenEarlierAt\b/g,"_root_.Direct196Overflow.BFourNineFifteenFiveElevenReturn.FourNineFifteenFiveElevenEarlierAt");
      need("public.full_type."+full,st>=0&&end>st&&audit.includes(hd+" :="),"Complete binder/result assertion, no added age or fifth-value guard.");
      need("public.print."+full,s.includes("#print axioms "+full)&&audit.includes("#print axioms "+full),"Both source and audit print the endpoint.");
    }
  }
  const body=I.predicate_definition.slice(I.predicate_definition.indexOf(": Prop :=")+": Prop :=".length).trim();
  need("predicate.literal",I.sources.growing.includes(I.predicate_definition)&&I.audits.growing.includes("("+body+") := rfl"),"Entire expanded predicate is literally asserted.");
  need("predicate.count",[...I.sources.growing.matchAll(/^def (\w+)/gm)].length===1,"One complete public predicate.");
  need("predicate.print",I.expected_definitions.every(n=>I.sources.growing.includes("#print axioms "+n)&&I.audits.growing.includes("#print axioms "+n)),"Predicate axiom print retained.");
  need("same.selection.once",(I.sources.growing.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1,"Exactly one actual predecessor selection in the return.");
  need("same.ng.application",I.sources.growing.includes("(t-1) R r (by omega) canR zero image5"),"Nongrowing exclusion applies to that supplied predecessor.");
  need("same.map.scope",body.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"),"Complete map at its own actual current width.");
  need("same.ports",[1,2,3,4,5].every(i=>body.includes("carry (columnSum r R) "+i+"=")&&body.includes("carry (columnSum r R) (R-"+i+")=")),"All five physical low/far carry pairs.");
  need("same.cuts",[1,2,3,4,5].every(i=>body.includes("actualState R (columnSum r R) "+i+"=")),"All five actual-state cut identities.");
  need("same.boundaries",body.includes("(R=9 → u=1 ∧ f=1)")&&body.includes("(R=10 → f=u)")&&body.includes("f<2"),"Correlations are conditional, final bit is not globally fixed.");
  need("same.sixth",body.includes("(columnSum r R 5+u)%10+(5+9*u+f)%10"),"Next emission retains the same source and final bit.");
  const diagnostic=new Function(I.diagnostic_code)();
  need("diagnostic.reproduced",eq(diagnostic,I.diagnostic_result),"Complete targeted original-equation result reproduced, no transition graph.");
  const first=diagnostic.cases[0];
  need("diagnostic.ng4915511",eq(first.nongrowing,[{source:[2,4,17,12,5],low:[0,0,1,1,0],far:[0,1,1,0,0]}]),"Unique raw NG profile.");
  const desired=[];for(let u=0;u<2;u++)for(let f=0;f<2;f++)desired.push({source:[13,5,9,15,5+9*u],low:[1,0,0,1,u],far:[0,1,1,u,f]});
  need("diagnostic.all_four_G",eq(first.growing,desired),"Every raw G terminal-bit profile preserved.");
  need("diagnostic.ng2417125",eq(diagnostic.cases[1].nongrowing,[{source:[1,2,8,16,2],low:[0,0,0,1,0],far:[0,0,1,0,0]}]),"Unique intermediate NG profile.");
  need("diagnostic.terminal_G_empty",diagnostic.cases[2].growing.length===0,"Terminal new five-column growing equation has no solution.");
  need("diagnostic.headone_NG_not_discarded",diagnostic.cases[2].nongrowing.length>0,"Local NG consistency is not confused with actual mode; old actual head-one theorem supplies G.");
  need("diagnostic.final_cell",diagnostic.final_eleven_cell.length===4&&diagnostic.final_eleven_cell.every(x=>x.D===5+9*x.u&&x.low===x.u&&x.back===x.u),"Final new scalar theorem exact.");
  for(const [i,x]of diagnostic.retained_corner_samples.entries())need("corner.sample."+i,x.palindromic&&x.even_center&&x.q.every(y=>y>=0&&y<=18)&&x.carry[x.R]===1&&eq(x.output,[4,9,15,5,11])&&eq(x.low,[1,0,0,1,x.u])&&eq(x.far,[0,1,1,x.u,x.f]),"Admissible physical example only, no actual-orbit occurrence claim.");
  need("dedup.bounded",I.dedup.read_before_mathematics&&I.dedup.retained_138_hits.length===0&&!I.dedup.exhaustive_repository_absence_claim&&!I.dedup.late_table_recomputed,"Exact bounded lookup; no unsupported global absence.");
  const h=I.author_private_revision;
  const older=I.sources.growing.replace(h.new_block,h.old_block);
  need("author_revision.inverse",older.replace(h.old_block,h.new_block)===I.sources.growing&&samePin(older,h.original_source),"Exact whole-source forward and inverse.");
  need("author_revision.selected",samePin(I.sources.growing,h.selected_source),"Selected private-proof source identity.");
  need("author_revision.public_literal",older.slice(older.indexOf("def FourNineFifteenFiveElevenEarlierAt"))===I.sources.growing.slice(I.sources.growing.indexOf("def FourNineFifteenFiveElevenEarlierAt"))&&samePin(I.audits.growing,h.audit_unchanged),"Complete public suffix and audit literal.");
  need("author_revision.no_native",h.status==="UNCOMPILED_AUTHOR_CONSTRUCTION_NO_NATIVE_FAILURE"&&P.author_construction_history.native_attempts===0,"An author revision, not a claimed native failure or acceptance.");
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196.residual100.author_check_results.v1",status:failed.length?"AUTHOR_CHECK_FINDINGS":"PASS_AUTHOR_STATIC_ONLY_NATIVE_PENDING",checks,summary:{passed:checks.length-failed.length,failed:failed.length},failed,native_actions:0,accepted_replays:0};
}
