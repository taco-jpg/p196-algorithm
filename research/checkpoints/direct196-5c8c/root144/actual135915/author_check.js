  const H = (function () { function utf8(s) {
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
return {utf8,sha256}; })();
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

"use strict";
function run(I,S) {
  const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const P=JSON.parse(I.plan_text),B=JSON.parse(I.literal_parent_plan_text),ps=S.provider_sources;
  test("complete-source-pin",eq(pin(I.source),I.source_pin));
  test("complete-audit-pin",eq(pin(I.audit),I.audit_pin));
  test("complete-plan-pin",eq(pin(I.plan_text),I.plan_pin));
  test("literal-parent-plan-pin",eq(pin(I.literal_parent_plan_text),I.literal_parent_plan_pin));
  test("full-public-header",I.source.includes(I.expected_theorem_header));
  test("one-public-theorem",(I.source.match(/^theorem /gm)||[]).length===1);
  test("one-public-predicate",(I.source.match(/^def /gm)||[]).length===1);
  test("full-predicate-source",I.source.includes(I.expected_predicate_body));
  test("full-predicate-audit",I.audit.includes(I.expected_predicate_body));
  test("full-type-audit",I.audit.includes("(room : 6≤n) (ubit : u<2)")&&I.audit.includes("(can : Canonical (orbit 196 t) d n)")&&I.audit.includes("(head : wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u])")&&I.audit.includes("t n u d room ubit can head"));
  test("expanded-rfl-audit",I.audit.includes(") := rfl"));
  test("source-prints-two",(I.source.match(/^#print axioms /gm)||[]).length===2);
  test("audit-prints-two",(I.audit.match(/^#print axioms /gm)||[]).length===2);
  test("no-admission-or-unsafe",!/^\s*(?:axiom |unsafe |opaque .*:=|.*\bsorry\b|.*\badmit\b)/m.test(I.source));
  test("no-native-evaluator",!I.source.includes("native_decide"));
  test("no-unavailable-by-contra",!I.source.includes("by_contra"));
  test("no-bare-reserved-prefix-binder",!/(?:have|let|intro)\s+prefix\b/.test(I.source));
  test("three-selected-previous-rows",(I.source.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===3);
  test("all-three-complete-maps",I.predicate_fields.inner.filter(x=>x.startsWith("(∀ i,")).length===3);
  test("fifteen-physical-cuts",I.predicate_fields.inner.filter(x=>x.startsWith("actualState ")).length===15);
  test("six-coupled-physical-identities",I.predicate_fields.sixth.length===6&&I.predicate_fields.sixth.every(x=>I.expected_predicate_body.includes(x)));
  test("all-eighty-six-inner-fields",I.predicate_fields.inner.length===86&&I.predicate_fields.inner.every(x=>I.expected_predicate_body.includes(x)));
  test("independent-terminal-bit",I.expected_predicate_body.includes("(W a k : Nat)")&&I.expected_predicate_body.includes("k<2")&&I.expected_predicate_body.includes("SevenColumn.carry (1+2*u) k=0"));
  test("width-ten-coupled-obstruction",I.source.includes("private theorem coupled_width_ten_impossible")&&I.source.includes("have widerW : 11≤W")&&I.source.includes("coupled_width_ten_impossible q p v u ubit adTen w4"));
  test("original-neutral-nine-handled",I.source.includes("nongrowing_one_one_nine")&&I.source.includes("reuse100NextTen[NgCell] x 1 1 9 a b"));
  test("accepted-head-one-exclusion-on-same-row",I.source.includes("actual_one_large_impossible (t-3) W w actualPositive")&&I.source.includes("canW first (by omega)"));
  const actualImports=[...I.source.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  test("exact-target-imports",eq(actualImports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
  const selected=Object.keys(P.providers);
  test("exact124-accepted",selected.length===124&&P.accepted_provider_count===124);
  test("no-pending-provider",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
  for(const m of selected){
    const row=P.providers[m],text=ps[m];
    test("literal-row:"+m,eq(row,B.providers[m]));
    test("actual-source:"+m,typeof text==="string"&&["bytes","sha256","git_blob"].every(k=>pin(text)[k]===row.source[k]));
    test("actual-imports:"+m,typeof text==="string"&&eq([...text.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),row.imports));
  }
  const target="P196.Direct196Overflow.BThirteenFiveNineFifteenReturn";
  const reached=new Set(),active=new Set(),std=new Set(),edges=[];
  function visit(m){if(!m.startsWith("P196.")){std.add(m);return;}if(active.has(m))throw Error("cycle:"+m);if(reached.has(m))return;
    active.add(m);const row=P.providers[m]||P.targets[m];if(!row)throw Error("missing:"+m);for(const d of row.imports){if(d.startsWith("P196."))edges.push([m,d]);visit(d);}active.delete(m);reached.add(m);}
  visit(target);
  test("minimal125-project-nodes",reached.size===125&&selected.every(x=>reached.has(x)));
  test("exact193-project-edges",edges.length===193);
  test("only-Lean-Std-standard-roots",eq([...std].sort(),["Lean","Std"]));
  test("topological-order",P.topological_order.length===125&&edges.every(([m,d])=>P.topological_order.indexOf(d)<P.topological_order.indexOf(m)));
  for(const a of I.api_catalogue.apis){
    test("complete-api-body:"+a.module+"."+a.name,ps[a.module].includes(a.declaration)&&eq(pin(a.declaration),a.declaration_pin));
    test("exact-api-source:"+a.module+"."+a.name,eq(a.source,P.providers[a.module].source));
    test("api-visibility:"+a.module+"."+a.name,a.private===a.expected_private&&a.declaration.startsWith((a.private?"private ":"")+(a.name==="NgCell"||a.name==="nextWidth"||a.name==="carry"?"def ":"theorem ")+a.name));
  }
  test("official-private-module-name",I.source.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
  test("official-private-namespace",I.source.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
  test("six-private-aliases-only",eq([...new Set([...I.source.matchAll(/reuse100NextTen\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))].sort(),["NgCell","growing_emission","growing_next_cut","ng_cell","ng_old_inverse","nongrowing_next_cut"].sort()));
  test("no-accepted-helper-proof-copy",!I.source.includes("private def NgCell")&&!I.source.includes("private theorem ng_cell")&&!I.source.includes("private theorem growing_emission"));
  const D=new Function(I.coupled_diagnostic_code+";return run;")()(I.preliminary_diagnostic);
  test("reproduced-new-local-equations",eq(D,I.coupled_diagnostic_result)&&D.failed===0&&D.passed===34);
  test("all-eight-final-bit-combinations-retained",new Set(D.width11_full_admissible_models.map(x=>[x.a,x.u,x.k].join(","))).size===8);
  test("sixteen-width-eleven-local-models",D.width11_full_admissible_models.length===16&&D.width11_full_admissible_models.every(x=>x.all_admissible));
  test("source-only-status",I.status==="SOURCE_ONLY_UNCOMPILED"&&P.status==="SOURCE_ONLY_UNCOMPILED");
  test("no-forbidden-execution",I.native_actions===0&&I.accepted_provider_rebuilds===0&&I.accepted_provider_replays===0&&I.object_acquisitions===0);
  return {schema:"p196.residual100.author-static-report.v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_STATIC_NATIVE_PENDING":"FINDING",
    passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
    counts:{accepted_providers:124,project_nodes:125,project_edges:193,whole_apis:I.api_catalogue.apis.length,full_theorems:1,predicate_bodies:1,physical_cuts:15,coupled_sixth_equalities:6},
    local_equation_diagnostic:{passed:D.passed,failed:D.failed,sixth_profiles:D.sixth_profiles.length,width11_models:D.width11_full_admissible_models.length},
    qualification:"Mechanical identity/API/scope checks and finite new equations only. This is the source author's check, not an independent peer and not Lean elaboration or native acceptance.",
    native_actions:0,accepted_provider_replays:0,object_acquisitions:0};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){const fs=require("fs");const r=run(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),JSON.parse(fs.readFileSync(process.argv[3],"utf8")));process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.failed?1:0;}
