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

function check(I) {
  const checks=[];
  const ck=(label,ok,detail=null)=>checks.push({label,pass:!!ok,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
  const refs=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  ck("selected source exact",refs(pin(I.source),I.plan.target.source));
  ck("selected audit exact",refs(pin(I.audit),I.plan.target.audit));
  ck("parent source exact",refs(pin(I.parent_source),I.parent_plan.target.source));
  ck("foundation source exact",refs(pin(I.foundation),I.foundation_pin));
  ck("native pending status retained",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.plan.status===I.status);
  ck("two complete theorem headers",I.public_headers.length===2);
  for(const h of I.public_headers) {
    ck("complete source type:"+h.name,I.source.includes(h.header+" := by"));
    let ah=h.header.replace("theorem "+h.name,"example").replace(/\bFifteenElevenFiveNineSelectedFutureAt\b/g,"_root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.FifteenElevenFiveNineSelectedFutureAt");
    ck("literal full audit type:"+h.name,I.audit.includes(ah+" :="));
    ck("source axioms print:"+h.name,I.source.includes("#print axioms "+h.name));
  }
  const db=I.new_definition.slice(I.new_definition.indexOf(":=")+2).trim();
  ck("one complete expanded predicate audit",I.audit.includes("("+db+") := rfl"));
  ck("entire original inner body retained",I.new_definition.includes("("+I.parent_old_inner+") ∧"));
  ck("one original existential selection",I.new_definition.includes("∃ (r : Nat → Nat) (R b : Nat),"));
  ck("new actual entry preserves selected far4",I.public_headers[1].header.includes("(selected : carry (columnSum d n) (n-4)=1)"));
  ck("both original neutral branches retained",I.parent_old_inner.includes("4+5*b")&&I.parent_old_inner.includes("b<2"));
  ck("all original cuts retained",I.parent_old_inner.includes("actualState R (columnSum r R) 4"));
  ck("same arbitrary older actual canonical row",I.new_definition.includes("Canonical (orbit 196 (t-2)) e K"));
  ck("same full older maps retained",I.new_definition.includes("∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i"));
  ck("new conditional fifth neutral retained",I.new_definition.includes("columnSum e K 4=9 → carry (columnSum e K) (K-5)=0"));
  ck("wrapped upper family retained",I.new_definition.includes("13≤columnSum e K 4 ∧ columnSum e K 4≤18"));
  ck("no admissions",!/(^|\s)(sorry|admit)(\s|$)/m.test(I.source));
  ck("no private helper copies or bypass",!I.source.includes("mkPrivateNameCore")&&!I.source.includes("private theorem ng_"));
  for(const a of I.used_foundation_apis) ck("complete reused public API:"+a.name,I.foundation.includes(a.text)&&a.text.startsWith("theorem "));
  const ps=I.plan.accepted_providers,base=I.parent_plan.providers;
  ck("137 exact selected accepted rows",Object.keys(ps).length===137);
  for(const [m,r] of Object.entries(ps)){
    ck("literal inherited accepted row:"+m,same(r,base[m]));
    ck("actual recorded source imports:"+m,same(r.imports,I.provider_import_records[m].actual_imports));
  }
  ck("only original unused supplier omitted",Object.keys(base).filter(m=>!ps[m]).join(",")==="P196.Actual196BandP1EscapeRestriction");
  const pm=I.parent_plan.target.module,np=I.plan.pending_providers[pm];
  ck("unchanged historical pending parent",np.status==="SOURCE_ONLY_UNCOMPILED"&&np.object===null&&same(np.original_author_row,I.parent_plan.target));
  const graph=I.plan.graph,seen=new Set(),active=new Set(),order=[];
  let cycle=false,missing=[];
  function dfs(m){if(m==="Lean"||m==="Std")return;if(active.has(m)){cycle=true;return;}if(seen.has(m))return;if(!graph[m]){missing.push(m);return;}active.add(m);for(const d of graph[m])dfs(d);active.delete(m);seen.add(m);order.push(m);}
  dfs(I.plan.target.module);
  ck("acyclic exact139-node graph",!cycle&&missing.length===0&&seen.size===139,{cycle,missing,count:seen.size});
  ck("all137 selected providers reachable",Object.keys(ps).every(m=>seen.has(m)));
  ck("full standard-root edges retained",graph["P196.Foundations.LychrelDigitSums"].includes("Std")&&graph[pm].includes("Lean"));
  const rows=[];
  for(let A=0;A<=18;A++)for(let z=0;z<=1;z++){
    const B=A%10+Math.floor((A+z)/10);
    if(4<=B&&B<=9)rows.push({A,z,B,validDomain:(4<=A&&A<=9)||(13<=A&&A<=18),neutral:A!==9||z===0});
  }
  ck("exact original-equation fifth profiles",same(rows,I.new_local_cells.fifth_cell)&&rows.length===23);
  for(const r of rows)ck("fifth profile "+r.A+"/"+r.z,r.validDomain&&r.neutral);
  const future=[];
  for(let B=0;B<=18;B++)for(let b=0;b<=1;b++)for(let z=0;z<=1;z++)for(let f=0;f<=1;f++){
    if(Math.floor((B+z)/10)!==0)continue;
    const C=(B+b)%10+(B+z)%10;
    if(Math.floor((C+f)/10)!==1)continue;
    future.push({B,b,z,f,C,domain:4<=B&&B<=9,corner:!(b===0&&B===4)||(z===1&&C===9&&f===1)});
  }
  ck("exact selected future profiles",same(future,I.new_local_cells.selected_future_cell)&&future.length===39);
  for(const r of future)ck("selected future profile "+[r.B,r.b,r.z,r.f].join("/"),r.domain&&r.corner);
  const ex=I.canonical_nonorbit_example;
  const calc=ds=>{const q=ds.map((v,i)=>v+ds[ds.length-1-i]),c=[0];q.forEach((v,i)=>c.push(Math.floor((v+c[i])/10)));const out=q.map((v,i)=>(v+c[i])%10);if(c.at(-1))out.push(c.at(-1));return{digits:ds,value:[...ds].reverse().join(""),q,c,nextDigits:out};};
  ck("explicit canonical nonorbit example actual addition",same(calc(ex.D.digits),ex.D)&&same(calc(ex.D.nextDigits),ex.E)&&same(calc(ex.E.nextDigits),ex.F));
  ck("counterexample arbitrary16840 differs from caller",same(ex.D.q.slice(0,4),[16,8,4,0])&&ex.D.q[4]===9&&ex.D.c[ex.D.q.length-5]===1&&ex.F.q[3]===10);
  ck("counterexample not asserted actual196",ex.qualification.includes("not a claimed occurrence"));
  ck("bounded actual orbit result scope",I.bounded_actual_orbit_probe.result.limit===1000&&I.bounded_actual_orbit_probe.result.hits.length===0&&I.bounded_actual_orbit_probe.result.qualification.includes("Finite absence is not a theorem"));
  ck("B3410 imports independent from16840",!I.context_sources.B3410.body.split("\n").filter(l=>l.startsWith("import ")).some(l=>/SixteenEight|16840|687/.test(l)));
  ck("generic palindrome bridge retains missing depth premise",I.context_sources.palindrome_bridge.body.includes("(hdepth : ∀ A P t")&&I.context_sources.palindrome_bridge.body.includes("Starts739"));
  ck("actual overflow gap retains both families",I.context_sources.overflow_gap.body.includes("ZeroGapA.target")&&I.context_sources.overflow_gap.body.includes("ZeroGapB.target"));
  ck("no mathematical claim from absent finite hit",I.provenance.limits.includes("No unrestricted16840"));
  const failed=checks.filter(c=>!c.pass);
  return {status:failed.length?"AUTHOR_CHECK_FAILED":"AUTHOR_SOURCE_SCOPE_CHECKS_PASS_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,new_fifth_profiles:rows,new_future_profiles:future,qualification:I.provenance};
}
if(typeof module!=="undefined")module.exports={check};
