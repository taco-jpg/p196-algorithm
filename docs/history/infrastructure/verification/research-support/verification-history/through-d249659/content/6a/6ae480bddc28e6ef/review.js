function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





function review(F,pin) {
  const checks=[];
  function need(name,ok,details=null){checks.push({name,pass:!!ok,...(details===null?{}:{details})});}
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
  function equal(a,b){return eq(canonical(a),canonical(b));}
  function identity(x){return x&&{bytes:x.bytes,sha256:x.sha256,blob:x.git_blob??x.blob};}
  function samePin(a,b){return equal(identity(a),identity(b));}
  function imports(s){return [...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);}
  function block(s,start){let i=s.indexOf(start);if(i<0&&start.endsWith(" ")){const n=start.slice(0,-1);i=s.indexOf(n+"\n");}if(i<0)throw Error("Missing block "+start);const tail=s.slice(i);const hit=tail.slice(1).search(/\n(?:(?:private )?(?:def|theorem|lemma) |\/--|#print |end )/);return (hit<0?tail:tail.slice(0,hit+1)).trimEnd()+"\n";}
  function header(s,name,isPrivate=false){const b=block(s,(isPrivate?"private ":"")+"theorem "+name);return b.slice(0,b.indexOf(":=")).trimEnd();}
  function names(s,kind){return [...s.matchAll(new RegExp("^"+kind+"\\s+(\\S+)","gm"))].map(x=>x[1]);}
  function count(s,t){return s.split(t).length-1;}
  const map=JSON.parse(F["input/path_map.json"]);
  need("fixed author map identity",samePin(pin(F["input/path_map.json"]),{bytes:8122,sha256:"155b265a2b68d251ab7dd0e1bf2f4ea173238ca051d1229e64e010dcb8b84cbd",blob:"a3cf7df8059b959756ce8c8a08d67a6ea8b9ee27"}));
  need("27 unique original payload paths",map.files.length===27&&new Set(map.files.map(x=>x.path)).size===27);
  need("original payload byte total",map.files.reduce((n,x)=>n+x.bytes,0)===1283487);
  for(const r of map.files) need("whole text byte/SHA/Git "+r.path,typeof F[r.path]==="string"&&samePin(pin(F[r.path]),r));
  const C="P196.Direct196Overflow.BEightNineFourFourteenImpossible";
  const T="P196.Direct196Overflow.BSixNineEdgeFourthReturn";
  const E="P196.Direct196Overflow.BSixNineEdgeReturn";
  const D="P196.Direct196Overflow.BFifteenTwelveNineReturn";
  const B="P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineBalances";
  const O="P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction";
  const core=F["source/BEightNineFourFourteenImpossible.lean"];
  const thin=F["source/BSixNineEdgeFourthReturn.lean"];
  const ca=F["audit/BEightNineFourFourteenImpossible.full1.audit.lean"];
  const ta=F["audit/BSixNineEdgeFourthReturn.full2.audit.lean"];
  const edge=F["reference/BSixNineEdgeReturn.lean.txt"];
  const donor=F["reference/BFifteenTwelveNineReturn.lean.txt"];
  const plan=JSON.parse(F["dependency_plan.json"]);
  const old=JSON.parse(F["reference/EdgeOriginal132Plan.json"]);
  const cps=JSON.parse(F["reference/CP162AcceptedBindings.json"]);
  const outcome=JSON.parse(F["reference/EdgeOriginalOutcome.json"]);
  const publicTypes=JSON.parse(F["public_types.json"]);
  const inv=JSON.parse(F["definition_inverse.json"]);
  const prov=JSON.parse(F["provenance.json"]);
  need("exact two target module names",equal(Object.keys(plan.targets).sort(),[C,T].sort()));
  need("core direct import and stored plan",equal(imports(core),[O])&&equal(imports(core),plan.targets[C].imports));
  need("thin direct imports and stored plan",equal(imports(thin),["Lean",E,C])&&equal(imports(thin),plan.targets[T].imports));
  need("audit direct imports",equal(imports(ca),[C])&&equal(imports(ta),[T]));
  for(const [m,s,a] of [[C,core,ca],[T,thin,ta]]) {
    need(m+" source pin in graph",samePin(pin(s),plan.targets[m].source));
    need(m+" audit pin in graph",samePin(pin(a),plan.targets[m].audit));
    for(const [name,v] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","20000"],["maxHeartbeats","2000000"]])
      need(m+" fixed "+name,s.includes("set_option "+name+" "+v)&&a.includes("set_option "+name+" "+v));
    need(m+" no proof bypass source/audit",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,""))&&!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(a));
  }
  need("core public theorem names",equal(names(core,"theorem"),["actual_eight_nine_four_fourteen_impossible"]));
  need("thin public theorem names",equal(names(thin,"theorem"),["same_six_nine_edge_fourth","previous_six_nine_eleven_or_twelve_fourth"]));
  need("core has no public predicate",names(core,"def").length===0);
  const defs=["SixteenEighteenFourthAt","SevenSixteenEightFourthAt","FifteenTwelveEdgeFourthAt","SixNineEdgeFourthAt"];
  need("thin exactly four predicates",equal(names(thin,"def"),defs));
  const endpointsC=["Direct196Overflow.BEightNineFourFourteenImpossible.actual_eight_nine_four_fourteen_impossible"];
  const endpointsT=["Direct196Overflow.BSixNineEdgeFourthReturn.same_six_nine_edge_fourth","Direct196Overflow.BSixNineEdgeFourthReturn.previous_six_nine_eleven_or_twelve_fourth",...defs.map(x=>"Direct196Overflow.BSixNineEdgeFourthReturn."+x)];
  const prints=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  need("core source/audit identical exact endpoint",equal(prints(core),endpointsC)&&equal(prints(ca),endpointsC));
  need("thin source/audit identical six endpoints",equal(prints(thin),endpointsT)&&equal(prints(ta),endpointsT));
  need("full3/four predicate signatures and four bodies/seven endpoints metadata",map.full_theorem_assertions===3&&map.predicate_signatures===4&&map.predicate_body_audits===4&&map.axiom_endpoints===7);
  const cHeader=header(core,"actual_eight_nine_four_fourteen_impossible");
  const cExpected="theorem actual_eight_nine_four_fourteen_impossible\n    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 4=[8,9,4,14]) : False";
  need("core complete unrestricted-age width5 four-column public type",cHeader===cExpected);
  const oldEntry=header(edge,"previous_six_nine_eleven_or_twelve");
  const newEntry=header(thin,"previous_six_nine_eleven_or_twelve_fourth");
  const prefix=s=>s.slice(s.indexOf("\n"),s.indexOf(") :\n")+1);
  need("wrapper complete input binders exactly parent input binders",prefix(oldEntry)===prefix(newEntry));
  const sameHeader="theorem same_six_nine_edge_fourth\n    (t n v : Nat) (d : Nat → Nat)\n    (old : BSixNineEdgeReturn.SixNineEdgeAt t n v d) :\n    BSixNineEdgeReturn.SixNineEdgeAt t n v d ∧\n      SixNineEdgeFourthAt t n v d";
  need("same-history complete public type and original conjunct",header(thin,"same_six_nine_edge_fourth")===sameHeader);
  for(const r of publicTypes.theorems) need("public type ledger literal "+r.name,header(r.module===C?core:thin,r.name)===r.header);
  const auditCore="example :\n    ∀ (t L : Nat) (d : Nat → Nat) (_hL : 5≤L)\n      (_hd : Canonical (orbit 196 t) d L)\n      (_hp : wordPrefix (columnSum d L) 4=[8,9,4,14]), False :=\n  Direct196Overflow.BEightNineFourFourteenImpossible.actual_eight_nine_four_fourteen_impossible";
  const auditSame="example :\n    ∀ (t n v : Nat) (d : Nat → Nat)\n      (_old : BSixNineEdgeReturn.SixNineEdgeAt t n v d),\n      BSixNineEdgeReturn.SixNineEdgeAt t n v d ∧\n        SixNineEdgeFourthAt t n v d :=\n  Direct196Overflow.BSixNineEdgeFourthReturn.same_six_nine_edge_fourth";
  const auditEntry="example :\n    ∀ (t n v : Nat) (d : Nat → Nat) (_vbit : v<2) (_room : 5≤n)\n      (_can : Canonical (orbit 196 t) d n)\n      (_head : wordPrefix (columnSum d n) 3=[6,9,11+v]),\n      BSixNineEdgeReturn.SixNineEdgeAt t n v d ∧\n        SixNineEdgeFourthAt t n v d :=\n  Direct196Overflow.BSixNineEdgeFourthReturn.previous_six_nine_eleven_or_twelve_fourth";
  need("full core theorem audit complete literal assertion",count(ca,auditCore)===1);
  need("full supplied-history theorem audit complete literal assertion",count(ta,auditSame)===1);
  need("full original-entry theorem audit complete literal assertion",count(ta,auditEntry)===1);
  need("audit exact example counts",count(ca,"example ")===1&&count(ta,"example ")===6);
  const ds=Object.fromEntries(defs.map(n=>[n,block(thin,"def "+n+" ")]));
  const originalNames=["SixteenEighteenEarlierAt","SevenSixteenEightAt","FifteenTwelveEdgeAt","SixNineEdgeAt"];
  const os=Object.fromEntries(originalNames.map((n,i)=>[n,block(i===0?donor:edge,"def "+n+" ")]));
  const suffix=" ∧\n    (z=1 → columnSum d n 3=9 →\n      wordPrefix (columnSum r R) 4=[8,9,4,9] ∧\n      carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧\n      actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩)";
  let d0=ds[defs[0]];
  need("one exact new conditional suffix",count(d0,suffix)===1&&d0.endsWith(suffix+"\n"));
  d0=d0.slice(0,-suffix.length-1)+"\n";
  need("deepest parent literal inverse",d0.replace("def SixteenEighteenFourthAt ","def SixteenEighteenEarlierAt ")===os.SixteenEighteenEarlierAt);
  const substitutions=[
    ["SevenSixteenEightFourthAt","SevenSixteenEightAt","SixteenEighteenFourthAt","BFifteenTwelveNineReturn.SixteenEighteenEarlierAt"],
    ["FifteenTwelveEdgeFourthAt","FifteenTwelveEdgeAt","SevenSixteenEightFourthAt","SevenSixteenEightAt"],
    ["SixNineEdgeFourthAt","SixNineEdgeAt","FifteenTwelveEdgeFourthAt","FifteenTwelveEdgeAt"]
  ];
  for(const [fresh,prior,child,oldChild] of substitutions){
    need(fresh+" exactly one child occurrence",count(ds[fresh],child+" ")===1);
    need(fresh+" complete literal parent inverse",ds[fresh].replace("def "+fresh+" ","def "+prior+" ").replace(child+" ",oldChild+" ")===os[prior]);
  }
  for(let i=0;i<defs.length;i++){
    const n=defs[i],s=ds[n],rhs=s.slice(s.indexOf(":=")+2).trim();
    need(n+" complete literal rfl audit RHS",count(ta,"    ("+rhs+") := by rfl")===1);
    need(n+" signature audit",ta.includes("#check ("+n+" : "+(i===1?"Nat → Nat → (Nat → Nat) → Prop":"Nat → Nat → Nat → (Nat → Nat) → Prop")+")"));
    need(n+" public ledger exact body",publicTypes.definitions[n]===s);
    need(n+" inverse ledger selected body exact",inv.selected_bodies[n]===s);
    need(originalNames[i]+" inverse ledger original physical body exact",inv.original_bodies[originalNames[i]]===os[originalNames[i]]);
    need(n+" no doc comment in predicate RHS or its rfl",!rhs.includes("/-"));
  }
  const sourceByTarget={[C]:core,[T]:thin};
  const pool={...plan.providers,...plan.targets};
  need("135 accepted suppliers, two new nodes",Object.keys(plan.providers).length===135&&Object.keys(pool).length===137);
  need("132 old complete records retained",Object.keys(old.providers).length===132);
  for(const [m,r] of Object.entries(old.providers)) need("literal old supplier record "+m,equal(plan.providers[m],r));
  need("only three accepted additions to original132",equal(Object.keys(plan.providers).filter(m=>!old.providers[m]).sort(),[E,B,O].sort()));
  const graph={};
  function visitClosure(target){
    const seen=new Set(),active=new Set(),order=[],roots=new Set(),missing=[];
    function visit(m){if(!m.startsWith("P196.")){roots.add(m);return;}if(active.has(m)){missing.push("cycle:"+m);return;}if(seen.has(m))return;
      const r=pool[m];if(!r){missing.push(m);return;}active.add(m);for(const n of r.imports||[])visit(n);active.delete(m);seen.add(m);order.push(m);}
    visit(target);return {seen,order,roots:[...roots].sort(),missing};
  }
  for(const m of [C,T]){
    const g=visitClosure(m);graph[m]={nodes:g.seen.size,providers:[...g.seen].filter(n=>!!plan.providers[n]).length,roots:g.roots};
    const stored=plan.per_target[m];
    need(m+" closed acyclic metadata graph",g.missing.length===0,g.missing);
    need(m+" per-target provider membership exact",equal([...g.seen].filter(n=>!!plan.providers[n]).sort(),stored.provider_names.slice().sort()));
    need(m+" per-target target membership exact",equal([...g.seen].filter(n=>!!plan.targets[n]).sort(),stored.target_names.slice().sort()));
    need(m+" per-target roots exact",equal(g.roots,stored.standard_roots.slice().sort()));
    need(m+" saved topological node set exact",equal([...g.seen].sort(),stored.topological_order.slice().sort())&&new Set(stored.topological_order).size===stored.topological_order.length);
    const pos=new Map(stored.topological_order.map((x,i)=>[x,i]));
    need(m+" saved topological edges forward",stored.topological_order.every(x=>(pool[x].imports||[]).every(y=>!y.startsWith("P196.")||pos.get(y)<pos.get(x))));
  }
  need("standalone108/109 Std only",graph[C].providers===108&&graph[C].nodes===109&&equal(graph[C].roots,["Std"]));
  need("combined135/137 Lean and Std only",graph[T].providers===135&&graph[T].nodes===137&&equal(graph[T].roots,["Lean","Std"]));
  const globalPos=new Map(plan.topological_order.map((m,i)=>[m,i]));
  need("global order exact closure membership",equal(plan.topological_order.slice().sort(),plan.per_target[T].topological_order.slice().sort())&&globalPos.size===137);
  need("global order all dependency edges forward",plan.topological_order.every(m=>(pool[m].imports||[]).every(n=>!n.startsWith("P196.")||globalPos.get(n)<globalPos.get(m))));
  need("core before consumer native order",equal(plan.native_order,[C,T])&&equal(JSON.parse(F["native_order.json"]).modules,[C,T]));

  const balances=F["reference/CP162Balances.lean.txt"];
  const obstruction=F["reference/CP162Obstruction.lean.txt"];
  const structure=F["reference/ZeroReturnStructure.lean.txt"];
  const unique=F["reference/NongrowingUniqueness.lean.txt"];
  const expectedOldHeaders=[
    [balances,"five_family_eight_nine_four_growing_upper","theorem five_family_eight_nine_four_growing_upper\n    (v : Nat) (s : List Nat) (h : OverflowTail [9,4,v] s 17 1 1) :\n    v ≤ 13"],
    [balances,"five_family_four_four_twelve_growing_impossible","theorem five_family_four_four_twelve_growing_impossible\n    (v : Nat) (s : List Nat) (h : OverflowTail [4,12,v] s 13 1 1) :\n    False"],
    [obstruction,"actual_five_family_two_two_six_three_impossible","theorem actual_five_family_two_two_six_three_impossible\n    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 4 = [2,2,6,3]) : False"],
    [unique,"nine_zero_ports","theorem nine_zero_ports (a z : Nat)\n    (_ha : a < 19) (hz : z < 2)\n    (hc : carry a z = 0)\n    (he : 9 = lowDigit a 0 + lowDigit a z) :\n    a = 4 ∧ z = 1 ∧ carry a 0 = 0"],
    [structure,"prefix_four","theorem prefix_four (q : Nat → Nat) :\n    wordPrefix q 4 = [q 0,q 1,q 2,q 3]"]
  ];
  for(const [s,n,w] of expectedOldHeaders) need("exact accepted public API "+n,header(s,n)===w);
  need("CP162 exact namespaces",balances.includes("namespace Actual196TwoFourteenOuterOneZero")&&obstruction.includes("namespace Actual196TwoFourteenOuterOneZero"));
  need("structure namespace distinct from module suffix",structure.includes("namespace Actual196FourteenSourceEighteenZeroReturn")&&!thin.includes("open Actual196FourteenSourceEighteenZeroReturnStructure"));
  for(const [m,s] of [[B,balances],[O,obstruction],[E,edge],[D,donor],["P196.Actual196FourteenSourceEighteenZeroReturnStructure",structure],["P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness",unique]]){
    need(m+" exact reference source identity",samePin(pin(s),plan.providers[m].source));
    need(m+" reference physical imports match metadata",equal(imports(s),plan.providers[m].imports));
  }
  need("accepted same predecessor interface keeps original widths and maps",header(structure,"actual_nongrowing_four_relation").includes("∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧\n      nextWidth (columnSum e K) K = L ∧\n      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧\n      DecimalDigits.carry (columnSum e K) K = 0 ∧\n      NoOverflow [u,v,w,x] (wordPrefix (columnSum e K) 4) 0 0"));
  need("generic non-nine inverse guards retained",header(unique,"nongrowing_inverse_unique").includes("(hv : 1 ≤ v) (hV : v ≤ 17) (hne : v ≠ 9)"));
  const coreProof=block(core,"theorem actual_eight_nine_four_fourteen_impossible");
  const inv1=block(core,"private theorem eight_nine_four_fourteen_nongrowing_source");
  const inv2=block(core,"private theorem four_four_twelve_six_nongrowing_source");
  need("core first source statement exact",inv1.startsWith("private theorem eight_nine_four_fourteen_nongrowing_source\n    (s : List Nat) (h : NoOverflow [8,9,4,14] s 0 0) :\n    s = [4,4,12,6] := by"));
  need("core second source statement exact",inv2.startsWith("private theorem four_four_twelve_six_nongrowing_source\n    (s : List Nat) (h : NoOverflow [4,4,12,6] s 0 0) :\n    s = [2,2,6,3] := by"));
  const inverseArgs=s=>[...s.matchAll(/:= nongrowing_inverse_unique ([^\n]+)/g)].map(x=>x[1].trim());
  need("first inverse low/high arguments including terminal incoming1",equal(inverseArgs(inv1),["8 a0 0 0 z0","4 a2 0 1 z2","14 a3 1 0 z3"]));
  need("neutral9 inverse one accepted call",count(inv1,"nine_zero_ports a1 z1 ha1 hz1 hy1 hv1")===1);
  need("second inverse all four exact low/high arguments",equal(inverseArgs(inv2),["4 a0 0 0 z0","4 a1 0 0 z1","12 a2 0 0 z2","6 a3 0 0 z3"]));
  need("both list proofs terminate exact source tail",count(inv1,"cases tail3")===1&&count(inv2,"cases tail3")===1);
  need("both canonical selectors called once",count(coreProof,"actual_nongrowing_four_relation")===2);
  need("first selector actual t,L,d",coreProof.includes("actual_nongrowing_four_relation t L 8 9 4 14 d hL hd hp mode894"));
  need("second selector same e,K at t-1",coreProof.includes("actual_nongrowing_four_relation (t-1) K 4 4 12 6 e\n      (by omega) canE headE mode4412"));
  need("final existing2263 called once on same f,R at t-1-1",count(coreProof,"actual_five_family_two_two_six_three_impossible")===1&&coreProof.includes("(t-1-1) R f (by omega) canF headF"));
  need("core growth bounds and arbitrary-fourth obstruction exact",coreProof.includes("five_family_eight_nine_four_growing_upper 14 s h")&&coreProof.includes("(five_family_four_four_twelve_growing_impossible 6)"));
  const aliasNames=["NgCell","ng_cell","nongrowing_next_cut"];
  need("three direct private aliases only",count(thin,'macro "')===3);
  for(const n of aliasNames){
    const expression="pure (mkIdent (mkPrivateNameCore \u0060P196.Direct196Overflow.BFifteenTwelveNineReturn\n    \u0060Direct196Overflow.BFifteenTwelveNineReturn."+n+"))";
    need("private alias module/name exact and already used by accepted parent "+n,count(thin,expression)===1&&count(edge,expression)===1);
    const start=(n==="NgCell"?"private def ":"private theorem ")+n+" ";
    need("complete exact donor declaration attribution "+n,block(donor,start)===prov.private_aliases.exact_donor_declarations[n]);
  }
  const choices=block(thin,"private theorem zero_one_nine_choices");
  need("neutral9 complete two-arm statement",header(thin,"zero_one_nine_choices",true)==="private theorem zero_one_nine_choices\n    (x a b : Nat) (cell : accepted894FourteenNgCell x 0 1 9 a b) :\n    (x=9 ∧ a=0 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1)");
  need("neutral9 bounded carry split retained",choices.includes("rcases (show a=0 ∨ a=1 by omega) with rfl | rfl")&&choices.includes("· left")&&choices.includes("· right"));
  const refinements=["strengthen_sixteen","strengthen_seven","strengthen_fifteen","strengthen_six"];
  for(let i=0;i<refinements.length;i++){
    const n=refinements[i],b=block(thin,"private theorem "+n+" ");
    const got=b.match(/obtain ⟨([\s\S]*?)⟩ := old/);
    const outs=[...b.matchAll(/exact ⟨([^⟨⟩]*)⟩/g)];
    const list=s=>s.split(",").map(x=>x.replace(/\s+/g,""));
    const incoming=got&&list(got[1]);
    const outgoing=outs.length&&list(outs[outs.length-1][1]);
    const expected=incoming&&(i===0?[...incoming,"added"]:[...incoming.slice(0,-1),"refined"]);
    need(n+" old tuple destructured exactly once",count(b,"⟩ := old")===1);
    need(n+" all original fields and same witness names retained in order",!!incoming&&!!outgoing&&equal(outgoing,expected),{fields:incoming?.length??null});
    need(n+" no predecessor reselection",!b.includes("previous_")&&!b.includes("Classical.choose")&&!b.includes("actual_nongrowing_four_relation"));
    if(i>0){
      const expectedCall=i===1?"strengthen_sixteen (t-1) R 1 r older":i===2?"strengthen_seven (t-1) R r older":"strengthen_fifteen (t-1) R v r older";
      need(n+" recursive refinement same clock,width,row",b.includes("have refined := "+expectedCall));
    }
  }
  const deep=block(thin,"private theorem strengthen_sixteen ");
  need("conditional is z1/current1618fourth9",deep.includes("intro z1 currentNine")&&deep.includes("have high : carry q (R-3)=1 := far3.trans z1"));
  need("physical mapped fourth on same old row",deep.includes("have mapped : nextColumns q R 3=9 := (mapR 3 (by omega)).trans currentNine"));
  need("accepted NgCell instantiated at physical index3",deep.includes("accepted894FourteenNgCellLemma q R 3 0 1 9\n      adR (by omega) zero low3 high mapped"));
  need("both neutral9 branches retained until same-row contradiction",deep.includes("with kept | bad")&&deep.includes("· exact kept")&&deep.includes("(t-1) R r roomR canR forbidden"));
  need("selected fourth and both physical next carries",deep.includes("q 3=9 ∧ carry q 4=0 ∧ carry q (R-4)=1"));
  need("physical cut4 same q,R,mode and exact next carries",deep.includes("accepted894FourteenNongrowingNextCut q R 3 0 1\n      zero selected.2.1 selected.2.2"));
  need("supplied-history public proof original conjunct exact",block(thin,"theorem same_six_nine_edge_fourth").includes("exact ⟨old,strengthen_six t n v d old⟩"));
  const entry=block(thin,"theorem previous_six_nine_eleven_or_twelve_fourth");
  need("original-entry accepted return used once",count(entry,"BSixNineEdgeReturn.previous_six_nine_eleven_or_twelve")===1&&entry.includes("t n v d vbit room can head"));
  need("original-entry applies same-history function to returned old",entry.includes("exact same_six_nine_edge_fourth t n v d old"));
  need("no new incoming mode predicate for894fourth9",!ds.SixteenEighteenFourthAt.includes("∃",ds.SixteenEighteenFourthAt.indexOf(suffix))&&!suffix.includes("NoOverflow")&&!suffix.includes("OverflowTail"));
  need("new private declarations exact seven",equal([...core.matchAll(/^private theorem\s+(\S+)/gm),...thin.matchAll(/^private theorem\s+(\S+)/gm)].map(m=>m[1]),["eight_nine_four_fourteen_nongrowing_source","four_four_twelve_six_nongrowing_source","zero_one_nine_choices",...refinements]));
  const tableText=F["authority/360f92a6b44e6dc20cca568396f3e59c69ab20d1.json"];
  const table=JSON.parse(tableText);
  need("original CP162 acceptance table physical identity",samePin(pin(tableText),cps.acceptance_table));
  for(const row of cps.rows){
    const m=row.module,physical=F["authority/"+row.original_result.blob+".json"],result=JSON.parse(physical);
    const primary=table.accepted.filter(x=>x.module===m);
    need(m+" unique original acceptance table row",primary.length===1);
    need(m+" entire supplier binding row literal original table",primary.length===1&&equal(row,primary[0]));
    need(m+" original result full physical identity",samePin(pin(physical),row.original_result));
    need(m+" source and object exact table/result/plan join",samePin(row.source,result.target.source)&&samePin(row.source,plan.providers[m].source)&&samePin(row.raw_olean_identity,result.object)&&samePin(row.raw_olean_identity,plan.providers[m].object));
    need(m+" result success unchanged source/object",result.status==="PASSED"&&result.same_object_unchanged===true&&result.input_files_unchanged===true&&equal(result.terminal_identity_errors,[]));
    need(m+" precisely original three gates",equal(result.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"])&&result.stages.length===3);
    need(m+" all original stages passed at recorded1210 limit",result.stages.every(x=>x.exit_code===0&&x.status==="passed"&&x.wall_timeout===false&&x.limits.wall_seconds===1210&&x.limits.cpu_seconds===1200&&x.limits.address_space_bytes===8589934592&&x.limits.threads===1));
    need(m+" original stages literal in binding",equal(row.stages,result.stages));
    need(m+" exact source direct imports match original result",equal(result.target.imports,plan.providers[m].imports));
    need(m+" selected scope retains original three-gate and duplicate qualification",plan.providers[m].authority.kind==="original_three_gate_CP162_attempt011"&&equal(plan.providers[m].authority.original_record,row)&&row.subsequent_duplicate_source_runs===1&&row.original_primary_acceptance_unchanged===true);
  }
  need("CP162 duplicate correction literal original table",equal(cps.duplicate_correction,table.duplicate_execution_correction));
  need("accepted edge complete outcome literal plan record",equal(plan.providers[E].authority.original_outcome,outcome));
  need("accepted edge source/audit/object join",samePin(outcome.source,plan.providers[E].source)&&samePin(outcome.audit,plan.providers[E].audit)&&samePin(outcome.object,plan.providers[E].object)&&samePin(pin(edge),outcome.source));
  need("accepted edge original actual four gates",outcome.status==="SCOPED_RESEARCH_ACCEPTANCE"&&outcome.actions.length===4&&equal(outcome.actions.map(x=>x.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"])&&outcome.actions.every(x=>x.status==="passed"&&x.exit_code===0&&x.wall_timeout===false));
  need("accepted edge actual endpoint count and allowed axioms",outcome.endpoints.length===6&&outcome.full_theorem_assertions===3&&outcome.predicate_signatures===3&&Object.values(outcome.axioms).every(a=>a.every(n=>["propext","Classical.choice","Quot.sound"].includes(n))));
  need("no new native or provider action claims",map.new_native_actions===0&&plan.native_actions===0&&plan.provider_rebuilds===0&&plan.provider_replays===0&&plan.provider_object_reads===0&&plan.provider_restorations===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.89414.same-edge.independent-static-checks.v1",status:failed.length?"FINDINGS":"PASS_SOURCE_ONLY",reviewer:"/root/lean_environment/retained169_scope_check",source_author:"/root/issue_frontier",summary:{passed:checks.length-failed.length,failed:failed.length,original_payloads:27,original_payload_bytes:1283487,supplemental_original_authority_bodies:3},scope:{modules:[C,T],full_theorem_assertions:3,predicate_signatures:4,predicate_body_audits:4,axiom_endpoints:7,graphs:graph},checks,failures:failed,limitations:{native_actions:0,proof_replays:0,provider_rebuilds:0,provider_object_reads:0,transition_queries:0,source_edits:0,authority:"Original records and exact source text joined; raw object bytes and original logs were not downloaded or re-executed.",mathematics:"Static checks supplement a separately written complete source/API mathematical assessment; these checks are not a Lean elaboration."}};
}

