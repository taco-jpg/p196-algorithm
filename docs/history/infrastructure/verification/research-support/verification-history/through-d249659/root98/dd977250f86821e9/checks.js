
function utf8(s){const o=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function sha256(s){const b=utf8(s),len=b.length,K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(len/0x20000000),lo=(len*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)b.push((lo>>>(i*8))&255);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<b.length;off+=64){const w=new Array(64);for(let i=0;i<16;i++)w[i]=(b[off+i*4]<<24)|(b[off+i*4+1]<<16)|(b[off+i*4+2]<<8)|b[off+i*4+3];for(let i=16;i<64;i++){const s0=rr(w[i-15],7)^rr(w[i-15],18)^(w[i-15]>>>3),s1=rr(w[i-2],17)^rr(w[i-2],19)^(w[i-2]>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const S1=rr(f,6)^rr(f,11)^rr(f,25),ch=(f&g)^(~f&h),t1=(j+S1+ch+K[i]+w[i])|0,S0=rr(a,2)^rr(a,13)^rr(a,22),maj=(a&c)^(a&d)^(c&d),t2=(S0+maj)|0;j=h;h=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}H=H.map((x,i)=>(x+[a,c,d,e,f,g,h,j][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function pin(s){return {bytes:utf8(s).length,sha256:sha256(s)};}



function check1302(input) {
  const checks=[];
  const check=(id,ok,detail)=>checks.push({id,passed:!!ok,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), norm=s=>s.replace(/\s+/g,"");
  const source=input.candidate.source,audit=input.candidate.audit;
  const plan=JSON.parse(input.candidate.plan),old=JSON.parse(input.old_plan);
  const module="P196.Direct196Overflow.BThirteenZeroTwoExclusion",ns="Direct196Overflow.BThirteenZeroTwoExclusion";
  for(const k of ["source","audit","plan"]) {
    const got=pin(input.candidate[k]),expected=input.candidate_pins[k];
    check("candidate-whole-"+k,got.bytes===expected.bytes&&got.sha256===expected.sha256,expected);
  }
  const bp=pin(input.old_plan);
  check("base-plan-whole",bp.bytes===input.old_plan_pin.bytes&&bp.sha256===input.old_plan_pin.sha256,input.old_plan_pin);
  for(const [m,r] of Object.entries(input.references)) {
    const got=pin(r.source),expected=plan.providers[m].source;
    check("used-source-whole-"+m,got.bytes===expected.bytes&&got.sha256===expected.sha256&&r.pin.git_blob===expected.git_blob,expected);
  }
  check("all-127-provider-records-literal",same(plan.providers,old.providers),"Complete source/object/authority rows.");
  check("provider-count",Object.keys(plan.providers).length===127&&plan.provider_count===127,127);
  check("p196-node-count",plan.p196_node_count===128&&plan.full_graph_order.length===128,128);
  check("base-topological-order-literal",same(plan.topological_order,old.topological_order),127);
  check("base-runtime-literal",same(plan.runtime,old.runtime)&&same(plan.runtime_manifest,old.runtime_manifest),plan.runtime);
  check("base-limits-literal",same(plan.limits,old.limits)&&plan.limits.seconds_per_action===1200&&plan.limits.address_space_bytes===8589934592&&plan.limits.threads===1,plan.limits);
  check("base-standard-roots-literal",same(plan.standard_roots,old.standard_roots)&&same([...plan.standard_roots].sort(),["Lean","Std"]),plan.standard_roots);
  check("base-axioms-literal",same(plan.allowed_axioms,old.allowed_axioms)&&same([...plan.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]),plan.allowed_axioms);
  check("no-provider-rebuild-or-replay",plan.accepted_dependency_rebuilds===0&&plan.accepted_dependency_replays===0,null);
  check("new-native-status",plan.status==="SOURCE_ONLY_NATIVE_UNCALLED",plan.status);
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  check("target-imports-exact",same(imports(source),["Lean","P196.Direct196Overflow.BSixteenSixteenReturn"])&&same(imports(source),plan.target.imports),imports(source));
  check("audit-single-target-import",same(imports(audit),[module]),imports(audit));
  for(const k of ["source","audit"]) check("target-plan-pin-"+k,plan.target[k].git_blob===input.candidate_pins[k].git_blob&&plan.target[k].bytes===input.candidate_pins[k].bytes&&plan.target[k].sha256===input.candidate_pins[k].sha256,plan.target[k]);
  const available=new Set([...Object.keys(plan.providers),module,...plan.standard_roots]),missing=[];
  for(const [m,r] of Object.entries(plan.providers)) for(const i of r.imports) if(!available.has(i)) missing.push([m,i]);
  for(const i of plan.target.imports) if(!available.has(i)) missing.push([module,i]);
  check("graph-no-missing-node",missing.length===0,missing);
  const reached=new Set();
  function visit(m){if(reached.has(m)||plan.standard_roots.includes(m))return;reached.add(m);for(const i of m===module?plan.target.imports:plan.providers[m].imports)visit(i);}
  visit(module);
  check("graph-exact-minimal-reachable-set",same([...reached].sort(),[...Object.keys(plan.providers),module].sort()),{reachable:reached.size});
  const pos=Object.fromEntries(plan.full_graph_order.map((m,i)=>[m,i])),badOrder=[];
  for(const m of reached) for(const i of m===module?plan.target.imports:plan.providers[m].imports)if(!plan.standard_roots.includes(i)&&!(pos[i]<pos[m]))badOrder.push([m,i]);
  check("graph-topological-order",badOrder.length===0,badOrder);
  for(const [m,r] of Object.entries(input.references))check("used-source-import-metadata-"+m,same(imports(r.source),plan.providers[m].imports),imports(r.source));
  const names=["actual_three_five_zero_impossible","actual_six_ten_zero_impossible","actual_thirteen_zero_two_impossible"],heads=["[3,5,0]","[6,10,0]","[13,0,2]"];
  const actualPublic=[...source.matchAll(/^theorem\s+(\w+)\b/gm)].map(x=>x[1]);
  check("exact-public-name-set",same(actualPublic,names),actualPublic);
  for(let i=0;i<names.length;i++){
    const name=names[i],head=heads[i];
    const actual=source.match(new RegExp("^theorem\\s+"+name+"\\b[\\s\\S]*?:=\\s*by","m"))?.[0];
    const expected="theorem "+name+" (t n : Nat) (d : Nat → Nat) (room : 4≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3="+head+") : False := by";
    check("complete-source-type-"+name,!!actual&&norm(actual)===norm(expected),expected);
    const assertion="#check (_root_."+ns+"."+name+" : (t n : Nat) → (d : Nat → Nat) → 4≤n → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3="+head+" → False)";
    check("complete-full-audit-type-"+name,norm(audit).includes(norm(assertion)),assertion);
  }
  check("exact-three-source-prints",same([...source.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),names),names);
  check("exact-three-audit-prints",same([...audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),names.map(n=>ns+"."+n)),names);
  check("exact-three-audit-assertions",[...audit.matchAll(/^#check\b/gm)].length===3,null);
  check("plan-public-audit-counts",plan.target.full_theorem_assertions===3&&plan.target.definition_signatures===0&&plan.target.definition_body_assertions===0&&plan.target.axiom_endpoint_count===3&&same(plan.target.theorem_endpoints,names.map(n=>ns+"."+n))&&same(plan.target.definition_endpoints,[]),plan.target);
  const aliases=[
    ["accepted1302ActualNg","P196.Direct196Overflow.BSixteenSixteenReturn","Direct196Overflow.BSixteenSixteenReturn.actual_nongrowing_relation","actual_nongrowing_relation"],
    ["accepted1302ZeroHigh","P196.Direct196Overflow.BSixteenSixteenReturn","Direct196Overflow.BSixteenSixteenReturn.zero_high_one_source","zero_high_one_source"],
    ["accepted1302ZeroPorts","P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext","Actual196TwoFourteenOuterOneZero.zero_zero_ports","zero_zero_ports"],
    ["accepted1302OneTwelve","P196.Actual196TwoFourteenOuterOneZeroCorrelation","Actual196TwoFourteenOuterOneZero.actual_one_twelve_impossible","actual_one_twelve_impossible"]
  ];
  for(const [alias,m,fq,n] of aliases){
    const tick=String.fromCharCode(96);
    const expected='open Lean in\nmacro "'+alias+'" : term =>\n  pure (mkIdent (mkPrivateNameCore\n    '+tick+m+'\n    '+tick+fq+'))';
    check("literal-private-alias-"+alias,source.includes(expected),expected);
    const donor=input.references[m].source;
    check("private-declaration-present-"+alias,(donor.match(new RegExp("^private theorem "+n+"\\b","gm"))||[]).length===1&&donor.includes("namespace "+fq.slice(0,fq.lastIndexOf("."))),{module:m,name:fq,source:input.references[m].pin.git_blob});
    check("private-alias-import-reachable-"+alias,reached.has(m),m);
  }
  check("exact-four-aliases",[...source.matchAll(/^macro "/gm)].length===4,null);
  const privateNames=[...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
  check("exact-four-new-private-proofs",same(privateNames,["growing_positive_difference_zero_impossible","three_five_zero_nongrowing_prefix","six_ten_zero_nongrowing_source","thirteen_zero_two_nongrowing_source"]),privateNames);
  check("no-generic-helper-proof-copy",!source.match(/^private (?:theorem|def) (?:actual_nongrowing_relation|zero_high_one_source|zero_zero_ports|actual_one_twelve_impossible)\b/m),null);
  check("growth-balance-public-use",source.includes("growing_source_balance A B 1 a z w")&&source.includes("growing_output_bounds B z 0 b w hz hw reverse2 emission2"),null);
  check("growth-cases-exact",source.includes("growing_positive_difference_zero_impossible 3 2 s")&&source.includes("growing_positive_difference_zero_impossible 6 4 s"),null);
  check("same-actual-ng-three-calls",(source.match(/\n    accepted1302ActualNg t n/g)||[]).length===3,null);
  check("exact-terminal-112-call",(source.match(/exact accepted1302OneTwelve/g)||[]).length===1&&source.includes("accepted1302OneTwelve (t-1) K e clock (by omega) canK firstTwo"),null);
  check("terminal-clock-own-row",source.includes("actual_width_four_positive (t-1) K e (by omega) canK"),null);
  check("typed-first-projection",source.includes("congrArg (fun xs : List Nat => xs.getD 0 0) image"),null);
  check("zero-high-physical-ports",source.includes("accepted1302ZeroHigh B y hB hy reverseB emissionB")&&source.includes("have lowB : SevenColumn.carry B 0=1"),null);
  check("zero-ports-physical-use",source.includes("accepted1302ZeroPorts C z hC hz reverseC emissionC"),null);
  check("three-five-prefix-only",source.includes("s.take 2=[1,12]")&&!source.includes("zero_eleven"),null);
  check("no-unavailable-by-contra",!/\bby_contra\b/.test(source),null);
  check("no-admissions-or-custom-axioms",!/\b(?:sorry|admit|sorryAx)\b/.test(source)&&!/^\s*(?:axiom|constant|unsafe)\b/m.test(source),null);
  check("lint-not-disabled",!source.includes("linter.unused")&&!audit.includes("linter.unused"),null);
  check("source-import-and-audit-namespace",source.includes("open Lean in")&&audit.includes("SevenColumnProjection"),null);
  check("unchanged-explicit-elaboration-options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxRecDepth 20000")&&source.includes("set_option maxHeartbeats 1000000"),null);
  for(const [key,record] of Object.entries(input.api_extracts)){
    const m=Object.keys(input.references).find(m=>key.startsWith(m+"."));
    check("complete-used-api-excerpt-"+key,!!m&&input.references[m].source.includes(record.body),{module:m,bytes:pin(record.body).bytes});
  }
  return {schema:"p196.thirteen-zero-two.independent-static-checks.v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,native_actions:0,transition_queries:0,provider_rebuilds:0,provider_replays:0,candidate_edits:0};
}
