/* Data-only source/receipt checks. No Lean, checker, intake, query, or subprocess. */
const sha256 = function sha256(s){
 const B=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)),bits=B.length*8;
 B.push(128);while(B.length%64!==56)B.push(0);for(let i=7;i>=0;i--)B.push(Math.floor(bits/2**(8*i))&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<B.length;o+=64){const W=new Array(64);for(let i=0;i<16;i++)W[i]=((B[o+4*i]<<24)|(B[o+4*i+1]<<16)|(B[o+4*i+2]<<8)|B[o+4*i+3])>>>0;for(let i=16;i<64;i++){const x=W[i-15],y=W[i-2];W[i]=(W[i-16]+(R(x,7)^R(x,18)^(x>>>3))+W[i-7]+(R(y,17)^R(y,19)^(y>>>10)))>>>0}
 let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const T1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+W[i])>>>0;const T2=((R(a,2)^R(a,13)^R(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+T1)>>>0;d=c;c=b;b=a;a=(T1+T2)>>>0}const V=[a,b,c,d,e,f,g,h];H=H.map((x,i)=>(x+V[i])>>>0)}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("")
};
const validate = function(input,sha256){
  const checks=[];const check=(name,test)=>{checks.push({name,passed:!!test});if(!test)throw new Error(name);};
  const headers=s=>Object.fromEntries([...s.matchAll(/^((?:private )?theorem\s+(\w+)[\s\S]*?):=\s*by/gm)].map(m=>[m[2],m[1]]));
  const imports=s=>(s.match(/^import .+$/gm)||[]);
  const opts=s=>(s.match(/^set_option .+$/gm)||[]);
  const audits=s=>(s.match(/^#print axioms .+$/gm)||[]);
  for(const s of input.sources){
    const b=s.binding,r=JSON.parse(s.receipt);
    check(s.name+": original source digest",sha256(s.original)===b.original_source_sha256);
    check(s.name+": current source digest",sha256(s.current)===b.repaired_source_sha256);
    check(s.name+": exact frozen29 original",s.original===s.frozen);
    check(s.name+": full original log digest",sha256(s.log)===b.original_compile_log_sha256);
    check(s.name+": exact original receipt digest",sha256(s.receipt)===b.original_receipt_sha256);
    check(s.name+": original receipt binds source",r.source_sha256===b.original_source_sha256);
    check(s.name+": original receipt binds compile log",r.steps.length===1&&r.steps[0].name==="compile"&&r.steps[0].log_sha256===b.original_compile_log_sha256);
    check(s.name+": original compile failed without replay",r.passed===false&&r.steps[0].exit_code===1);
    check(s.name+": official lean identity unchanged",r.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
    check(s.name+": official checker identity unchanged",r.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
    check(s.name+": terminal log fresh readback exact",s.terminal.find(x=>x.kind==="log").content===s.log);
    check(s.name+": terminal receipt fresh readback exact",s.terminal.find(x=>x.kind==="receipt").content===s.receipt);
    check(s.name+": imports byte identical",JSON.stringify(imports(s.original))===JSON.stringify(imports(s.current)));
    check(s.name+": options byte identical",JSON.stringify(opts(s.original))===JSON.stringify(opts(s.current)));
    check(s.name+": endpoint audits byte identical",JSON.stringify(audits(s.original))===JSON.stringify(audits(s.current)));
    const oh=headers(s.original),nh=headers(s.current);
    for(const [n,h] of Object.entries(oh))check(s.name+": unchanged header "+n,nh[n]===h);
    check(s.name+": no placeholder or axiom added",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(s.current));
  }
  const physical=input.sources[0],pred=input.sources[1];
  const from1="  have he : exitCarry E.tail.reverse 1=1 := by\n    rw [← hrow17]\n    exact hports.1\n";
  const to1="  have he : exitCarry E.tail.reverse 1=1 := by\n    simpa only [hrow17,E,D] using hports.1\n";
  const from2="  · simpa only [hDword] using hrow16\n";
  const to2="  · change Q 16=D++[14] at hrow16\n    simpa only [hDword] using hrow16\n";
  for(const [n,s,p] of [["physical original1",physical.original,from1],["physical original2",physical.original,from2],["physical current1",physical.current,to1],["physical current2",physical.current,to2]])check(n+": one exact site",s.split(p).length===2);
  check("physical: exact two replacements recover current",physical.original.replace(from1,to1).replace(from2,to2)===physical.current);
  check("physical: exact inverse recovers original",physical.current.replace(to1,from1).replace(to2,from2)===physical.original);
  const helper="private theorem second_four_quotient_forces_nine (r q : Nat)\n    (hr : r≤18) (hq : q≤1) (heq : r%10+(4+q)=14) : r=9 := by\n  have hmod : r%10<10 := Nat.mod_lt r (by decide)\n  omega\n\n";
  const before="      have hr9 : r=9 := by omega\n";
  const after="      have hr9 : r=9 := second_four_quotient_forces_nine r q hr hq h14\n";
  check("predecessor: helper insertion one exact site",pred.current.split(helper).length===2);
  check("predecessor: original failed site unique",pred.original.split(before).length===2);
  check("predecessor: current helper application unique",pred.current.split(after).length===2);
  check("predecessor: inverse exact original",pred.current.replace(helper,"").replace(after,before)===pred.original);
  check("predecessor: forward exact current",pred.original.replace("private theorem first_form",helper+"private theorem first_form").replace(before,after)===pred.current);
  check("physical: three original headers",Object.keys(headers(physical.original)).length===3);
  check("predecessor: four original headers",Object.keys(headers(pred.original)).length===4);
  check("predecessor: exactly one new private header",Object.keys(headers(pred.current)).length===5);
  check("physical: two endpoint audits",audits(physical.current).length===2);
  check("predecessor: two endpoint audits",audits(pred.current).length===2);
  for(const d of input.dependencies){check(d.tuple.module+": exact accepted source",sha256(d.content)===d.tuple.source_sha256);check(d.tuple.module+": accepted object digest bound",/^[a-f0-9]{64}$/.test(d.tuple.object_sha256));}
  check("accepted registry boundary",input.accepted_count===439);
  check("source packet identity",input.source_commit.sha==="69a9edefa00e8b5f1914ae325ca569b92e0784ea"&&input.source_commit.tree.sha==="d3dc166ebfc38a4dd4a4d41600fae3822d6971bd");
  check("source packet sole original-terminal parent",input.source_commit.parents.length===1&&input.source_commit.parents[0].sha==="22d1fec305eb84d4c99c09becb46a356e5946f48");
  return {status:"PASS_DATA_ONLY",execution_context:"FUNCTIONS_V8_TEXT_AND_JSON_ONLY",checks_passed:checks.length,checks,compiler_calls:0,checker_calls:0,proof_replays:0,intake_calls:0,numeric_queries:0,archive_downloads:0,native_execution:false};
};
export { sha256, validate };
