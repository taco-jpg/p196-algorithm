const sha256 = function(s){const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let j=3;j>=0;j--)a.push(v>>>(8*j)&255);const h="6a09e667 bb67ae85 3c6ef372 a54ff53a 510e527f 9b05688c 1f83d9ab 5be0cd19".split(" ").map(x=>parseInt(x,16)),k="428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2".split(" ").map(x=>parseInt(x,16)),r=(x,j)=>(x>>>j)|(x<<(32-j));for(let o=0;o<a.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(a[o+4*i]<<24|a[o+4*i+1]<<16|a[o+4*i+2]<<8|a[o+4*i+3])>>>0;for(let i=16;i<64;i++)w[i]=(w[i-16]+(r(w[i-15],7)^r(w[i-15],18)^w[i-15]>>>3)+w[i-7]+(r(w[i-2],17)^r(w[i-2],19)^w[i-2]>>>10))>>>0;let [b,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t=(l+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&j))+k[i]+w[i])>>>0,u=((r(b,2)^r(b,13)^r(b,22))+((b&c)^(b&d)^(c&d)))>>>0;l=j;j=g;g=f;f=(e+t)>>>0;e=d;d=c;c=b;b=(t+u)>>>0;}[b,c,d,e,f,g,j,l].forEach((x,i)=>h[i]=(h[i]+x)>>>0);}return h.map(x=>x.toString(16).padStart(8,"0")).join("");};
const validate = function(input,sha256){
 const checks=[];const check=(name,ok,detail)=>{checks.push({name,passed:!!ok,...(detail?{detail}:{} )});if(!ok)throw Error(name);};
 const lines=(s,re)=>[...s.matchAll(re)].map(x=>x[0]);
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 check("reviewed actual commit",input.commit.sha==="d8e49fb860ba86092b17a2d96589d6b0aa8d49c9");
 check("reviewed actual tree",input.commit.tree.sha==="39f22e87520667861e1e6f610d5672e9ae71da82");
 check("ordered publication parents",JSON.stringify(input.commit.parents.map(x=>x.sha))===JSON.stringify(["0dbde21193405682b5aa2665474306f1d8740695","d930921aed933991992ee9fc63ee551b8efa6239"]));
 check("original gate identity",sha256(input.gate_text)==="8685b49d1f146cd4f8387cc67acde2982e83f0eef4b2ba0604151be79a75ec8c");
 let headers=0,endpoints=0;
 for(const target of input.manifest.targets){
  const n=target.module.split(".").at(-1),p=input.modules[n],prov=target.provenance;
  check(n+" new source SHA",sha256(p.after)===target.source_sha256);
  check(n+" new source UTF8 length",bytes(p.after)===target.source_utf8_bytes);
  check(n+" old source SHA",sha256(p.before)===prov.original_source_sha256);
  check(n+" frozen original source binding",p.frozen.source_sha256===sha256(p.before));
  check(n+" receipt SHA",sha256(p.receipt_text)===prov.original_builder_receipt_sha256);
  check(n+" full compile log SHA",sha256(p.log)===prov.original_compile_log_sha256);
  const receipt=JSON.parse(p.receipt_text),gate=JSON.parse(input.gate_text),gt=gate.targets.find(x=>x.module===target.module);
  check(n+" actual failed receipt",receipt.passed===false&&receipt.steps.length===1&&receipt.steps[0].name==="compile"&&receipt.steps[0].exit_code===1);
  check(n+" receipt original source and full log",receipt.source_sha256===sha256(p.before)&&receipt.steps[0].log_sha256===sha256(p.log));
  check(n+" actual gate receipt equality",gt.status==="FAILED_NOT_ACCEPTED"&&gt.builder_receipt_sha256===sha256(p.receipt_text));
  check(n+" preserved original gate record",JSON.stringify(JSON.parse(p.gate_record))===JSON.stringify(gt));
  const delta=input.deltas.find(x=>x.module===target.module);
  check(n+" unique forward site",p.before.split(delta.before).length===2);
  check(n+" unique inverse site",p.after.split(delta.after).length===2);
  check(n+" forward exact successor",p.before.replace(delta.before,delta.after)===p.after);
  check(n+" inverse exact original",p.after.replace(delta.after,delta.before)===p.before);
  for(const[k,re]of Object.entries({headers:/^(?:private )?theorem [A-Za-z0-9_]+[\s\S]*? := by/gm,imports:/^import .+$/gm,options:/^set_option .+$/gm,audits:/^#print axioms .+$/gm,namespace_opens:/^(namespace|open|end) .+$/gm})){
   const a=lines(p.before,re),b=lines(p.after,re);check(n+" unchanged "+k,JSON.stringify(a)===JSON.stringify(b));if(k==="headers")headers+=a.length;
  }
  const audits=lines(p.after,/^#print axioms .+$/gm).map(s=>s.slice("#print axioms ".length));
  check(n+" original public audits retained",JSON.stringify(audits)===JSON.stringify(target.endpoints.map(s=>s.split(".").at(-1))));endpoints+=audits.length;
  check(n+" no source admissions",!/\b(sorry|admit)\b|^axiom /m.test(p.after));
  check(n+" excluded from accepted461",!input.core.pairs.some(x=>x.module===target.module));
 }
 check("all14 theorem headers unchanged",headers===14);
 check("all5 public audit endpoints unchanged",endpoints===5);
 for(const d of input.dependencies){
  const row=input.core.pairs.find(x=>x.module===d.module);
  check(d.module+" current accepted source/object tuple",JSON.stringify(row)===JSON.stringify(d.accepted_tuple));
  check(d.module+" complete source readback",sha256(d.source)===row.source_sha256);
 }
 check("actual SevenEight residual conjunction retained",input.modules.RootEightPhaseSevenEightComplete.log.includes("⊢ 4 + (exitCarry L 0 + 4) % 10 = exitCarry L 0 + 8 ∧ 4 + (4 + (exitCarry L 0 + 4) / 10) % 10 = 8"));
 check("actual TenFiveNine parser and membership diagnostics retained",input.modules.RootEightPhaseTenFiveNineExclusion.log.includes("unexpected token '('")&&input.modules.RootEightPhaseTenFiveNineExclusion.log.includes("List.mem_cons_of_mem 13"));
 return {schema:"p196-completion31-root-two-tail-static-validation/v1",status:"PASS_DATA_AND_EXACT_DELTA_CHECKS",check_count:checks.length,checks,native_execution:false,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,accepted_object_reads:0,ref_mutations:0};
};
// Supply INPUT from validation_inputs.json in the V8 data-only runner.
const REPORT = validate(INPUT, sha256);
