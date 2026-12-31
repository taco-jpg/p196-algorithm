function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





export function review13011Authority(B,A){
 const checks=[];const add=(name,passed)=>checks.push({name,passed:!!passed});
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const n=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob});
 const J=k=>JSON.parse(B[k]);
 for(const [key,e]of Object.entries(A))if(key!=="parents")add("anchor:"+key,eq(pin(B[key]),e));
 for(const [tag,rows]of Object.entries(A.parents))for(const [kind,e]of Object.entries(rows))add("anchor:accepted"+tag+"_"+kind,eq(pin(B["accepted"+tag+"_"+kind]),e));
 const P=J("plan"),O=J("inherited_providers"),C=J("inherited_config"),M=J("inherited_manifest"),mf=Object.fromEntries(M.files.map(r=>[r.relative_path,r]));
 const specs={"1616":["BSixteenSixteenReturn",126,3,2],"61414":["BSixFourteenFourteenReturn",97,2,2],"1399":["BThirteenNineNineReturn",122,1,1],"69":["BSixNineThirdBound",120,1,0]};
 const modules=Object.values(specs).map(s=>"P196.Direct196Overflow."+s[0]);
 add("exact130_131",Object.keys(P.providers).length===130&&P.provider_count===130&&P.graph_count===131);
 add("literal126_rows",Object.keys(O.providers).length===126&&Object.entries(O.providers).every(([m,r])=>eq(P.providers[m],r)));
 add("exact_four_additions",eq(Object.keys(P.providers).filter(m=>!O.providers[m]).sort(),modules.sort()));
 add("original126_empty_retained",eq(C.retained_acceptances,{}));
 add("original126_portable_schema",C.portable_recovery_authority.schema==="p196.1616.portable126-authority.v1");
 add("inherited_config_manifest",eq(n(mf["controls/config.json"]),A.inherited_config)&&eq(n(mf["input/providers.json"]),A.inherited_providers));
 add("literal_two_helpers_manifest",eq(n(mf["controls/portable_authority.py"]),A.portable_helper)&&eq(n(mf["controls/baseline120_authority.py"]),A.baseline_helper));
 add("shared_runtime_limits",["runtime","limits","allowed_axioms"].every(k=>eq(P[k],O[k])&&eq(P[k],C[k])));
 add("historical_scope_no_replay",C.portable_recovery_authority.accepted_proof_rebuilds===0&&C.portable_recovery_authority.accepted_proof_replays===0&&C.portable_recovery_authority.historical_fourth_gate_imputed===false&&C.portable_recovery_authority.canonical_adoption_imputed===false);
 const oldA=C.portable_recovery_authority;
 const oldPins=[...["scope_copy","priority9_result","extra_recovery_index","portable136","decoder_repair_history"].map(k=>oldA[k]),...["provider_result","runtime_report","runtime_manifest"].map(k=>oldA.baseline120[k]),...Object.values(oldA.additional_historical_gates)];
 add("inherited_receipts_are_manifest_bound",oldPins.every(r=>eq(n(r),n(mf[r.relative_path]))));
 add("baseline120_original84_portable_readiness_present",["input/baseline120.json","input/original84.json","input/portable136.json","input/runtime_readiness.json"].every(k=>!!mf[k]));
 const nodes=new Set([...Object.keys(P.providers),P.target.module]),ord=P.topological_order,pos=Object.fromEntries(ord.map((x,i)=>[x,i]));
 add("topology_exact131",ord.length===131&&new Set(ord).size===131&&eq(Object.keys(P.graph).sort(),[...nodes].sort())&&eq([...ord].sort(),[...nodes].sort()));
 add("topology_all_edges",Object.entries(P.graph).every(([m,deps])=>deps.every(d=>["Lean","Std"].includes(d)||(nodes.has(d)&&pos[d]<pos[m]))));
 const seen=new Set();function go(m){if(["Lean","Std"].includes(m)||seen.has(m))return;seen.add(m);for(const d of P.graph[m])go(d);}go(P.target.module);
 add("minimal_closure",eq([...seen].sort(),[...nodes].sort()));
 add("selected_full2_plus2",P.target.full_theorem_assertions===2&&P.target.definition_signatures===2&&P.target.definition_body_assertions===2&&P.target.axiom_endpoint_count===4);
 for(const [tag,[name,count,full,preds]]of Object.entries(specs)){
  const m="P196.Direct196Overflow."+name,r=P.providers[m],q=J("accepted"+tag+"_outcome"),reg=J("accepted"+tag+"_registry"),done=J("accepted"+tag+"_completion"),c=J("accepted"+tag+"_config"),man=J("accepted"+tag+"_manifest"),p=J("accepted"+tag+"_providers"),fm=Object.fromEntries(man.files.map(x=>[x.relative_path,x])),t=c.targets[0];
  for(const [kind,e]of [["config",q.contract],["manifest",q.control_manifest],["providers",q.input_closure]])add("parent_control_pin:"+tag+":"+kind,eq(pin(B["accepted"+tag+"_"+kind]),n(e)));
  add("parent_exact_tuple:"+tag,eq(Object.keys(reg),[m])&&q.module===m&&["source","audit","object"].every(k=>eq(n(q[k]),n(r[k]))&&eq(n(reg[m][k]),n(r[k]))));
  add("parent_author_record:"+tag,tag==="69"?Object.entries(reg[m]).every(([k,v])=>eq(r[k],v)):eq(r.original_accepted_record,reg[m]));
  add("parent_literal_input_table:"+tag,Object.keys(p.providers).length===count&&Object.entries(p.providers).every(([n,row])=>eq(row,P.providers[n])));
  add("parent_actual_four_successes:"+tag,q.status==="SCOPED_RESEARCH_ACCEPTANCE"&&q.all_actions===4&&eq(q.actions.map(a=>a.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"])&&q.actions.every(a=>a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1200&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1"));
  add("parent_config_public_schema:"+tag,c.targets.length===1&&t.module===m&&["source_path","audit_path","full_theorem_assertions","definition_signatures","definition_body_assertions","theorem_endpoints","definition_endpoints","endpoints"].every(k=>k in t));
  add("parent_frozen_source_audit:"+tag,eq(n(fm[t.source_path]),n(q.source))&&eq(n(fm[t.audit_path]),n(q.audit))&&eq(n(fm["controls/config.json"]),n(q.contract))&&eq(n(fm["input/providers.json"]),n(q.input_closure)));
  add("parent_runner_readiness:"+tag,eq(n(fm["controls/"+q.runner.path.split("/").pop()]),n(q.runner))&&eq(n(fm["input/runtime_readiness.json"]),n(q.runtime_readiness)));
  add("parent_public_counts:"+tag,q.full_theorem_assertions===full&&reg[m].full_theorem_assertions===full&&t.full_theorem_assertions===full&&done.full_theorem_assertions===full&&q.definition_signatures===preds&&reg[m].definition_signatures===preds&&t.definition_signatures===preds&&t.definition_body_assertions===preds&&done.definition_body_assertions===preds&&q.axiom_endpoint_count===full+preds);
  add("parent_completion_binding:"+tag,done.status==="SCOPED_RESEARCH_ACCEPTANCE"&&eq(done.targets,[m])&&done.successful_proof_actions===4&&eq(n(done.accepted_registry),A.parents[tag].registry)&&eq(n(done.control_manifest),n(q.control_manifest)));
  add("parent_runtime_and_boundaries:"+tag,eq(c.runtime,P.runtime)&&eq(q.runtime,P.runtime)&&eq(c.limits,P.limits)&&eq(c.allowed_axioms,P.allowed_axioms)&&q.accepted_dependency_compilation===false&&q.accepted_dependency_replay===false&&done.accepted_dependency_compilations===0&&done.accepted_dependency_replays===0);
  const objectlib=q.object.path.split("/").slice(0,-m.split(".").length).join("/");
  add("parent_same_object_library:"+tag,q.actions.every(a=>a.LEAN_PATH===objectlib)&&q.actions[0].command[q.actions[0].command.indexOf("-o")+1]===q.object.path&&eq(q.actions[1].command,[c.runtime_paths.checker,m]));
 }
 return{schema:"p196.13011.authority-helper.static-input-review.v1",status:checks.every(x=>x.passed)?"PASS_STATIC_INPUT_JOINS":"FINDINGS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,python_executed:false,native_actions:0,provider_rebuilds:0,provider_replays:0,source_review_repeated:false};
}
