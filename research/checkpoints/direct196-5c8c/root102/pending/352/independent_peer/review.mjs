function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}




export function review352(F){
 const checks=[];const add=(name,passed,detail=null)=>{checks.push({name,passed:!!passed,detail});};
 const sorted=v=>Array.isArray(v)?v.map(sorted):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob});
 const J=k=>JSON.parse(F[k]);
 function strip(s){let o="",i=0,d=0;while(i<s.length){if(d){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else{if(s[i]==="\n")o+="\n";i++;}}else if(s.slice(i,i+2)==="/-"){d=1;i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}else{o+=s[i++];}}return o;}
 const imports=s=>Array.from(strip(s).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 const M=J("author_map.json"),P=J("dependency_plan.json"),O=J("reference/inherited124_source_plan.json");
 const S=F["BThreeFiveTwoFourthBound.lean"],A=F["BThreeFiveTwoFourthBound.full1.audit.lean"],clean=strip(S);
 const mod="P196.Direct196Overflow.BThreeFiveTwoFourthBound";
 const ns="Direct196Overflow.BThreeFiveTwoFourthBound";
 const endpoint=ns+".actual_three_five_two_fourth_le_ten";
 add("author_map_exact",eq(pin(F["author_map.json"]),{bytes:7527,sha256:"690a4ac96adc48a29ea7936bf2df268fabd238f348c01fd7cb02094c93431794",blob:"c7a4506926eb5c11bdc7a491de098614e2a18edb"}));
 add("author_payload_count",M.files.length===24&&M.payload_count===24);
 for(const r of M.files)add("payload:"+r.path,typeof F[r.path]==="string"&&eq(pin(F[r.path]),norm(r)));
 add("payload_bytes",M.files.reduce((s,r)=>s+r.bytes,0)===2566963&&M.payload_bytes===2566963);
 add("source_plan_source_identity",eq(pin(S),norm(P.target.source))&&eq(norm(M.source),norm(P.target.source)));
 add("source_plan_audit_identity",eq(pin(A),norm(P.target.audit))&&eq(norm(M.audit),norm(P.target.audit)));
 add("source_only_status",M.status==="SOURCE_ONLY_NATIVE_PENDING"&&P.status==="SOURCE_ONLY_NEW_TARGET");
 add("zero_new_actions",P.native_actions===0&&P.provider_rebuilds===0&&P.provider_replays===0&&P.provider_object_reads===0&&P.provider_restorations===0);
 add("scope124_125",P.provider_count===124&&P.graph_count===125&&Object.keys(P.providers).length===124&&P.target.module===mod);
 add("literal_inherited124_records",eq(P.providers,O.providers));
 add("inherited_plan_anchor",eq(pin(F["reference/inherited124_source_plan.json"]),norm(P.inherited_provider_plan)));
 add("no13911_target_dependency",!P.providers["P196.Direct196Overflow.BThirteenNineElevenReturn"]);
 add("no_CP162_provider_extension",!Object.keys(P.providers).some(n=>n.includes("SixteenEighteenNineBalances")||n.includes("SixteenEighteenNineObstruction")));
 const nodes=new Set([...Object.keys(P.providers),mod]),ord=P.topological_order,positions=Object.fromEntries(ord.map((n,i)=>[n,i]));
 add("graph_node_set",eq(Object.keys(P.graph).sort(),[...nodes].sort()));
 add("topological_node_set",ord.length===125&&new Set(ord).size===125&&eq([...ord].sort(),[...nodes].sort()));
 let edgeCount=0,p196Edges=0;const graphErrors=[];
 for(const [n,r] of Object.entries(P.providers)){
   const b=F["providers/"+n+".lean"];
   add("provider_pin:"+n,typeof b==="string"&&eq(pin(b),norm(r.source)));
   const actual=imports(b);
   add("provider_actual_imports:"+n,eq(actual,r.imports)&&eq(actual,P.graph[n]));
   add("provider_existing_object_identity:"+n,typeof r.object==="object"&&r.object!==null&&norm(r.object).bytes>0&&norm(r.object).sha256.length===64&&norm(r.object).blob.length===40);
   edgeCount+=actual.length;p196Edges+=actual.filter(d=>d.startsWith("P196.")).length;
 }
 const targetImports=imports(S);
 add("target_actual_imports",eq(targetImports,P.target.imports)&&eq(targetImports,P.graph[mod]));
 add("target_exact_three_P196_roots",eq(P.roots,["P196.Direct196Overflow.BThirteenNineNineReturn","P196.Direct196Overflow.BSixFourteenFourteenReturn","P196.Actual196FourteenSourceNineReturnSlice05"]));
 for(const [n,deps]of Object.entries(P.graph))for(const d of deps)if(!["Lean","Std"].includes(d)&&(!nodes.has(d)||positions[d]>=positions[n]))graphErrors.push({n,d});
 add("all_actual_imports_topological",graphErrors.length===0,graphErrors);
 const reach=new Set();function visit(n){if(["Lean","Std"].includes(n)||reach.has(n))return;reach.add(n);for(const d of P.graph[n])visit(d);}visit(mod);
 add("minimal_transitive_closure",eq([...reach].sort(),[...nodes].sort()));
 add("standard_roots_only_Lean_Std",eq([...P.standard_imports].sort(),["Lean","Std"]));
 add("edge_counts",edgeCount===195&&p196Edges===192&&edgeCount+targetImports.length===199&&p196Edges+targetImports.filter(d=>d.startsWith("P196.")).length===195);
 add("runtime_exact_inherited",eq(P.runtime,O.runtime)&&eq(P.limits,O.limits)&&eq(P.allowed_axioms,O.allowed_axioms));
 add("full1_no_predicates",P.target.full_theorem_assertions===1&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0&&P.target.axiom_endpoint_count===1);
 add("single_public_endpoint",eq(P.target.theorem_endpoints,[endpoint])&&eq(P.target.definition_endpoints,[]));
 const types=J("public_types.json");
 const type="(t n B : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[3,5,2,B]) : B≤10";
 add("complete_public_type",eq(Object.keys(types),[endpoint])&&types[endpoint]===type&&S.includes("theorem actual_three_five_two_fourth_le_ten\n    "+type+" := by"));
 add("one_public_theorem_no_new_definitions",(clean.match(/^theorem\s/gm)||[]).length===1&&(clean.match(/^(?:private\s+)?def\s/gm)||[]).length===0&&(clean.match(/^private\s+theorem\s/gm)||[]).length===0);
 add("no_sorry_axiom_or_unsafe",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 add("strict_source_options",clean.includes("set_option autoImplicit false")&&clean.includes("set_option Elab.async false")&&!clean.includes("set_option warningAsError false"));
 add("one_actual_predecessor_selection",(clean.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1&&clean.includes("previous_columns t n d (by omega) can"));
 add("current_clock_derived",clean.includes("have clock := actual_width_five_three t n d room can"));
 add("predecessor_width_derived",clean.includes("have growthBound : nextWidth q R≤R+1")&&clean.includes("have roomR : 4≤R := by omega"));
 add("one_same_canonical_source",clean.includes("let q := columnSum r R")&&clean.includes("canonical_admissible _ _ _ canR"));
 add("all_four_output_cells_from_same_map",clean.includes("(image_four q R n d (by omega) mapR).trans head")&&[0,1,2,3].every(i=>clean.includes("xs.getD "+i+" 0")));
 add("nongrowing_inverse_0_exact",clean.includes("accepted352InverseAt q R 0 3 0 0")&&clean.includes("change q 0=1 at q0")&&clean.includes("change carry q (R-1)=1 at far1")&&clean.includes("change carry q 1=0 at low1"));
 add("nongrowing_inverse_1_exact",clean.includes("accepted352InverseAt q R 1 5 0 1")&&clean.includes("change q 1=12 at q1"));
 add("nongrowing_width_and_positive_parent_clock",clean.includes("have width : R=n := by simpa [nextWidth,zero] using next")&&clean.includes("actual_width_five_three (t-1) R r (by omega) canR"));
 add("nongrowing_actual_one_large_closure",clean.includes("actual_one_large_impossible (t-1) R r")&&clean.includes("(by omega) canR q0 (by change 11≤q 1; omega)"));
 add("growing_complement_is_a_bit",clean.includes("by_cases zero : carry q R=0")&&clean.includes("carry_bounded q R adR.2.2.1 R (Nat.le_refl R)"));
 add("growing_frame_arbitrary_fourth",clean.includes("growing_four_frame 3 5 2 B")&&clean.includes("have low1 : carry q 1=1"));
 add("physical_reflected_bits",["let a := carry q (R-1)","let b := carry q (R-2)","let z := carry q (R-3)"].every(x=>clean.includes(x))&&["abit","bbit","zbit"].every(x=>clean.includes("have "+x+" :")));
 add("growing_interior_api_parameters",clean.includes("growing_actual_interior_balance q R 1 3 2 1")&&clean.includes("(by simpa using q0) low1 upper1 (by simpa using y1)"));
 add("growing_equal_api_parameters",clean.includes("growing_actual_equal_balance q R 2 2 a")&&clean.includes("(by simpa using q1) low2 upper2 y2")&&clean.includes("change q 2=9*b at q2")&&clean.includes("change carry q 3=b at low3"));
 add("reflected_reverse_port_used",clean.includes("(folded_carry_transition q R 2 (by omega) adR.2.2.2.1).2")&&clean.includes("R-1-2=R-3")&&clean.includes("change b=SevenColumn.carry (9*b) z at reverse"));
 add("order_is_derived_not_assumed",clean.includes("have order : b≤z := by")&&type.indexOf("b≤z")<0);
 for(const b of [0,1])for(const z of [0,1])add("new_residue_bit_case:"+b+","+z,Math.floor((9*b+z)/10)!==b||(b<=z&&(9*b+z)%10<=1));
 add("both_b_cases_retained",clean.includes("with b0 | b1")&&clean.includes("have delayBound : (9*b+z)%10≤1"));
 add("fourth_growing_emission_same_source",clean.includes("accepted352GrowingEmission q R 3 adR")&&clean.includes("nextColumns q R 3=(q 3+carry q 3)%10+(q 2+carry q (R-3))%10"));
 add("fourth_final_bound_no_added_guard",clean.includes("Nat.mod_lt (q 3+b) (by decide : 0<10)")&&clean.includes("change B=(q 3+b)%10+(9*b+z)%10 at emission\n  omega"));
 add("exact_two_private_aliases",(clean.match(/mkPrivateNameCore/g)||[]).length===2&&clean.includes("`P196.Direct196Overflow.BThirteenNineNineReturn\n    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_inverse_at")&&clean.includes("`P196.Direct196Overflow.BSixFourteenFourteenReturn\n    `Direct196Overflow.BSixFourteenFourteenReturn.growing_emission"));
 const official=F["official/Lean/PrivateName.lean"];
 add("official_private_name_file_identity",eq(pin(official),{bytes:2027,sha256:"12188e46415551282c7dfe3bb397d304a5bce5802bb542c95818de7e6438f7ce",blob:"230eb015df2537745d73957b4458b7b0f2cef61c"}));
 add("official_private_name_core_rule",official.includes("def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
 const apis=J("api_provenance.json");
 add("six_bound_API_records",apis.apis.length===6&&apis.generic_proof_copies===0);
 for(const a of apis.apis){const row=P.providers[a.module],body=F["providers/"+a.module+".lean"];add("complete_API_header:"+a.name,eq(norm(row.source),norm(a.source))&&body.includes(a.complete_header+" := by"));}
 const expectedAudit="example : ∀ (t n B : Nat) (d : Nat → Nat) (_room : 5≤n)\n    (_can : Canonical (orbit 196 t) d n)\n    (_head : wordPrefix (columnSum d n) 4=[3,5,2,B]), B≤10 :=\n  "+endpoint;
 add("complete_full_type_audit",A.includes(expectedAudit)&&(A.match(/^example\s/gm)||[]).length===1);
 add("audit_exact_import_and_axiom_endpoint",eq(imports(A),[mod])&&(A.match(/^#print axioms /gm)||[]).length===1&&A.includes("#print axioms "+endpoint));
 add("source_exact_axiom_endpoint",(S.match(/^#print axioms /gm)||[]).length===1&&S.includes("#print axioms "+endpoint));
 add("audit_no_predicate_body_placeholder",!/\b(?:sorry|admit|unsafe|native_decide)\b/.test(strip(A))&&!/\b(?:def|axiom)\s/.test(strip(A)));
 const actionNames=["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"];
 for(const [label,name,full,preds] of [["1399","BThirteenNineNineReturn",1,1],["61414","BSixFourteenFourteenReturn",2,2]]){
   const m="P196.Direct196Overflow."+name,row=P.providers[m],q=J("reference/"+label+"/outcome.json"),reg=J("reference/"+label+"/accepted.json"),done=J("reference/"+label+"/completion.json");
   add("accepted_parent_exact_tuple:"+label,["source","object","audit"].every(k=>eq(norm(q[k]),norm(row[k]))&&eq(norm(reg[m][k]),norm(row[k]))));
   add("accepted_parent_whole_four_actions:"+label,q.status==="SCOPED_RESEARCH_ACCEPTANCE"&&q.all_actions===4&&eq(q.actions.map(a=>a.name),actionNames)&&q.actions.every(a=>a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false));
   add("accepted_parent_public_scope:"+label,q.full_theorem_assertions===full&&q.definition_signatures===preds&&q.axiom_endpoint_count===full+preds);
   add("accepted_parent_completion:"+label,done.status==="SCOPED_RESEARCH_ACCEPTANCE"&&done.successful_proof_actions===4&&eq(done.targets,[m])&&eq(norm(done.accepted_registry),pin(F["reference/"+label+"/accepted.json"])));
   add("accepted_parent_no_dependency_replay:"+label,q.accepted_dependency_compilation===false&&q.accepted_dependency_replay===false&&done.accepted_dependency_compilations===0&&done.accepted_dependency_replays===0);
 }
 const failed=J("preparation_failure01.json");
 const b0=F["build_packet.preparation01.py"],b1=F["build_packet.py"];
 add("original_preparation_failure_preserved",failed.status==="SOURCE_PLAN_PREPARATION_FAILURE_FIXED_BEFORE_NATIVE"&&failed.native_actions===0&&failed.error.includes("Slice01")&&failed.error.includes("actual_width_five_three"));
 add("documentary_API_location_only_inverse",b0.replace("'P196.Actual196FourteenSourceNineReturnSlice01','actual_width_five_three'","'P196.Actual196FourteenSourceNineReturnSlice02','actual_width_five_three'")===b1);
 add("original_transport_qualification_preserved",M.inherited_references.count===13&&M.inherited_references.qualification.includes("No fresh-complete13 claim"));
 const failures=checks.filter(c=>!c.passed);
 return {schema:"p196.352bound.independent-static-checks.v1",status:failures.length?"FINDINGS":"PASS_SOURCE_API_STATIC",passed:checks.length-failures.length,failed:failures.length,checks,graph:{providers:124,nodes:125,provider_edges:edgeCount,provider_p196_edges:p196Edges,total_edges:edgeCount+targetImports.length,total_p196_edges:p196Edges+targetImports.filter(d=>d.startsWith("P196.")).length},native_actions:0,provider_replays:0,provider_rebuilds:0,provider_object_reads:0,qualification:"Source/API/type/static graph review only. Existing native action records are read, not repeated. This checker is not Lean elaboration or kernel verification."};
}
