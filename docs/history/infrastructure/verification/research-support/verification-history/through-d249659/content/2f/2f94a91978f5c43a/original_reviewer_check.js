function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}






function reviewLateOne(I) {
 const checks=[]; const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(!pass?{detail}: {})});
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>canon(a)===canon(b);
 function clean(s){
  let out="",depth=0,line=false,quoted=false;
  for(let i=0;i<s.length;i++){
   const c=s[i],n=s[i+1];
   if(line){if(c==="\n"){line=false;out+="\n";}continue;}
   if(depth){if(c==="/"&&n==="-"){depth++;i++;}else if(c==="-"&&n==="/"){depth--;i++;}else if(c==="\n")out+="\n";continue;}
   if(!quoted&&c==="-"&&n==="-"){line=true;i++;continue;}
   if(!quoted&&c==="/"&&n==="-"){depth=1;i++;continue;}
   if(c==='"'&&s[i-1]!=="\\")quoted=!quoted;
   out+=c;
  }return out;
 }
 const norm=s=>clean(s).replace(/\s+/g,"").replaceAll("_root_.","");
 const imp=s=>[...clean(s).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const targetRows=p=>Array.isArray(p.targets)?Object.fromEntries(p.targets.map(r=>[r.module,r])):p.targets;
 const P=JSON.parse(I.plan_text),Old=JSON.parse(I.original_plan_text),A=JSON.parse(I.parent_late3_plan),B=JSON.parse(I.parent_010_plan);
 const T=targetRows(P),AT=targetRows(A),BT=targetRows(B),rows={...P.providers,...P.pending_providers,...T};
 const S=I.source_bodies[I.selected_module],audit=I.audit,imported=I.imported;
 const p3="P196.Direct196Overflow.BSixteenEightFourZeroLateThreeCases";
 const p010="P196.Direct196Overflow.BFourFourteenFourteenElevenLateExcluded";
 const s3=I.source_bodies[p3],s010=I.source_bodies[p010];
 function pinEq(body,p){const q=pin(body);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.blob===(p.git_blob||p.blob);}
 for(const[k,b]of Object.entries({source:S,audit,imported,plan:I.plan_text}))ck("selected_exact_"+k,pinEq(b,I.selected_pins[k]));
 ck("191_exact_source_dictionary",eq(Object.keys(rows).sort(),Object.keys(I.source_bodies).sort())&&Object.keys(rows).length===191);
 ck("counts_161_29_1",Object.keys(P.providers).length===161&&Object.keys(P.pending_providers).length===29&&Object.keys(T).length===1);
 ck("counts_139_object_22_null",Object.values(P.providers).filter(r=>r.object).length===139&&Object.values(P.providers).filter(r=>r.object===null).length===22);
 const providerUnion={...B.providers,...A.providers};
 ck("provider_union_set_literal",eq(Object.keys(providerUnion).sort(),Object.keys(P.providers).sort()));
 for(const[m,r]of Object.entries(providerUnion))ck("provider_whole_row:"+m,eq(r,P.providers[m]));
 const shared=Object.keys(A.providers).filter(m=>B.providers[m]);
 ck("157_shared_parent_providers",shared.length===157&&P.shared_provider_records===157);
 for(const m of shared)ck("shared_provider_whole_literal:"+m,eq(A.providers[m],B.providers[m]));
 const pendingUnion={...B.pending_providers,...A.pending_providers,...AT,...BT};
 ck("pending_union_set",eq(Object.keys(pendingUnion).sort(),Object.keys(P.pending_providers).sort()));
 for(const[m,r]of Object.entries(pendingUnion)){
  ck("pending_whole_row:"+m,eq(r,P.pending_providers[m]));
  ck("pending_no_object_admission:"+m,r.object===undefined||r.object===null);
 }
 for(const[m,r]of Object.entries({...AT,...BT}))ck("parent_target_promoted_literal:"+m,eq(r,P.pending_providers[m]));
 ck("two_pending_metadata_variants",P.pending_metadata_variants.length===2);
 for(const v of P.pending_metadata_variants){
  ck("variant_selected_exact:"+v.module,eq(v.selected_row,P.pending_providers[v.module])&&eq(v.selected_row,A.pending_providers[v.module]));
  ck("variant_other_exact:"+v.module,eq(v.other_row,B.pending_providers[v.module]));
  ck("variant_source_audit_imports_identical:"+v.module,eq(v.selected_row.source,v.other_row.source)&&eq(v.selected_row.audit,v.other_row.audit)&&eq(v.selected_row.imports,v.other_row.imports));
 }
 const topo=P.topological_order,pos=new Map(topo.map((m,i)=>[m,i])),edges=[],standard=[];
 ck("topology_exact191",topo.length===191&&new Set(topo).size===191&&eq([...topo].sort(),Object.keys(rows).sort()));
 for(const[m,r]of Object.entries(rows)){
  const b=I.source_bodies[m],im=imp(b);
  ck("source_pin:"+m,pinEq(b,r.source));
  ck("source_imports_row:"+m,eq(im,r.imports));
  ck("source_imports_graph:"+m,eq(im,P.graph[m]));
  for(const d of im){
   if(rows[d]){edges.push({from:m,to:d});ck("topological_edge:"+m+"->"+d,pos.get(d)<pos.get(m));}
   else{standard.push({from:m,to:d});ck("standard_root:"+m+"->"+d,["Lean","Std"].includes(d));}
  }
 }
 ck("292_exact_project_edges",edges.length===292&&eq(edges.map(e=>e.from+"->"+e.to).sort(),P.project_import_edges.map(e=>e.from+"->"+e.to).sort()));
 const reached=new Set();function walk(m){if(!rows[m]||reached.has(m))return;reached.add(m);P.graph[m].forEach(walk);}walk(I.selected_module);
 ck("minimal191_reachable",reached.size===191);
 ck("standard_roots_literal",eq(P.standard_roots,["Lean","Std"]));
 ck("five_header_reconciliations",P.standard_root_projection_reconciliation.length===5);
 for(const r of P.standard_root_projection_reconciliation){
  ck("reconciliation_exact_header:"+r.module,eq(r.exact_full_imports,imp(I.source_bodies[r.module]))&&eq(P.graph[r.module],r.exact_full_imports));
 }
 ck("four_prior_reconciliations_retained",eq(P.standard_root_projection_reconciliation.slice(0,4),Old.standard_root_projection_reconciliation));
 ck("only_missing_Lean_added",eq(P.graph[p010],["Lean",...Old.graph[p010]]));
 const restoredGraph=JSON.parse(JSON.stringify(P.graph));restoredGraph[p010]=restoredGraph[p010].slice(1);
 ck("all_other_graph_entries_literal",eq(restoredGraph,Old.graph));
 for(const k of ["providers","pending_providers","targets","topological_order","project_import_edges","node_count","standard_roots"])
  ck("repair_preserves_"+k,eq(P[k],Old[k]));
 const changed=[...new Set([...Object.keys(P),...Object.keys(Old)])].filter(k=>!eq(P[k],Old[k]));
 ck("repair_changed_fields_bounded",eq(changed.sort(),["graph","qualification","source_review_corrections","standard_root_projection_reconciliation"].sort()));
 function header(s,name){
  const t=clean(s),n=t.indexOf("theorem "+name);
  if(n<0)throw Error("missing theorem "+name);
  const a=n+("theorem "+name).length,b=t.indexOf(":=",a);
  return t.slice(a,b).trim();
 }
 function defBody(s,n,next){
  const t=clean(s),a=t.indexOf("def "+n),start=t.indexOf(": Prop :=",a)+": Prop :=".length,end=t.indexOf("\ntheorem "+next,start);
  if(a<0||end<start)throw Error("definition extraction "+n);
  return t.slice(start,end).trim();
 }
 const name="actual_sixteen_eight_four_zero_late_one_case";
 const oldName="actual_sixteen_eight_four_zero_late_three_cases";
 const pd="LateOneCaseLowBranchAt",oldPd="LateThreeCaseLowBranchAt";
 ck("one_public_theorem",eq([...clean(S).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[name]));
 ck("one_predicate",eq([...clean(S).matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),[pd]));
 ck("no_holes_axioms_or_unsafe",!/\b(sorry|admit|native_decide|unsafe|by_contra)\b|^\s*axiom\s/m.test(clean(S)));
 ck("no_new_decide_certificate",!/\bdecide\b/.test(clean(S)));
 const oldBody=defBody(s3,oldPd,oldName),newBody=defBody(S,pd,name),suffix=" ∧\n      b=1 ∧ e=0 ∧ h=0";
 ck("whole_original_predicate_literal",newBody===oldBody+suffix);
 ck("53_original_to56_conjuncts",oldBody.split("∧").length===53&&newBody.split("∧").length===56);
 const unpack=S.match(/rcases parent with ⟨([\s\S]*?)⟩/)[1].replace(/\s/g,"").split(",");
 const pack=S.match(/exact ⟨prior,([\s\S]*?)⟩/)[0].slice("exact ⟨".length,-1).replace(/\s/g,"").split(",");
 ck("62_original65_reconstructed",unpack.length===62&&pack.length===65);
 ck("same62_names_in_same_order",eq(pack.slice(0,62),unpack));
 ck("only_b1_e0_h0_appended",eq(pack.slice(62),["b1","e0","h0"]));
 ck("same_original_witnesses",eq(unpack.slice(0,8),["prior","u","v","w","R","J","b","h"])&&unpack.includes("x")&&unpack.includes("e"));
 ck("caller_full_type_literal_except_result_name",norm(header(S,name).replaceAll(pd,oldPd))===norm(header(s3,oldName)));
 ck("new_caller_keeps_only109_can_head",norm(header(S,name))===norm("(t n : Nat) (d : Nat → Nat) (late : 109≤t) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : LateOneCaseLowBranchAt t n d"));
 const parent010Type="(t L h : Nat) (d : Nat → Nat) (room : 6≤L) (hh : h<2) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,11,1+4*h]) (late : 102≤t) : False";
 ck("parent010_full_public_api",norm(header(s010,"actual_late_four_fourteen_fourteen_eleven_impossible"))===norm(parent010Type));
 const audit010=clean(I.parent_010_audit),a010=audit010.indexOf("example")+"example".length,b010=audit010.indexOf(":=",a010);
 ck("parent010_full_audit_same_type",norm(audit010.slice(a010,b010))===norm(parent010Type));
 ck("same_X_call_exact_arguments",norm(S).includes(norm("actual_late_four_fourteen_fourteen_eleven_impossible (t-7) J h x (by omega) hbit canX bad (by omega)")));
 ck("same_X_canonical_clause",norm(newBody).includes(norm("Canonical (orbit 196 (t-7)) x J")));
 ck("same_X_width_guard",norm(newBody).includes(norm("8≤J"))&&8>=6);
 ck("same_X_own_clock_guard",109-7===102&&norm(header(S,name)).includes(norm("(late : 109≤t)")));
 ck("same_X_bit_guard",norm(newBody).includes(norm("h<2")));
 ck("same_X_exact_head5_clause",norm(newBody).includes(norm("wordPrefix (columnSum x J) 5=[4,9+5*e,15-e,1+4*b+10*e,10*b+(3+9*h-e)/2]")));
 ck("classical_contradiction_supported_form",S.includes("apply Classical.byContradiction\n    intro hn"));
 const cases=[],removed=[],kept=[],headIdentities=[];
 for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++){
  if(!(b+e+h<=2&&b+e>=1&&b+h<=1&&b+e===1))continue;
  cases.push([b,e,h]);
  if(b===0){const head=[4,9+5*e,15-e,1+4*b+10*e,10*b+Math.floor(Math.max(0,3+9*h-e)/2)];
   const expected=[4,14,14,11,1+4*h];headIdentities.push({bits:[b,e,h],head,expected});ck("closed_head_identity_"+[b,e,h].join(""),eq(head,expected));removed.push([b,e,h]);
  }else kept.push([b,e,h]);
 }
 ck("exact_parent_three_bit_cases",eq(cases,[[0,1,0],[0,1,1],[1,0,0]]));
 ck("only010011_removed",eq(removed,[[0,1,0],[0,1,1]]));
 ck("only100_retained",eq(kept,[[1,0,0]]));
 const examples=clean(audit).split(/\n(?=example )/).filter(x=>x.startsWith("example "));
 ck("two_complete_audit_examples",examples.length===2);
 ck("complete_theorem_audit",norm(examples[0].slice("example".length,examples[0].indexOf(":=")))===norm(header(S,name)));
 const marker="= (",start=examples[1].indexOf(marker)+marker.length,end=examples[1].lastIndexOf(") := rfl");
 ck("whole_expanded_predicate_audit",start>=marker.length&&end>start&&norm(examples[1].slice(start,end))===norm(newBody));
 const expectedQueries=[I.selected_namespace+"."+name,I.selected_namespace+"."+pd];
 for(const[k,text]of Object.entries({source:S,audit,imported}))
  ck("exact_axiom_queries_"+k,eq([...clean(text).matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].replace(/^_root_\./,"")),expectedQueries));
 ck("helper_authorship_explicit",I.contribution_disclosure.author==="/root/lean_environment/retained169_scope_check"&&I.contribution_disclosure.selected_fragment.git_blob==="6969fb12886818142ab9a9c2623de750e700627d");
 ck("parent010_peer_not_invented",I.parent_010_peer.status==="IN_PROGRESS_NO_SEALED_MAP"&&I.parent_010_peer.independent_parent_peer_performed_here===false);
 ck("source_no_local_inverse_enumeration",!/(rootsInv|inverseLayer|closedChain|layer\d+_checked)/.test(clean(S)));
 return {
  schema:"p196-late-one-case-independent-consumer-review-actual-v1",
  status:checks.every(x=>x.pass)?"PASS_SCOPED_SOURCE_REVIEW_PENDING_PARENTS":"REVIEW_CHECK_FAILURE",
  passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
  graph:{inherited:161,object_pinned:139,historical_null:22,pending:29,targets:1,nodes:191,project_edges:edges.length,standard_edges:standard.length,whole_shared_provider_rows:shared.length,metadata_variants:2,header_projection_reconciliations:5},
  predicate:{original_conjuncts:53,selected_conjuncts:56,original_constructor_arguments:62,selected_constructor_arguments:65,appended:["b=1","e=0","h=0"]},
  bit_cases:{parent:cases,excluded:removed,survivor:kept,head_identities:headIdentities},
  resolved_finding:"LATE1-GRAPH-01",parent_010_peer:I.parent_010_peer,contribution_disclosure:I.contribution_disclosure,
  qualification:"Scoped independent new thin-consumer source/API/type and full literal source-union check. No independent whole010 claim: that parent contains reviewer-authored helpers and is separately reviewed by Frontier. No parent arrays, inverse layers, accepted proofs, compiler or native action executed.",
  native_actions:0,parent_inverse_layer_evaluations:0,accepted_proof_replays:0,objects_read:0,ref_actions:0
 };
}
