"use strict";
// Pure source/API review; no Lean or native invocation.
const artifactHash = (() => {
 const utf8=s=>{const out=[];for(const c of s){const x=c.codePointAt(0);if(x<128)out.push(x);else if(x<2048)out.push(192|(x>>6),128|(x&63));else if(x<65536)out.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else out.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return Uint8Array.from(out);};
 const hex=x=>(x>>>0).toString(16).padStart(8,"0");
 function padded(b){const n=Math.ceil((b.length+9)/64)*64,p=new Uint8Array(n);p.set(b);p[b.length]=128;let bits=BigInt(b.length)*8n;for(let i=0;i<8;i++){p[n-1-i]=Number(bits&255n);bits>>=8n;}return p;}
 const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 function sha1(b){const p=padded(b),w=new Uint32Array(80);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let o=0;o<p.length;o+=64){for(let i=0;i<16;i++)w[i]=(p[o+4*i]<<24)|(p[o+4*i+1]<<16)|(p[o+4*i+2]<<8)|p[o+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}let t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return h.map(hex).join("");}
 function sha256(b){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padded(b),w=new Uint32Array(64);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let o=0;o<p.length;o+=64){for(let i=0;i<16;i++)w[i]=(p[o+4*i]<<24)|(p[o+4*i+1]<<16)|(p[o+4*i+2]<<8)|p[o+4*i+3];for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}let[a,b,c,d,e,f,g,j]=h;for(let i=0;i<64;i++){const t1=(j+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+k[i]+w[i])>>>0,t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;j=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0,(h[5]+f)>>>0,(h[6]+g)>>>0,(h[7]+j)>>>0];}return h.map(hex).join("");}
 function dig(s){const b=utf8(s),head=utf8("blob "+b.length+"\0"),g=new Uint8Array(head.length+b.length);g.set(head);g.set(b,head.length);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(g)};}
 return {utf8,sha1,sha256,dig};
})();

function runReview110111(I,H){
 const checks=[];function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function pin(s,p,id){const d=H.dig(s);check(id,["bytes","sha256","git_blob"].every(k=>d[k]===p[k]),{expected:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},actual:d});}
 function imports(s){return [...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error("Missing "+n);let b=s.slice(m.index);const e=/\n(?:(?:private )?(?:theorem|def|abbrev|macro|structure|inductive)\s|namespace\s|end(?:\s|$)|#print|open\s|set_option)/.exec(b);if(e)b=b.slice(0,e.index);return b.trimEnd()+"\n";}
 const s=I.candidate.source,a=I.candidate.audit,P=JSON.parse(I.candidate.plan),Q=JSON.parse(I.parent_plan),M=JSON.parse(I.candidate.map),C=JSON.parse(I.candidate.types),OM=JSON.parse(I.prior_peer.map),OR=JSON.parse(I.prior_peer.files["review.json"]),OC=JSON.parse(I.prior_peer.files["supplier_contracts.json"]);
 const nameKey={"BOneTenElevenOneReturn.lean":"source","BOneTenElevenOneReturn.full2.audit.lean":"audit","dependency_plan.json":"plan","README.md":"readme","prepare_packet.py":"builder","public_contracts.json":"types"};
 check("six_original_packet_entries",M.schema==="p196.110111.source-publication.v1"&&M.entries.length===6&&M.native_actions===0,{entries:M.entries.length,status:M.status});
 for(const r of M.entries)pin(I.candidate[nameKey[r.relative_path]],r,"original_primary_identity:"+r.relative_path);
 pin(s,P.target.source,"selected_source_binding");pin(a,P.target.audit,"selected_audit_binding");pin(I.parent_plan,P.old_provider_table_origin,"old_provider_origin");
 check("uncompiled_status_preserved",P.status==="SOURCE_ONLY_UNCOMPILED"&&C.status===P.status&&M.status===P.status,{status:P.status});
 check("no_execution_credit",P.native_actions===0&&P.accepted_dependency_rebuilds===0&&P.accepted_dependency_replays===0,{native:P.native_actions,rebuilds:P.accepted_dependency_rebuilds,replays:P.accepted_dependency_replays});
 const ns="Direct196Overflow.BOneTenElevenOneReturn",predicate="OneTenElevenOneEarlierAt",names=["previous_one_ten_eleven_one","actual_one_ten_eleven_one_width"];
 const expectedHeaders={
  previous_one_ten_eleven_one:"theorem previous_one_ten_eleven_one\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[1,10,11,1]) :\n    OneTenElevenOneEarlierAt t n d",
  actual_one_ten_eleven_one_width:"theorem actual_one_ten_eleven_one_width\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[1,10,11,1]) : 10≤n"
 };
 const actualHeaders=Object.fromEntries([...s.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)].map(m=>[m[1],"theorem "+m[1]+m[2]]));
 check("two_public_headers_exact",eq(actualHeaders,expectedHeaders),{expected:expectedHeaders,actual:actualHeaders});
 check("author_header_record_exact",eq(C.full_public_headers,expectedHeaders)&&C.public_extra_width_premises===0&&C.public_extra_time_premises===0,{width_premises:C.public_extra_width_premises,time_premises:C.public_extra_time_premises});
 for(const n of names)check("full_theorem_audit:"+n,a.includes(expectedHeaders[n].replace("theorem "+n,"example")+" :=\n  "+n+" t n d can head"),{header:expectedHeaders[n]});
 const body=[
 "  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,10,11,1] ∧",
 "  10≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),",
 "    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧",
 "    9≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧",
 "    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧",
 "    carry (columnSum r R) R=1 ∧",
 "    wordPrefix (columnSum r R) 4=[10,18,11,9] ∧",
 "    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧",
 "    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧",
 "    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧",
 "    carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧",
 "    actualState R (columnSum r R) 1=⟨1,1,1,1,true⟩ ∧",
 "    actualState R (columnSum r R) 2=⟨1,1,1,9,true⟩ ∧",
 "    actualState R (columnSum r R) 3=⟨1,1,0,1,true⟩ ∧",
 "    actualState R (columnSum r R) 4=⟨1,1,0,9,true⟩ ∧",
 "    OverflowTail [10,11,1] (segment (columnSum r R) 1 3) 10 1 1"
 ].join("\n");
 const defHeader="def OneTenElevenOneEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=\n";
 const sourceBody=s.split(defHeader)[1]?.split("\n\ntheorem ")[0];
 check("complete_predicate_exact",sourceBody===body&&C.complete_predicate_body===body,{expected_body:body,source_body:sourceBody});
 check("expanded_predicate_audit_literal",a.includes("example (t n : Nat) (d : Nat → Nat) :\n    OneTenElevenOneEarlierAt t n d = (\n"+body+") := rfl"),{complete_body_bytes:H.dig(body).bytes});
 check("predicate_typed_signature",a.includes("#check (OneTenElevenOneEarlierAt : Nat → Nat → (Nat → Nat) → Prop)"),{signature:"Nat → Nat → (Nat → Nat) → Prop"});
 const opens=s.split("namespace "+ns+"\n")[1].split("open Lean in")[0];
 let rebuilt="import P196.Direct196Overflow.BOneTenElevenOneReturn\nnamespace "+ns+"\n"+opens;
 for(const n of names)rebuilt+=expectedHeaders[n].replace("theorem "+n,"example")+" :=\n  "+n+" t n d can head\n\n";
 rebuilt+="#check (OneTenElevenOneEarlierAt : Nat → Nat → (Nat → Nat) → Prop)\n\n";
 rebuilt+="example (t n : Nat) (d : Nat → Nat) :\n    OneTenElevenOneEarlierAt t n d = (\n"+body+") := rfl\n\n";
 rebuilt+=[...names,predicate].map(n=>"#print axioms "+ns+"."+n+"\n").join("")+"end "+ns+"\n";
 check("entire_audit_reconstructed_literal",a===rebuilt,{expected:H.dig(rebuilt),actual:H.dig(a)});
 for(const n of [...names,predicate])check("all_source_audit_axiom_prints:"+n,(s.match(new RegExp("^#print axioms "+ns+"\\."+n+"$","gm"))||[]).length===1&&(a.match(new RegExp("^#print axioms "+ns+"\\."+n+"$","gm"))||[]).length===1,{endpoint:ns+"."+n});
 check("public_counts",P.target.full_theorem_assertions===2&&P.target.definition_signatures===1&&P.target.definition_body_assertions===1&&(s.match(/^def /gm)||[]).length===1&&(s.match(/^theorem /gm)||[]).length===2,{full:2,signatures:1,bodies:1,endpoints:3});
 check("strict_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(v=>s.includes(v)&&a.includes(v)),{heartbeats:1000000});
 check("no_admission_or_native_substitution",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(s)&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(a),{source_and_audit:true});
 check("no_unavailable_contradiction_tactic",!/\bby_contra\b/.test(s),{by_contra:0});
 const aliases=[...s.matchAll(/macro "([^"]+)" : term => pure \(mkIdent \(mkPrivateNameCore\n  `([^\n]+)\n  `([^)]+)\)\)/g)].map(m=>({alias:m[1],module:m[2],name:m[3]}));
 const expectedAliases=[
  {alias:"oneElevenActualPlusNine",module:"P196.Actual196TwoFourteenOuterLastRows",name:"Actual196TwoFourteenOuterAncestry.growing_actual_plus_nine_balance"},
  {alias:"oneElevenGrowingEmission",module:"P196.Direct196Overflow.BTenEighteenZeroNineReturn",name:"Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission"},
  {alias:"oneElevenGrowingCut",module:"P196.Direct196Overflow.BTenEighteenZeroNineReturn",name:"Direct196Overflow.BTenEighteenZeroNineReturn.growing_next_cut"},
  {alias:"oneElevenRoomFive",module:"P196.Direct196Overflow.BTenEighteenZeroNineReturn",name:"Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three"}
 ];
 check("four_private_aliases_exact",eq(aliases,expectedAliases),{aliases});
 for(const x of aliases){const n=x.name.split(".").at(-1),namespace=x.name.slice(0,-n.length-1),b=I.suppliers[x.module];check("exact_private_supplier:"+x.alias,b.includes("namespace "+namespace+"\n")&&new RegExp("^private theorem "+n+"\\b","m").test(b),{module:x.module,name:x.name,body:decl(b,n)});}
 pin(OC.official_source,OC.official_private_name,"official_private_name_body");
 check("official_private_mechanism",OC.official_source.includes("def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n")&&imports(s)[0]==="Lean",{official:OC.official_private_name});
 const privateNames=[...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
 check("only_two_new_private_proofs",eq(privateNames,["selected_one_scalar","lift_three_pred_clock"]),{private_names:privateNames,accepted_helper_proofs_copied:0});
 const publicSuppliers=[
  ["P196.Actual196FourteenSourceNineReturnSlice01","Actual196FourteenSourceNineReturnSlice",["prefix_three","prefix_four","image_four","actual_width_four_positive","growing_four_frame"]],
  ["P196.Actual196FourteenSourceNineReturnSlice02","Actual196FourteenSourceNineReturnSlice",["actual_width_five_three"]],
  ["P196.Actual196FourteenSourceNineReturnSlice03","Actual196FourteenSourceNineReturnSlice",["growing_actual_interior_balance"]],
  ["P196.Actual196BSecondNongrowingRootOneLowFourStepMode","Actual196BSecondNongrowingRootOneLowFourStepMode",["actual_head_one_growing_predecessor"]]
 ];
 for(const [module,namespace,names0]of publicSuppliers)for(const n of names0){const b=I.suppliers[module];check("public_namespace_binding:"+n,b.includes("namespace "+namespace+"\n")&&new RegExp("^theorem "+n+"\\b","m").test(b)&&s.includes("open "+namespace),{module,namespace,body:decl(b,n)});}
 check("source_imports_exact",eq(imports(s),P.target.imports),{imports:imports(s)});
 check("old124_whole_table_literal",Object.keys(P.providers).length===124&&eq(P.providers,Q.providers),{provider_count:Object.keys(P.providers).length});
 for(const [m,r]of Object.entries(P.providers))check("original_whole_provider:"+m,eq(r,Q.providers[m]),{source:r.source.git_blob,object:r.object.git_blob,imports:r.imports});
 check("no_pending_provider",P.pending_provider_count===0&&!Object.hasOwn(P.providers,Q.target.module)&&!Object.hasOwn(P.graph,Q.target.module)&&!Object.keys(P.graph).some(x=>/BThreeThreeFive|BSixTwoSixThree/.test(x)),{pending:0,old_plan_target_excluded:Q.target.module});
 const expectedGraph=Object.fromEntries(Object.entries(Q.graph).filter(([m])=>m!==Q.target.module));expectedGraph[P.target.module]=P.target.imports;
 check("exact_graph_replace_target",eq(P.graph,expectedGraph)&&P.node_count===125&&Object.keys(P.graph).length===125,{nodes:125,old_target_removed:Q.target.module,new_target:P.target.module});
 check("exact_topological_extension",eq(P.topological_order,[...Q.topological_order.filter(m=>m!==Q.target.module),P.target.module]),{nodes:P.topological_order.length});
 const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i])),seen=new Set(),external=new Set();
 function visit(m){if(!Object.hasOwn(P.graph,m)){external.add(m);return;}if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])visit(d);}
 visit(P.target.module);
 check("minimal_graph_and_runtime_roots",seen.size===125&&Object.keys(P.graph).every(m=>seen.has(m))&&eq([...external].sort(),["Lean","Std"])&&eq(P.standard_runtime_roots,["Lean","Std"]),{reached:seen.size,external:[...external].sort()});
 for(const [m,ds]of Object.entries(P.graph))check("topological_imports:"+m,ds.every(d=>!Object.hasOwn(P.graph,d)||pos[d]<pos[m]),{imports:ds});
 for(const [m,b]of Object.entries(I.suppliers)){pin(b,P.providers[m].source,"used_whole_source:"+m);check("used_actual_imports:"+m,eq(imports(b),P.graph[m]),{imports:imports(b)});}
 check("four_typed_head_projections",(s.match(/congrArg \(fun xs : List Nat => xs\.getD [0-3] 0\)/g)||[]).length===4&&(s.match(/\bcongrArg\b/g)||[]).length===4,{typed:4});
 check("width_derived_from_asymmetric_three",s.includes("oneElevenRoomFive t n 1 10 11 d can head3 (by decide) (by decide)")&&s.includes("rw [prefix_three,d0,d1,d2]"),{conditions:["1≠11","10≠11"],no_public_room:true});
 check("same_actual_predecessor_once",(s.match(/actual_head_one_growing_predecessor t n d/g)||[]).length===1&&!/\bprevious_columns\b/.test(s),{same_row:"r/R",actual_supplier_calls:1});
 check("explicit_actual_width_normalization",s.includes("change carry q R=1 at one\n  change nextWidth q R=n at next\n  have width : R+1=n := by simpa [nextWidth,one] using next"),{width:"R+1=n",initial_room:"4≤R"});
 check("first_plus_nine_instantiation",s.includes("oneElevenActualPlusNine q R 1 1 1 ad")&&s.includes("show R-1+1=R by omega")&&s.includes("((maps 1 (by omega)).trans d1)"),{i:1,A:1,p:1});
 check("interior_balance_instantiation",s.includes("growing_actual_interior_balance q R 2 9 2 1 ad")&&s.includes("show R-2+1=R-1 by omega")&&s.includes("((maps 2 (by omega)).trans d2)"),{i:2,A:9,B:2,p:1});
 check("fourth_physical_emission",s.includes("nextColumns q R 3=(q 3+carry q 3)%10+(q 2+f)%10 at emission")&&s.includes("rw [third,low3,(maps 3 (by omega)).trans d3] at emission"),{current_fourth:1,predecessor_third:"2+9*z"});
 check("fourth_physical_reverse",s.includes("folded_carry_transition q R 3 (by omega) ad.2.2.2.1")&&s.includes("change carry q (R-3)=(q 3+carry q (R-1-3))/10 at raw")&&s.includes("simpa only [Nat.sub_sub,Nat.reduceAdd] using raw.symm"),{reverse:"(q 3+c)/10=f",indices:["R-3","R-4"]});
 const scalar=decl(s,"selected_one_scalar");
 check("new_scalar_complete_domain",scalar.includes("(E z f c : Nat) (bound : E≤18) (zbit : z<2) (fbit : f<2) (cbit : c<2)")&&scalar.includes("(out : 1=(E+z)%10+(2+9*z+f)%10) (reverse : (E+c)/10=f)")&&scalar.includes("z=1 ∧ f=0 ∧ E=9 ∧ c=0"),{body:scalar});
 check("scalar_explicit_bit_partition",scalar.includes("show z=0 ∨ z=1 by omega")&&scalar.includes("show f=0 ∨ f=1 by omega")&&scalar.includes("Nat.mod_eq_of_lt")&&scalar.includes("have E9 : E=9")&&scalar.includes("have c0 : c=0"),{z_zero_and_one:true,f_zero_and_one:true});
 const portStatements=[
 "have far2 : carry q (R-2)=1 := z1","have far3 : carry q (R-3)=0 := f0","have far4 : carry q (R-4)=0 := c0","rw [z1] at low3",
 "have low4 : carry q 4=1 := by\n    change (q 3+carry q 3)/10=1\n    rw [q3,low3]"
 ];
 check("exact_selected_physical_ports",portStatements.every(x=>s.includes(x)),{lower:[1,1,1,1],upper:[1,1,0,0]});
 const wide=s.split("  have wideR : 9≤R := by\n")[1]?.split("  have clockR")[0];
 check("all_five_small_width_cases",!!wide&&wide.includes("show R=4 ∨ R=5 ∨ R=6 ∨ R=7 ∨ R=8 by omega"),{initial_R_lower:4,eliminated:[4,5,6,7,8]});
 const corners=[
  ["R4_reflection","show R-1-0=3 by omega,first,q3",["q0=10","q3=9"]],
  ["R5_odd_center","rw [q2] at center",["q2=11","q2%2=0"]],
  ["R6_reflection","show R-1-2=3 by omega,q2,q3",["q2=11","q3=9"]],
  ["R7_odd_center","rw [q3] at center",["q3=9","q3%2=0"]],
  ["R8_same_carry","show R-4=4 by omega,low4",["carry q4=1","carry q4=0"]]
 ];
 for(const [id,text0,facts]of corners)check("width_corner:"+id,wide?.includes(text0),{facts});
 check("source_clock_derivation",s.includes("actual_width_five_three (t-1) R r (by omega) canR")&&s.includes("lift_three_pred_clock t clockR")&&decl(s,"lift_three_pred_clock").includes("(h : 3≤t-1) : 4≤t"),{oldest_clock:"3≤t-1",current_clock:"4≤t"});
 const cuts=[[0,1,1,1,"first"],[1,1,1,9,"q1"],[2,1,0,1,"q2"],[3,1,0,9,"q3"]];
 for(const [i,lo,hi,digit,coefficient]of cuts)check("physical_cut:"+String(i+1),s.includes("oneElevenGrowingCut q R "+[i,lo,hi,digit].join(" "))&&s.includes("(by rw ["+coefficient+"])"),{i:i+1,low:lo,high:hi,delay:digit});
 const finalTuple="exact ⟨can,head,by omega,lift_three_pred_clock t clockR,r,R,canR,ad,\n    wideR,clockR,width,next,maps,one,source,low1,far1,low2,far2,low3,far3,\n    low4,far4,cut1,cut2,cut3,cut4,tail⟩";
 check("complete_same_witness_final_tuple",s.includes(finalTuple),{inner_conjuncts:22,same_witnesses:["r","R"],tail_retained:true,full_maps_retained:true});
 check("width_corollary_projects_same_contract",decl(s,names[1]).includes("(previous_one_ten_eleven_one t n d can head).2.2.1"),{projection:"current10≤n"});
 check("inherited_source_peer_qualification",OM.passed===961&&OM.failed===0&&OM.assessment_count===24&&OM.unresolved_findings===0&&OM.native_actions===0,{map:H.dig(I.prior_peer.map),reexecuted:false});
 for(const r of OM.files)pin(I.prior_peer.files[r.relative_path],r,"inherited_peer_body:"+r.relative_path);
 check("historical_gate_qualification",OR.historical_boundaries.original_historical_gate_count===3&&OR.historical_boundaries.historical_wall_seconds===1210&&OR.historical_boundaries.new_fourth_historical_gate_imputed===false&&OR.historical_boundaries.canonical_adoption_imputed===false&&OR.portable_recovery_qualification["349_original_raw_records"]==="LOST_NOT_RECONSTRUCTED",{boundaries:OR.historical_boundaries,old349:OR.portable_recovery_qualification["349_original_raw_records"]});
 check("future_chains_not_asserted",I.candidate.readme.includes("not asserted by this file")&&I.candidate.readme.includes("P196 remains UNDECIDED"),{scope:"actual110111 same growing predecessor and current width lower bound"});
 return {schema:"p196.110111.independent-static-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_PENDING_TARGET_NATIVE":"REVIEW_CHECK_FAILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:H.dig(s),audit:H.dig(a),plan:H.dig(I.candidate.plan),full_theorem_assertions:2,definition_signatures:1,definition_body_assertions:1,axiom_print_endpoints:3,graph:{accepted_providers:124,pending_providers:0,nodes:125,external:[...external].sort()},native_actions:0,candidate_edits:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_bytes_read:0,inherited_checker_reexecutions:0};
}

if (typeof module !== "undefined" && module.exports) {
  module.exports = {runReview110111, artifactHash};
  if (typeof require === "function" && require.main === module) {
    const fs = require("node:fs");
    const inputPath = process.argv[2] || "review_inputs.json";
    const outputPath = process.argv[3] || "checks.reproduced.json";
    const result = runReview110111(JSON.parse(fs.readFileSync(inputPath, "utf8")), artifactHash);
    fs.writeFileSync(outputPath, JSON.stringify(result, null, 2) + "\n");
    process.stdout.write(JSON.stringify({passed:result.passed,failed:result.failed,status:result.status}) + "\n");
    process.exitCode = result.failed ? 1 : 0;
  }
}
