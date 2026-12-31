"use strict";
// Author-only pure source/API checks. No Lean or native operation.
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

function check1018119(I,H){
 const checks=[];function ck(id,p,evidence){checks.push({id,pass:!!p,evidence});}function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function pin(s,p,id){const d=H.dig(s);ck(id,["bytes","sha256","git_blob"].every(k=>d[k]===p[k]),{expected:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},actual:d});}
 function imports(s){return [...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);}
 function declaration(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error("Missing "+n);let b=s.slice(m.index);const e=/\n(?:(?:private )?(?:theorem|def|abbrev|macro|structure|inductive)\s|namespace\s|end(?:\s|$)|#print|open\s|set_option)/.exec(b);if(e)b=b.slice(0,e.index);return b.trimEnd()+"\n";}
 const s=I.source,a=I.audit,P=JSON.parse(I.plan),B=JSON.parse(I.base_plan),C=I.public_contracts;
 const ns="Direct196Overflow.BTenEighteenElevenNineReturn",theorem="previous_ten_eighteen_eleven_nine",pred="TenEighteenElevenNineEarlierAt";
 pin(s,P.target.source,"whole_source_identity");pin(a,P.target.audit,"whole_audit_identity");pin(I.base_plan,P.provider_table_origin,"provider_table_origin_identity");
 ck("source_only_status",P.status==="SOURCE_ONLY_UNCOMPILED"&&s.includes("SOURCE_ONLY_UNCOMPILED"),{status:P.status});
 const header="theorem previous_ten_eighteen_eleven_nine\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[10,18,11,9]) :\n    TenEighteenElevenNineEarlierAt t n d";
 ck("complete_public_type",C.header===header&&s.includes(header+" := by"),{header});
 ck("single_public_and_predicate",(s.match(/^theorem /gm)||[]).length===1&&(s.match(/^def /gm)||[]).length===1&&!/^private theorem /m.test(s),{public_theorems:1,predicates:1,private_helper_proofs:0});
 ck("audit_full_public_type",a.includes(header.replace("theorem "+theorem,"example")+" :=\n  "+theorem+" t n d room can head"),{entry_width:"5≤n",additional_time_premise:false});
 const body=s.split("def "+pred+" (t n : Nat) (d : Nat → Nat) : Prop :=\n")[1]?.split("\n\ntheorem ")[0];
 ck("whole_predicate_record",body===C.body,{body});
 ck("audit_complete_predicate",a.includes("example (t n : Nat) (d : Nat → Nat) :\n    "+pred+" t n d = (\n"+body+") := rfl")&&a.includes("#check ("+pred+" : Nat → Nat → (Nat → Nat) → Prop)"),{predicate:pred});
 for(const n of [theorem,pred])ck("source_audit_axiom_print:"+n,s.split("\n").filter(x=>x==="#print axioms "+ns+"."+n).length===1&&a.split("\n").filter(x=>x==="#print axioms "+ns+"."+n).length===1,{endpoint:ns+"."+n});
 ck("full1_definition_scope",P.target.full_theorem_assertions===1&&P.target.definition_signatures===1&&P.target.definition_body_assertions===1,{full:1,definition_signature:1,definition_body:1});
 ck("strict_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>s.includes(x)&&a.includes(x)),{autoImplicit:false,async:false,heartbeats:1000000});
 ck("no_admissions_queries_or_tactic_escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s+a),{native:false});
 const aliases=[...s.matchAll(/macro "([^"]+)" : term => pure \(mkIdent \(mkPrivateNameCore\n  `([^\n]+)\n  `([^)]+)\)\)/g)].map(m=>({alias:m[1],module:m[2],name:m[3]}));
 const suffixes=["ng_cell","ng_old_inverse","ng_zero_zero_eighteen","ng_zero_one_nine","nongrowing_next_cut"];
 ck("five_direct_private_aliases",aliases.length===5&&same(aliases.map(x=>x.name.split(".").at(-1)),suffixes)&&aliases.every(x=>x.module==="P196.Direct196Overflow.BTenEighteenZeroNineReturn"&&x.name==="Direct196Overflow.BTenEighteenZeroNineReturn."+x.name.split(".").at(-1)),{aliases});
 for(const x of aliases){const name=x.name.split(".").at(-1),b=I.suppliers[x.module];ck("accepted_private_binding:"+name,/^namespace Direct196Overflow\.BTenEighteenZeroNineReturn$/m.test(b)&&new RegExp("^private theorem "+name+"\\b","m").test(b),{module:x.module,body:declaration(b,name)});}
 const pubs=[
  ["P196.Actual196FourteenSourceEighteenZeroReturnStructure","Actual196FourteenSourceEighteenZeroReturn","actual_nongrowing_four_relation"],
  ["P196.Actual196FourteenSourceEighteenZeroReturnObstructions","Actual196FourteenSourceEighteenZeroReturn","mode_ten_eighteen_four"],
  ["P196.Actual196FourteenSourceNineReturnSlice01","Actual196FourteenSourceNineReturnSlice","prefix_four"],
  ["P196.Actual196FourteenSourceNineReturnSlice02","Actual196FourteenSourceNineReturnSlice","actual_width_five_three"]
 ];
 for(const [module,namespace,name]of pubs){const b=I.suppliers[module];ck("public_scope:"+name,b.includes("namespace "+namespace+"\n")&&new RegExp("^theorem "+name+"\\b","m").test(b)&&s.includes("open "+namespace),{module,namespace,body:declaration(b,name)});}
 const oldContracts=JSON.parse(I.inherited_peer.files["supplier_contracts.json"]);
 pin(oldContracts.official_source,oldContracts.official_private_name,"official_private_name_identity");
 ck("official_private_name_mechanism",s.startsWith("import Lean\n")&&oldContracts.official_source.includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"),{method:"Lean.mkPrivateNameCore",existing_helper_credit:0});
 ck("four_typed_head_projections",(s.match(/congrArg \(fun xs : List Nat => xs\.getD [0-3] 0\)/g)||[]).length===4&&(s.match(/\bcongrArg\b/g)||[]).length===4,{typed:4});
 ck("current_width_cases_complete",s.includes("show n=5 ∨ n=6 ∨ n=7 by omega")&&s.includes("adD.2.2.2.2 2")&&s.includes("show n-1-2=3 by omega,d2,d3")&&s.includes("adD.2.2.2.2 3"),{excluded_current_widths:[5,6,7],entry_minimum:5,derived_minimum:8});
 ck("single_actual_predecessor_mode_reused",(s.match(/actual_nongrowing_four_relation t n 10 18 11 9/g)||[]).length===1&&s.includes("(mode_ten_eighteen_four 11 9)")&&!/\bprevious_columns\b/.test(s),{selected_once:true,raw_mode_reproved:false});
 ck("own_width_time_transport",s.includes("canR,width,next,maps,zero,relation")&&s.includes("have wideR : 8≤R := by omega")&&s.includes("actual_width_five_three (t-1) R r (by omega) canR")&&s.includes("have clock : 4≤t := by omega"),{same_row:"r/R",width:"R=n",clock:"t-1"});
 const cells=[[0,0,0,10],[1,0,0,18],[2,0,0,11],[3,0,1,9]];
 for(const [i,lo,hi,y]of cells)ck("physical_cell:"+i,s.includes("tenEighteenElevenNineCell q R "+[i,lo,hi,y].join(" ")),{i,lo,hi,y});
 ck("non_nine_domain_reused",(s.match(/tenEighteenElevenNineInverse _ _ _ _ _ _ cell/g)||[]).length===2,[10,11].every(y=>y>=1&&y<=17&&y!==9));
 ck("eighteen_special_inverse_order",s.includes("obtain ⟨q1,low2,far2⟩ := tenEighteenElevenNineEighteen _ _ _ cell1"),{source:9,low2:0,far2:0});
 ck("neutral_nine_both_arms",s.includes("obtain ⟨far4raw,neutral⟩ := tenEighteenElevenNineNeutral _ _ _ cell3")&&s.includes("rcases neutral with nine | fourteen")&&s.includes("exact ⟨0,by decide,nine.1,nine.2⟩")&&s.includes("exact ⟨1,by decide,fourteen.1,fourteen.2⟩"),{source_fourth:[9,14],low4:[0,1],far4:1});
 ck("fourth_far_index_explicit",s.includes("have far4 : carry q (R-4)=1 := far4raw"),{index:"R-4"});
 ck("physical_bit_selected_from_same_cell",s.includes("∃ a : Nat, a<2 ∧ q 3=9+5*a ∧ carry q 4=a"),{bit:"a",head:"q3=9+5a",physical_identity:"carry q4=a"});
 ck("source_prefix_exact",s.includes("wordPrefix q 4=[5,9,5,9+5*a]")&&s.includes("rw [prefix_four,q0,q1,q2,q3]"),{source_prefix:[5,9,5,"9+5*a"]});
 ck("selected_zero_room_only",s.includes("have selectedRoom : a=0 → 9≤R")&&s.includes("show R-4=4 by omega,low4,a0"),{excluded:"a=0,R=8",retained:"a=1,R=8"});
 const cuts=[[0,0,0],[1,0,0],[2,0,1],[3,"a",1]];
 for(const [i,lo,hi]of cuts)ck("physical_cut:"+String(i+1),s.includes("tenEighteenElevenNineCut q R "+[i,lo,hi].join(" "))&&body.includes("actualState R (columnSum r R) "+(i+1)+"=⟨0,"+lo+","+hi+",-1,true⟩"),{index:i+1,mode:0,low:lo,far:hi,delay:-1,started:true});
 const preserved=["Canonical (orbit 196 (t-1)) r R","Admissible R (columnSum r R)","R=n","8≤R","3≤t-1","a<2","nextWidth (columnSum r R) R=n","∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i","carry (columnSum r R) R=0","NoOverflow [10,18,11,9] (wordPrefix (columnSum r R) 4) 0 0","wordPrefix (columnSum r R) 4=[5,9,5,9+5*a]","(a=0 → 9≤R)"];
 for(const value of preserved)ck("retained_field:"+value,body.includes(value),{field:value});
 ck("complete_return_constructor",s.includes("exact ⟨can,head,wide,clock,r,R,a,canR,ad,width,wideR,clockR,abit,\n    next,maps,zero,relation,source,low1,far1,low2,far2,low3,far3,low4,far4,\n    cut1,cut2,cut3,cut4,selectedRoom⟩"),{same_witnesses:["r","R","a"],full_nooverflow_retained:true});
 ck("old124_table_literal",Object.keys(P.providers).length===124&&same(P.providers,B.providers),{count:124});
 for(const [m,r]of Object.entries(P.providers))ck("whole_original_provider:"+m,same(r,B.providers[m]),{source:r.source.git_blob,object:r.object.git_blob,imports:r.imports});
 ck("source_imports_exact",same(imports(s),P.target.imports)&&same(P.target.imports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]),{imports:imports(s)});
 const expectedGraph=Object.fromEntries(Object.entries(B.graph).filter(([m])=>m!==B.target.module));expectedGraph[P.target.module]=P.target.imports;
 ck("graph_exact_replacement",same(P.graph,expectedGraph)&&P.node_count===125&&Object.keys(P.graph).length===125&&P.pending_provider_count===0,{nodes:125,pending:0});
 ck("order_exact_replacement",same(P.topological_order,B.topological_order.filter(m=>m!==B.target.module).concat(P.target.module)),{removed:B.target.module,new_target:P.target.module});
 const index=Object.fromEntries(P.topological_order.map((m,i)=>[m,i])),seen=new Set(),external=new Set();
 function visit(m){if(!Object.hasOwn(P.graph,m)){external.add(m);return;}if(seen.has(m))return;seen.add(m);P.graph[m].forEach(visit);}visit(P.target.module);
 ck("minimal_reachable_graph",seen.size===125&&Object.keys(P.graph).every(m=>seen.has(m))&&same([...external].sort(),["Lean","Std"]),{reached:seen.size,external:[...external].sort()});
 for(const [m,deps]of Object.entries(P.graph))ck("topological_imports:"+m,deps.every(d=>!Object.hasOwn(P.graph,d)||index[d]<index[m]),{imports:deps});
 ck("no_pending_research_import",!Object.keys(P.graph).some(m=>/BSixTwoOneObstruction|BThreeThreeFive|BOneTenElevenOneReturn|BSixTwoSixThree/.test(m)),{pending_research_nodes:0});
 for(const [m,b]of Object.entries(I.suppliers)){pin(b,P.providers[m].source,"used_full_source:"+m);ck("used_source_imports:"+m,same(imports(b),P.graph[m]),{imports:imports(b)});}
 const OM=JSON.parse(I.inherited_peer.map),OR=JSON.parse(I.inherited_peer.files["review.json"]);
 ck("inherited_independent_authority_qualified",OM.passed===961&&OM.failed===0&&OM.assessment_count===24&&OR.historical_boundaries.original_historical_gate_count===3&&OR.historical_boundaries.historical_wall_seconds===1210&&OR.portable_recovery_qualification["349_original_raw_records"]==="LOST_NOT_RECONSTRUCTED",{inherited_static:961,old_checker_reexecuted:false,historical_gates:3,historical_wall:1210});
 for(const r of OM.files)pin(I.inherited_peer.files[r.relative_path],r,"retained_authority_body:"+r.relative_path);
 return {schema:"p196.1018119.author-static-checks.v1",status:checks.every(c=>c.pass)?"PASS_AUTHOR_STATIC_SOURCE_ONLY":"AUTHOR_STATIC_FAILURE",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,source:H.dig(s),audit:H.dig(a),plan:H.dig(I.plan),full_theorem_assertions:1,definition_signatures:1,definition_body_assertions:1,axiom_endpoints:2,accepted_provider_count:124,pending_provider_count:0,graph_count:125,author_not_independent_peer:true,native_actions:0,original_transition_queries:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
}

if (typeof module !== "undefined" && module.exports) {
  module.exports = {check1018119, artifactHash};
  if (typeof require === "function" && require.main === module) {
    const fs = require("node:fs");
    const inputPath = process.argv[2] || "author_inputs.json";
    const outputPath = process.argv[3] || "author_checks.reproduced.json";
    const result = check1018119(JSON.parse(fs.readFileSync(inputPath, "utf8")), artifactHash);
    fs.writeFileSync(outputPath, JSON.stringify(result, null, 2) + "\n");
    process.stdout.write(JSON.stringify({passed:result.passed,failed:result.failed,status:result.status}) + "\n");
    process.exitCode = result.failed ? 1 : 0;
  }
}
