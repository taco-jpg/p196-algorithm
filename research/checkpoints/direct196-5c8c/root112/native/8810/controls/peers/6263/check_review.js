"use strict";
// Pure source/API inspection. This script never invokes Lean or a checker.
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

function runReview6263(I,H){
  const checks=[];
  function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});}
  function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pin(body,p,id){const d=H.dig(body);check(id,["bytes","sha256","git_blob"].every(k=>d[k]===p[k]),{expected:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},actual:d});}
  function imports(s){return [...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
  function decl(s,name){
    const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);
    if(!m)throw Error("Missing declaration "+name);
    let body=s.slice(m.index);
    const e=/\n(?:(?:private )?(?:theorem|def|abbrev|macro|structure|inductive)\s|namespace\s|end(?:\s|$)|#print|open\s|set_option)/.exec(body);
    if(e)body=body.slice(0,e.index);
    return body.trimEnd()+"\n";
  }
  const s=I.candidate.source,a=I.candidate.audit,P=JSON.parse(I.candidate.plan),Q=JSON.parse(I.parent_plan),M=JSON.parse(I.candidate.author_map),oldMap=JSON.parse(I.prior_peer.map),oldReview=JSON.parse(I.prior_peer.files["review.json"]),oldChecks=JSON.parse(I.prior_peer.files["checks.json"]),oldContracts=JSON.parse(I.prior_peer.files["supplier_contracts.json"]);
  const nameToKey={"BSixTwoSixThreeObstruction.lean":"source","BSixTwoSixThreeObstruction.full3.audit.lean":"audit","dependency_plan.json":"plan","README.md":"readme","prepare_packet.py":"builder","public_contracts.json":"types"};
  check("primary_map_schema",M.schema==="p196.6263.source-publication.v1"&&M.entries.length===6&&M.native_actions===0&&M.all_bodies_created===true&&M.all_bodies_readback_exact===true,{entries:M.entries.length,status:M.status});
  for(const r of M.entries)pin(I.candidate[nameToKey[r.relative_path]],r,"primary_identity:"+r.relative_path);
  pin(I.parent_plan,P.parent_source_plan,"selected_621_plan_identity");
  pin(s,P.target.source,"target_source_binding");pin(a,P.target.audit,"target_audit_binding");
  check("target_status",P.status==="SOURCE_ONLY_UNCOMPILED_PENDING_621"&&M.status===P.status&&JSON.parse(I.candidate.types).status===P.status,{status:P.status});
  check("no_execution_credit",P.native_actions===0&&P.accepted_dependency_rebuilds===0&&P.accepted_dependency_replays===0,{native_actions:P.native_actions,rebuilds:P.accepted_dependency_rebuilds,replays:P.accepted_dependency_replays});
  const names=["actual_one_ten_eleven_zero_impossible","actual_three_one_three_one_impossible","actual_six_two_six_three_impossible"],heads=["[1,10,11,0]","[3,1,3,1]","[6,2,6,3]"],ns="Direct196Overflow.BSixTwoSixThreeObstruction";
  const publicHeaders=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)([\s\S]*?) := by/gm)].map(m=>({name:m[1],header:"theorem "+m[1]+m[2]}));
  check("three_public_theorems",equal(publicHeaders.map(x=>x.name),names),{names:publicHeaders.map(x=>x.name)});
  const expectedHeaders={};
  names.forEach((n,i)=>{
    const h="theorem "+n+"\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4="+heads[i]+") : False";
    expectedHeaders[n]=h;
    check("complete_public_type:"+n,publicHeaders[i]?.header===h,{expected:h,actual:publicHeaders[i]?.header});
    check("complete_audit_type:"+n,a.includes(h.replace("theorem "+n,"example")+" :=\n  "+n+" t n d room can head"),{head:heads[i],own_width:"5≤n",clock_guard:false});
    check("source_audit_axioms:"+n,(s.match(new RegExp("^#print axioms "+ns+"\\."+n+"$","gm"))||[]).length===1&&(a.match(new RegExp("^#print axioms "+ns+"\\."+n+"$","gm"))||[]).length===1,{endpoint:ns+"."+n});
  });
  check("author_contracts_complete",equal(JSON.parse(I.candidate.types).headers,expectedHeaders),{headers:Object.keys(expectedHeaders)});
  const opens=s.split("namespace "+ns+"\n")[1].split("open Lean in")[0];
  let generated="import P196.Direct196Overflow.BSixTwoSixThreeObstruction\nnamespace "+ns+"\n"+opens;
  for(const n of names)generated+=expectedHeaders[n].replace("theorem "+n,"example")+" :=\n  "+n+" t n d room can head\n\n";
  generated+=names.map(n=>"#print axioms "+ns+"."+n+"\n").join("")+"end "+ns+"\n";
  check("entire_full3_audit_literal",generated===a,{source_derived_bytes:H.dig(generated).bytes,audit_bytes:H.dig(a).bytes});
  check("public_audit_counts",P.target.full_theorem_assertions===3&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0&&(a.match(/^example$/gm)||[]).length===3,{full_theorems:P.target.full_theorem_assertions,definitions:P.target.definition_signatures,examples:(a.match(/^example$/gm)||[]).length});
  check("explicit_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>s.includes(x)&&a.includes(x)),{heartbeats:1000000});
  check("no_admissions_or_compute_substitutes",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(s)&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(a),{source_and_audit:true});
  check("std_compatible_tactic_form",!/\bby_contra\b/.test(s),{by_contra_occurrences:0});
  check("no_local_donor_reproofs",(s.match(/^private theorem /gm)||[]).length===1&&!/^private (?:theorem|def) (?:NgCell|ng_cell|ng_old_inverse|low_second_nongrowing|growing_plus_nine_balance)\b/m.test(s),{new_private_theorems:(s.match(/^private theorem /gm)||[]).length});
  const aliases=[...s.matchAll(/macro "([^"]+)" : term => pure \(mkIdent \(mkPrivateNameCore\n  `([^\n]+)\n  `([^)]+)\)\)/g)].map(m=>({alias:m[1],module:m[2],name:m[3]}));
  const expectedAliases=[
    {alias:"zeroFourthPlusNineBalance",module:"P196.Actual196TwoFourteenOuterLastRows",name:"Actual196TwoFourteenOuterAncestry.growing_plus_nine_balance"},
    {alias:"zeroFourthNgCell",module:"P196.Direct196Overflow.BTenEighteenZeroNineReturn",name:"Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell"},
    {alias:"zeroFourthNgInverse",module:"P196.Direct196Overflow.BTenEighteenZeroNineReturn",name:"Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse"},
    {alias:"zeroFourthLowSecond",module:"P196.Direct196Overflow.BSixTwoOneObstruction",name:"Direct196Overflow.BSixTwoOneObstruction.low_second_nongrowing"}
  ];
  check("four_exact_private_aliases",equal(aliases,expectedAliases),{aliases});
  for(const x of aliases){
    const suffix=x.name.slice(x.name.lastIndexOf(".")+1),namespace=x.name.slice(0,x.name.lastIndexOf(".")),body=I.suppliers[x.module];
    check("private_alias_binding:"+x.alias,body.includes("namespace "+namespace+"\n")&&new RegExp("^private theorem "+suffix+"\\b","m").test(body),{module:x.module,name:x.name,declaration:decl(body,suffix)});
  }
  pin(oldContracts.official_source,oldContracts.official_private_name,"official_private_name_source");
  check("official_private_name_construction",oldContracts.official_source.includes("def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n")&&imports(s).includes("Lean"),{official:oldContracts.official_private_name,explicit_Lean_import:true});
  check("candidate_imports_exact",equal(imports(s),P.target.imports),{imports:imports(s)});
  check("literal_old124_inventory",Object.keys(P.accepted_providers).length===124&&equal(P.accepted_providers,Q.providers),{accepted_count:Object.keys(P.accepted_providers).length});
  for(const [m,r]of Object.entries(P.accepted_providers))check("old_provider_whole_metadata:"+m,equal(r,Q.providers[m]),{module:m,source:r.source?.git_blob,object:r.object?.git_blob});
  check("pending_parent_whole_tuple",Object.keys(P.pending_providers).length===1&&equal(P.pending_providers[Q.target.module],Q.target),{parent:Q.target.module,source:Q.target.source.git_blob,audit:Q.target.audit.git_blob});
  check("graph_declared_counts",P.accepted_provider_count===124&&P.pending_provider_count===1&&P.total_predecessors===125&&P.node_count===126&&Object.keys(P.graph).length===126,{accepted:124,pending:1,nodes:Object.keys(P.graph).length});
  check("inherited_graph_literal",Object.entries(Q.graph).every(([m,v])=>equal(P.graph[m],v))&&equal(P.graph[P.target.module],P.target.imports),{old_nodes:Object.keys(Q.graph).length,new_target:P.target.module});
  check("topological_order_literal_extension",equal(P.topological_order,[...Q.topological_order,P.target.module]),{old_order:Q.topological_order.length,new_order:P.topological_order.length});
  const position=Object.fromEntries(P.topological_order.map((m,i)=>[m,i])),seen=new Set(),external=new Set();
  function visit(m){if(!P.graph[m]){external.add(m);return;}if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])visit(d);}
  visit(P.target.module);
  check("minimal_exact_closure",seen.size===126&&Object.keys(P.graph).every(m=>seen.has(m))&&equal([...external].sort(),["Lean","Std"]),{nodes:seen.size,external:[...external].sort()});
  for(const [m,ds]of Object.entries(P.graph))check("ordered_imports:"+m,ds.every(d=>!P.graph[d]||position[d]<position[m]),{module:m,imports:ds});
  for(const [m,body]of Object.entries(I.suppliers)){
    const row=P.accepted_providers[m]||P.pending_providers[m];
    pin(body,row.source,"whole_used_supplier_identity:"+m);
    check("whole_used_supplier_imports:"+m,equal(imports(body),P.graph[m]),{imports:imports(body)});
  }
  const publicSuppliers=[
    ["P196.Actual196FourteenSourceNineReturnSlice01","Actual196FourteenSourceNineReturnSlice",["prefix_four","image_four","actual_width_four_positive","growing_four_frame"]],
    ["P196.Actual196FourteenSourceEighteenZeroReturnStructure","Actual196FourteenSourceEighteenZeroReturn",["overflow_uncons","actual_nongrowing_four_relation"]],
    ["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","Actual196BSecondNongrowingRootOneGrowingRestriction",["growing_output_bounds","growing_source_balance"]],
    ["P196.Actual196BSecondNongrowingRootOneLowFourStepMode","Actual196BSecondNongrowingRootOneLowFourStepMode",["actual_head_one_growing_predecessor"]]
  ];
  for(const [module,namespace,decls]of publicSuppliers)for(const n of decls){
    const body=I.suppliers[module];
    check("public_open_supplier:"+n,body.includes("namespace "+namespace+"\n")&&new RegExp("^theorem "+n+"\\b","m").test(body)&&s.includes("open "+namespace),{module,namespace,declaration:decl(body,n)});
  }
  check("inverse_shared_private_NgCell",decl(I.suppliers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"],"ng_cell").includes("NgCell (p i)")&&decl(I.suppliers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"],"ng_old_inverse").includes("(h : NgCell x lo hi y a b)"),{same_defining_module:"P196.Direct196Overflow.BTenEighteenZeroNineReturn"});
  check("all_nine_projections_typed",(s.match(/congrArg \(fun xs : List Nat => xs\.getD [0-3] 0\)/g)||[]).length===9&&(s.match(/\bcongrArg\b/g)||[]).length===9,{typed:9,total:9});
  check("growth_own_width_transport",s.includes("change carry q R=1 at one\n  change nextWidth q R=n at next\n  have width : R+1=n := by simpa [nextWidth,one] using next"),{public_room:"5≤n",derived_predecessor_room:"4≤R"});
  check("actual_growing_selected_once",(s.match(/actual_head_one_growing_predecessor t n d/g)||[]).length===1&&s.includes("image_four q R n d (by omega) maps")&&s.includes("one_ten_eleven_zero_growing_impossible _ tail"),{same_witnesses:["r","R"],full_map:"maps"});
  const ngCells=[
    {theorem:names[1],rows:[[0,0,0,3],[1,0,1,1],[2,1,1,3],[3,1,0,1]],next:names[0],prefix:"[1,10,11,0]"},
    {theorem:names[2],rows:[[0,0,0,6],[1,0,0,2],[2,0,0,6],[3,0,0,3]],next:names[1],prefix:"[3,1,3,1]"}
  ];
  for(const x of ngCells){
    const body=decl(s,x.theorem);
    check("nongrowing_same_row_transport:"+x.theorem,(body.match(/actual_nongrowing_four_relation/g)||[]).length===1&&body.includes("canR,width,_next,maps,zero,_relation")&&body.includes("exact "+x.next+" (t-1) R r (by omega) canR source")&&body.includes("wordPrefix q 4="+x.prefix),{next:x.next,clock:"t-1",same_row:"r/R",width:"R=n"});
    for(const [i,lo,hi,y]of x.rows)check("inverse_cell_application:"+x.theorem+":"+i,body.includes("zeroFourthNgCell q R "+[i,lo,hi,y].join(" "))&&1<=y&&y<=17&&y!==9&&lo<2,{i,lo,hi,y,neutral_nine:false});
    check("four_exact_inverse_calls:"+x.theorem,(body.match(/zeroFourthNgInverse/g)||[]).length===4,{calls:4});
  }
  check("tail_growth_reverse_chain",s.includes("zeroFourthPlusNineBalance 1 1 A p z")&&s.includes("reverse0 emission1 reverse1")&&s.includes("growing_source_balance 9 2 1 B z r")&&s.includes("reverse1 emission2 reverse2")&&s.includes("growing_output_bounds 2 z 0 C r zbit rbit reverse2 emission3"),{exact_order:["plus9(A=1,p=1)","balance(A=9,B=2,p=1)","output_bounds(A=2,p=z,v=0)"]});
  check("tail_rewrites_sequential",s.includes("rw [low1,A18] at emission2\n  rw [A18,pone] at reverse1")&&s.includes("rw [low1,Blow,Bval] at emission3\n  rw [Bval] at reverse2"),{physical_reverse_carry_retained:true});
  check("prior_peer_map_status",oldMap.passed===961&&oldMap.failed===0&&oldMap.assessment_count===24&&oldMap.unresolved_findings===0&&oldMap.native_actions===0,{status:oldMap.status,passed:oldMap.passed,assessments:oldMap.assessment_count});
  for(const f of oldMap.files)pin(I.prior_peer.files[f.relative_path],f,"inherited_peer_whole_body:"+f.relative_path);
  check("prior_peer_record_consistency",oldReview.static_checks.passed===961&&oldReview.static_checks.failed===0&&oldReview.assessment_count===24&&oldChecks.passed===961&&oldChecks.failed===0&&oldChecks.checks.length===961&&oldChecks.checks.every(c=>c.passed===true),{review:oldReview.static_checks,checks:{passed:oldChecks.passed,failed:oldChecks.failed,count:oldChecks.checks.length}});
  check("pending_parent_identity_in_inherited_peer",equal(H.dig(I.suppliers[Q.target.module]),{bytes:oldMap.source.bytes,sha256:oldMap.source.sha256,git_blob:oldMap.source.git_blob})&&I.suppliers[Q.target.module]===I.prior_peer.files["input/selected_source.lean.txt"],{selected_source:oldMap.source});
  check("historical_qualification_preserved",oldReview.historical_boundaries.original_historical_gate_count===3&&oldReview.historical_boundaries.historical_wall_seconds===1210&&oldReview.historical_boundaries.new_fourth_historical_gate_imputed===false&&oldReview.historical_boundaries.canonical_adoption_imputed===false&&oldReview.portable_recovery_qualification["349_original_raw_records"]==="LOST_NOT_RECONSTRUCTED",{historical:oldReview.historical_boundaries,lost349:oldReview.portable_recovery_qualification["349_original_raw_records"]});
  check("future_composition_not_claimed",I.candidate.readme.includes("That composition is still outstanding")&&I.candidate.readme.includes("P196 remains UNDECIDED"),{scope:"three own-width-five actual head4 exclusions only"});
  return {schema:"p196.6263.independent-static-checks.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_PENDING_621_NATIVE":"REVIEW_CHECK_FAILED",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,source:H.dig(s),audit:H.dig(a),plan:H.dig(I.candidate.plan),full_theorem_assertions:3,definition_signatures:0,definition_body_assertions:0,graph:{accepted_providers:124,pending_providers:1,predecessors:125,nodes:126,external:[...external].sort()},native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_bytes_read:0,candidate_edits:0,prior_checker_reexecutions:0};
}

if (typeof module !== "undefined" && module.exports) {
  module.exports = {runReview6263, artifactHash};
  if (typeof require === "function" && require.main === module) {
    const fs = require("node:fs");
    const inputPath = process.argv[2] || "review_inputs.json";
    const outputPath = process.argv[3] || "checks.reproduced.json";
    const result = runReview6263(JSON.parse(fs.readFileSync(inputPath, "utf8")), artifactHash);
    fs.writeFileSync(outputPath, JSON.stringify(result, null, 2) + "\n");
    process.stdout.write(JSON.stringify({passed:result.passed,failed:result.failed,status:result.status}) + "\n");
    process.exitCode = result.failed ? 1 : 0;
  }
}
