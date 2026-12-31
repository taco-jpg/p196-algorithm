return function runAuthorChecks(files) {
 const {utf8,sha256}=(new Function(files["checks/hash_integrity.js"]))();
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok)throw new Error(id+": "+JSON.stringify(detail));}
 const J=JSON.parse,S=files["BNineFourteenZeroExclusion.lean"],A=files["BNineFourteenZeroExclusion.full2.audit.lean"];
 const P=J(files["dependency_plan.json"]),O=J(files["reference/old124_plan.json"]),U=J(files["utility_attribution.json"]),C=J(files["public_contracts.json"]);
 check("hash.empty",sha256("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","standard functional vector");
 check("hash.abc",sha256("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","standard functional vector");
 for(const[label,body,pin]of[["source",S,P.target.source],["audit",A,P.target.audit],["old124",files["reference/old124_plan.json"],P.old124_original_plan]]){
  check(label+".bytes",utf8(body).length===pin.bytes,pin.bytes);check(label+".sha256",sha256(body)===pin.sha256,pin.sha256);
 }
 const imports=[...S.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]);
 check("source.imports",eq(imports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"])&&eq(imports,P.target.imports),"one accepted P196 import plus existing Lean runtime");
 check("source.options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>S.includes(x)),"frozen elaboration options");
 check("source.no_admission",!/\b(?:sorry|admit|unsafe|by_contra)\b/.test(S)&&!/^axiom\b/m.test(S),"no admission, new axiom or unavailable bare contradiction tactic");
 const names=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),theorems=Array.isArray(C)?C:C.theorems;
 check("public.count",names.length===2&&eq(names,theorems.map(t=>t.name)),"two public theorem declarations");
 check("public.no_predicates",!/^def\b/m.test(S)&&P.target.definition_endpoints.length===0,"no new predicate");
 for(let i=0;i<theorems.length;i++){
  const t=theorems[i],qn="Direct196Overflow.BNineFourteenZeroExclusion."+t.name;
  check(t.name+".header",S.includes(t.header+" := by"),"complete literal public header");
  check(t.name+".plan",P.target.theorem_endpoints[i].name===qn&&P.target.theorem_endpoints[i].raw_type===t.raw_type,"whole target type in plan");
  check(t.name+".only_actual_head_inputs",(t.raw_type.match(/\(t n : Nat\) \(d : Nat → Nat\)/g)||[]).length===1&&!/\((?:room|clock|positive|h[ntLKR])\b/.test(t.raw_type),"no public width, clock, fourth or mode premise");
  check(t.name+".audit_type",A.includes("example"+t.raw_type+" :=\n  _root_."+qn+" t n d can head"),"complete typed example");
  check(t.name+".source_print",S.includes("#print axioms "+qn),"source print");
  check(t.name+".audit_print",A.includes("#print axioms "+qn),"audit print");
 }
 check("audit.examples",([...A.matchAll(/^example\b/gm)]).length===2,"two complete typed examples");
 check("audit.prints",([...A.matchAll(/^#print axioms /gm)]).length===2,"two axiom prints");
 check("source.prints",([...S.matchAll(/^#print axioms /gm)]).length===2,"two axiom prints");
 check("source.single_canonical_selection",([...S.matchAll(/actual_nongrowing_four_relation t n/g)]).length===1&&!/\bprevious_columns\b/.test(S),"same canonical predecessor chosen once");
 check("source.width_derived",S.includes("accepted914Ten[actual_room_five_of_three] t n 9 14 0 d can head"),"own width derived from actual prefix");
 check("source.arbitrary_fourth",S.includes("accepted914Ten[prefix_three_four] (columnSum d n) 9 14 0 head")&&S.includes("actual_nongrowing_four_relation t n 9 14 0 (columnSum d n 3)"),"actual fourth used without a premise");
 check("source.same_map",S.includes("(image_four q R n d (by omega) mapsR).trans head4"),"same predecessor full-map transport");
 check("source.three_physical_cells",([...S.matchAll(/:= accepted914Ten\[ng_cell\]/g)]).length===3,"original three cells only");
 check("source.first_nine_complete",S.includes("accepted914Ten[ng_zero_zero_nine_bit] _ _ _ 1 (by decide) cell0"),"accepted equal-zero-port nine inversion");
 check("source.second_non_neutral",S.includes("accepted914Ten[ng_cell] q R 1 0 1 14")&&S.includes("accepted914Ten[ng_old_inverse] _ _ _ _ _ _ cell1"),"original output14 inverse");
 check("source.third_actual_bits",S.includes("accepted914Ten[ng_cell] q R 2 1 0 0")&&S.includes("show carry q 3=0 ∨ carry q 3=1 by omega"),"actual outgoing low bit explicitly split");
 check("source.growing_balances",S.includes("growing_source_balance 9 5 1 a z w")&&S.includes("growing_output_bounds 5 z 0 b w hz hw hy2 hv2"),"accepted balance and output lower bound");
 check("source.full_tail_carry",S.includes("ha hz hw hy1 hv1 hy2")&&S.includes("rw [aform] at hy2"),"reverse carry retained in balance and bound");
 check("source.positive_by_zero",S.includes("by_cases zero : columnSum d n 2=0")&&S.includes("rw [prefix_three,h0,h1,zero]"),"no room assumption introduced for positive endpoint");
 check("reuse.count",U.donors.length===12&&U.private_alias_count===5&&U.public_api_count===7,"five private accepted aliases, seven public APIs");
 const seenReferences=new Set();
 for(const d of U.donors){
  const b=files[d.reference_path];check("donor."+d.name+".whole_declaration",typeof b==="string"&&b.includes(d.declaration_body)&&utf8(d.declaration_body).length===d.declaration_bytes&&sha256(d.declaration_body)===d.declaration_sha256,"exact declaration retained inside complete supplier");
  check("donor."+d.name+".zero_credit",d.new_proof_credit===0&&d.accepted_body_copied_into_target===false&&!S.includes(d.declaration_body.trim()),"no accepted proof copied or newly credited");
  if(d.kind==="private_direct_alias")check("donor."+d.name+".alias",S.includes("accepted914Ten["+d.name+"]")&&new RegExp("^private (?:theorem|def) "+d.name+"\\b").test(d.declaration_body),"exact accepted private alias");
  else check("donor."+d.name+".public",new RegExp("^theorem "+d.name+"\\b").test(d.declaration_body)&&S.includes(d.name),"public supplier");
  if(!seenReferences.has(d.module)){
   check("reference."+d.module+".pin",utf8(b).length===d.source.bytes&&sha256(b)===d.source.sha256,"whole accepted source byte/hash");
   check("reference."+d.module+".record",eq(d.source,P.providers[d.module].source),"literal qualified provider source record");
   check("reference."+d.module+".imports",eq([...b.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]),P.providers[d.module].imports),"literal imports");
   seenReferences.add(d.module);
  }
 }
 check("alias.module_name",S.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"),"exact compiled module name");
 check("alias.namespace_name",S.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"),"exact accepted namespace");
 check("alias.official_constructor",S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"),"official private-name construction");
 check("providers.count",Object.keys(P.providers).length===124&&P.accepted_provider_count===124&&P.pending_provider_count===0,"124 qualified accepted suppliers, zero pending");
 check("providers.old_count",Object.keys(O.providers).length===124,"literal old124 inventory");
 for(const[m,r]of Object.entries(P.providers)){
  check("provider."+m+".literal",eq(r,O.providers[m]),"whole old124 source/object/import/authority record");
  check("provider."+m+".imports",eq(r.imports,P.graph[m]),"retained import graph");
  for(const k of["source","object"])check("provider."+m+"."+k,Number.isInteger(r[k].bytes)&&r[k].bytes>0&&/^[a-f0-9]{64}$/.test(r[k].sha256)&&/^[a-f0-9]{40}$/.test(r[k].git_blob),"retained identity only; no object access");
 }
 check("graph.count",Object.keys(P.graph).length===125&&P.node_count===125,"124 suppliers plus target");
 const visited=new Set(),active=new Set();
 function walk(m){if(m==="Lean"||m==="Std")return;if(visited.has(m))return;if(active.has(m))throw Error("cycle "+m);active.add(m);if(!Array.isArray(P.graph[m]))throw Error("missing "+m);for(const d of P.graph[m])walk(d);active.delete(m);visited.add(m);}
 walk(P.target.module);
 check("graph.reachable",visited.size===125,"all and only required P196 nodes");
 check("graph.target_imports",eq(P.graph[P.target.module],imports),"actual target imports");
 check("graph.roots",eq([...new Set(Object.values(P.graph).flat().filter(x=>!x.startsWith("P196.")))].sort(),["Lean","Std"]),"existing standard runtime roots");
 check("graph.order",P.topological_order.length===125&&new Set(P.topological_order).size===125&&P.topological_order.every(m=>visited.has(m)&&P.graph[m].filter(d=>visited.has(d)).every(d=>P.topological_order.indexOf(d)<P.topological_order.indexOf(m))),"closed acyclic order");
 const solve=(new Function(files["checks/original_scalar_predecessors.js"]))(),evidence=J(files["evidence/original_initial_scalar_cases.json"]);
 for(const row of evidence)check("scalar.saved."+row.head.join("_"),eq(solve(row.head),row.predecessors),"original equations, all bounded coefficient and carry values, no transition-table query");
 check("scalar.9140.empty",solve([9,14,0]).length===0,"both local incoming modes impossible");
 const initial=solve([10,4,5,9]);
 check("scalar.10459.seven_physical_cases",initial.length===7,"neutral-nine alternatives and final far bits retained");
 check("scalar.10459.live_final_bit",initial.filter(r=>eq(r.head,[9,14,9,18])).length===2,"far4 remains0 or1");
 check("scope.not_whole_10459",S.includes("both\nnongrowing [5,2,2,9/14] arms remain unresolved")&&!names.some(n=>n.includes("ten_four_five")),"no whole10459 exclusion claimed");
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const bad=[];for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,1,0,0,a,b))bad.push([x,a,b]);
 check("scalar.zero_with_low1",bad.length===0,"original incoming1/0 output0 cell has no solution");
 check("status.source_only",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.target.status==="SOURCE_ONLY_UNCOMPILED"&&S.includes("SOURCE_ONLY_UNCOMPILED"),"author/static review only");
 return {schema:"p196.direct196.9140.author-checks.v1",status:"PASS_AUTHOR_SOURCE_CHECKS_PENDING_INDEPENDENT_PEER_AND_NATIVE",author:true,independent_peer:false,passed:checks.length,failed:0,checks,mathematical_native_acceptance:false,native_actions:0,accepted_proof_replays:0,object_reads:0,restorations:0,original_transition_queries:0};
};