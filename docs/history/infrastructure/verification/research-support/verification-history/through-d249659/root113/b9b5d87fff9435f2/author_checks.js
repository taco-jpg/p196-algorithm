return function runAuthorChecks(files) {
 const {utf8,sha256}=(new Function(files["checks/hash_integrity.js"]))();
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id+": "+JSON.stringify(detail));}
 const J=JSON.parse,S=files["BTenThirteenSixFifteenRestriction.lean"],A=files["BTenThirteenSixFifteenRestriction.full3.audit.lean"];
 const P=J(files["dependency_plan.json"]),B=J(files["reference/original138_plan.json"]),O=J(files["reference/old124_plan.json"]),C=J(files["public_contracts.json"]),U=J(files["utility_attribution.json"]);
 check("hash.empty",sha256("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","functional vector");
 check("hash.abc",sha256("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","functional vector");
 for(const [label,body,pin]of[["source",S,P.target.source],["audit",A,P.target.audit],["original138",files["reference/original138_plan.json"],P.original_qualified_138_plan],["old124",files["reference/old124_plan.json"],P.old124_original_plan]]){
  check(label+".bytes",utf8(body).length===pin.bytes,pin.bytes);check(label+".sha256",sha256(body)===pin.sha256,pin.sha256);
 }
 const imports=[...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 check("source.imports",eq(imports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196BandP1EscapeRestriction"])&&eq(imports,P.target.imports),"direct accepted suppliers only");
 check("source.no_pending_target_import",!imports.some(x=>x.includes("BTenThirteenFiveNineExclusion")||x.includes("BNineFourteenZeroExclusion")),"independent of pending new targets");
 check("source.options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>S.includes(x)),"same source/audit options");
 check("source.no_admission",!/\b(?:sorry|admit|unsafe|by_contra)\b/.test(S)&&!/^axiom\b/m.test(S),"no admission, new axiom or unavailable contradiction tactic");
 check("public.names",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),C.map(t=>t.name))&&C.length===3,"three public endpoints");
 check("public.no_predicates",P.target.definition_endpoints.length===0&&!/^def\b/m.test(S),"no new predicate");
 C.forEach((t,i)=>{
  const qn="Direct196Overflow.BTenThirteenSixFifteenRestriction."+t.name,args=i===2?" t n u d ubit can head":" t n d can head";
  check(t.name+".header",S.includes(t.header+" := by"),"entire public header");
  check(t.name+".plan",P.target.theorem_endpoints[i].name===qn&&P.target.theorem_endpoints[i].raw_type===t.raw_type,"entire type in plan");
  check(t.name+".audit",A.includes("example"+t.raw_type+" :=\n  _root_."+qn+args),"entire type in audit");
  check(t.name+".source_print",S.includes("#print axioms "+qn),"source axiom print");
  check(t.name+".audit_print",A.includes("#print axioms "+qn),"audit axiom print");
  check(t.name+".no_room_clock_fourth",!/\((?:room|clock|positive|h[ntLKR])\b/.test(t.raw_type)&&!/\(.*(?:fourth|carry).*:/.test(t.raw_type),"no public width, time, fourth or carry guard");
 });
 check("audit.examples",([...A.matchAll(/^example\b/gm)]).length===3,"three complete typed examples");
 check("audit.prints",([...A.matchAll(/^#print axioms /gm)]).length===3,"three complete prints");
 check("source.selection_once_in_common_wrapper",([...S.matchAll(/actual_nongrowing_four_relation t n/g)]).length===1,"one actual canonical witness in shared source wrapper");
 check("source.no_reselection",!/\bprevious_columns\b/.test(S),"no extra fresh witness selection");
 check("source.exact_own_room",S.includes("accepted136Ten[actual_room_five_of_three] t n 10 13 (6+9*u) d can head"),"own width5 derived for both bit values");
 check("source.arbitrary_fourth",S.includes("actual_nongrowing_four_relation t n 10 13 (6+9*u) (columnSum d n 3)")&&S.includes("accepted136Ten[prefix_three_four] (columnSum d n) 10 13 (6+9*u) head"),"uses actual fourth with no restriction");
 check("source.same_canonical_map",S.includes("∃ r R, Canonical (orbit 196 (t-1)) r R ∧ R=n ∧ 5≤R")&&S.includes("(∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i)"),"one canonical predecessor and full original maps");
 check("source.six_source_ports",S.includes("wordPrefix q 3=[5,6,13+4*u]")&&S.includes("carry q 3=1 ∧ carry q (R-3)=u"),"all physical third-cell carry data used");
 check("source.first_two_original_cells",S.includes("q R 0 0 0 10")&&S.includes("q R 1 0 0 13"),"first sources5,6 and far2=1");
 check("source.third_original_cell",S.includes("q R 2 0 1 (6+9*u)")&&S.includes("q 2=13+4*u"),"source13/17 with actual far3=u");
 check("source.literal_bit_case_split",([...S.matchAll(/show u=0 ∨ u=1 by omega/g)]).length===3,"two physical-port normalizations and final public case split");
 check("source.six_same_reverse",S.includes("(folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2")&&S.includes("rw [far3] at reverse")&&S.includes("have fourthBound : q 3≤9"),"reverse actual carry, not carry label alone");
 check("source.six_old_exclusion",S.includes("_root_.Actual196BandP1EscapeRestriction.actual_five_six_thirteen_small_impossible\n    (t-1) R (q 3) r roomR (by omega) canR source4"),"old width5 and fourth<=17 derived on same r/R");
 check("source.fifteen_old_history",S.includes("_root_.Actual196BandP1EscapeRestriction.actual_five_six_seventeen_history\n      (t-1) R (q 3) r roomR canR source4"),"old full canonical history reused on same r/R");
 check("source.fourth_original_cell",S.includes("q R 3 1 1 (columnSum d n 3)")&&S.includes("rw [fourth] at low balance"),"sourcefourth18 transferred through physical fourth cell");
 check("source.final_family",S.includes("u=1 ∧ 17≤columnSum d n 3")&&S.includes("actual_ten_thirteen_six_impossible t n d can head")&&S.includes("actual_ten_thirteen_fifteen_fourth_ge_seventeen t n d can head"),"both original u branches handled");
 check("utility.count",U.donors.length===10&&U.private_alias_count===5&&U.public_api_count===5,"ten direct accepted utility references");
 const refs=new Set();
 for(const d of U.donors){
  const body=files[d.reference_path];check("donor."+d.name+".declaration",body.includes(d.declaration_body)&&utf8(d.declaration_body).length===d.declaration_bytes&&sha256(d.declaration_body)===d.declaration_sha256,"whole exact declaration retained");
  check("donor."+d.name+".zero_credit",d.new_proof_credit===0&&d.accepted_body_copied_into_target===false&&!S.includes(d.declaration_body.trim()),"no accepted proof copied or credited");
  if(d.kind==="private_direct_alias")check("donor."+d.name+".use",S.includes(d.macro+"["+d.name+"]")&&new RegExp("^private theorem "+d.name+"\\b").test(d.declaration_body),"official private alias to exact theorem");
  else check("donor."+d.name+".use",S.includes(d.name)&&new RegExp("^theorem "+d.name+"\\b").test(d.declaration_body),"public API");
  if(!refs.has(d.module)){
   check("reference."+d.module+".identity",utf8(body).length===d.source.bytes&&sha256(body)===d.source.sha256,"whole accepted source identity");
   check("reference."+d.module+".row",eq(d.source,P.providers[d.module].source),"literal provider source row");
   check("reference."+d.module+".imports",eq([...body.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),P.providers[d.module].imports),"actual complete source imports");
   refs.add(d.module);
  }
 }
 for(const [macro,module,space]of[["accepted136Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],["accepted136Escape","P196.Actual196BandP1EscapeRestriction","Actual196BandP1EscapeRestriction"]]){
  check(macro+".names",S.includes('macro "'+macro+'["')&&S.includes("let supplier := "+String.fromCharCode(96)+module)&&S.includes("let space := "+String.fromCharCode(96)+space),"exact module/namespace Name distinction");
 }
 check("alias.official",S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"),"official accepted private-name construction");
 check("providers.count",Object.keys(P.providers).length===138&&P.accepted_provider_count===138&&P.pending_provider_count===0,"138 literal accepted supplier records");
 for(const[m,r]of Object.entries(P.providers)){
  check("provider."+m+".literal",eq(r,B.providers[m]),"whole original138 qualified metadata");
  check("provider."+m+".imports",eq(r.imports,P.graph[m]),"exact retained import graph");
  for(const key of["source","object"])check("provider."+m+"."+key,Number.isInteger(r[key].bytes)&&r[key].bytes>0&&/^[a-f0-9]{64}$/.test(r[key].sha256)&&/^[a-f0-9]{40}$/.test(r[key].git_blob),"retained exact pin; no object read");
 }
 for(const[m,r]of Object.entries(O.providers))check("old124."+m+".literal",eq(r,P.providers[m]),"original historical qualification remains literal");
 check("graph.count",Object.keys(P.graph).length===139&&P.node_count===139,"138 suppliers plus target");
 const seen=new Set(),active=new Set();function visit(m){if(["Lean","Std"].includes(m))return;if(seen.has(m))return;if(active.has(m))throw Error("cycle "+m);active.add(m);if(!P.graph[m])throw Error("missing "+m);P.graph[m].forEach(visit);active.delete(m);seen.add(m);}visit(P.target.module);
 check("graph.closed_minimal",seen.size===139,"all providers reachable, no pending target imported");
 check("graph.order",P.topological_order.length===139&&new Set(P.topological_order).size===139&&P.topological_order.every(m=>seen.has(m)&&P.graph[m].filter(x=>seen.has(x)).every(x=>P.topological_order.indexOf(x)<P.topological_order.indexOf(m))),"complete acyclic topological order");
 check("graph.roots",eq([...new Set(Object.values(P.graph).flat().filter(m=>!m.startsWith("P196.")))].sort(),["Lean","Std"]),"existing Lean/Std roots only");
 const solve=(new Function(files["checks/original_scalar_predecessors.js"]))(),D=J(files["evidence/original_scalar_cases.json"]);
 for(const row of D.rows){
  check("scalar.triple."+row.current_head[2],eq(solve(row.current_head),row.first_three),"complete original local triple cases");
  for(const c of row.fourth_cases)check("scalar.fourth."+row.current_head[2]+"."+c.fourth,eq(solve([...row.current_head,c.fourth]),c.predecessors),"all original physical fourth choices");
 }
 const six=D.rows.find(r=>r.current_head[2]===6),fifteen=D.rows.find(r=>r.current_head[2]===15);
 check("scalar.six_unique_triple",eq(six.first_three,[{mode:"NG",head:[5,6,13],low:[0,0,1],far:[0,1,0]}]),"NG source5613, physical far3=0");
 check("scalar.six_fourth_bound",six.fourth_cases.flatMap(r=>r.predecessors).every(r=>r.head[3]<=9),"all local sourcefourths<=9");
 check("scalar.fifteen_unique_triple",eq(fifteen.first_three,[{mode:"NG",head:[5,6,17],low:[0,0,1],far:[0,1,1]}]),"NG source5617, physical far3=1");
 const selected=fifteen.fourth_cases.flatMap(c=>c.predecessors.filter(r=>r.head[3]===18).map(r=>({current_fourth:c.fourth,source:r})));
 check("scalar.fifteen_old_endpoint_selection",selected.length===2&&eq(selected.map(r=>r.current_fourth),[17,18]),"accepted sourcefourth18 permits exactly currentfourth17 or18 locally");
 check("scope.not_whole10459",S.includes("does not assert that every actual [10,4,5,9] is impossible"),"residual current[10,4] families remain");
 check("status.source_only",P.status==="SOURCE_ONLY_UNCOMPILED"&&S.includes("SOURCE_ONLY_UNCOMPILED"),"no native acceptance asserted");
 return {schema:"p196.direct196.10136-101315.author-checks.v1",status:"PASS_AUTHOR_SOURCE_CHECKS_PENDING_INDEPENDENT_PEER_AND_NATIVE",author:true,independent_peer:false,passed:checks.length,failed:0,checks,selected_original_equation_cases:selected,native_actions:0,accepted_proof_replays:0,object_reads:0,restorations:0,original_transition_queries:0};
};