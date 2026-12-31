return function check(F,H,solve){
const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const P=JSON.parse(F["dependency_plan.json"]),O=JSON.parse(F["reference/old138_plan.json"]),K=JSON.parse(F["public_contract.json"]),U=JSON.parse(F["utility_attribution.json"]);
const S=F["BFourteenOneFourImpossible.lean"],A=F["BFourteenOneFourImpossible.full2.audit.lean"];
function pin(n,b,p){ck(n+"_bytes",H.utf8(b).length===p.bytes);ck(n+"_sha256",H.sha256(b)===p.sha256);}
pin("source",S,P.target.source);pin("audit",A,P.target.audit);pin("old138",F["reference/old138_plan.json"],P.old138_original_plan);
ck("137accepted",Object.keys(P.providers).length===137&&P.accepted_provider_count===137);ck("zero_pending_suppliers",P.pending_provider_count===0);
ck("138nodes",Object.keys(P.graph).length===138&&P.node_count===138);
for(const[n,r]of Object.entries(P.providers)){ck("whole_old_row:"+n,same(r,O.providers[n]));ck("original_imports:"+n,same(P.graph[n],r.imports));}
ck("only_unused_Escape_removed",same(P.removed_unused_providers,["P196.Actual196BandP1EscapeRestriction"]));
const seen=new Set(),active=new Set(),order=[],std=new Set(["Lean","Std"]);
function dfs(n){if(std.has(n))return;if(active.has(n))throw new Error("cycle:"+n);if(seen.has(n))return;if(!P.graph[n])throw new Error("missing:"+n);active.add(n);for(const x of P.graph[n])dfs(x);active.delete(n);seen.add(n);order.push(n);}
dfs(P.target.module);
ck("138_reachable",seen.size===138&&Object.keys(P.graph).every(n=>seen.has(n)));
ck("topological_order_literal",same(order,P.topological_order));
ck("Lean_Std_only",same([...new Set(Object.values(P.graph).flat().filter(n=>!P.graph[n]))].sort(),["Lean","Std"]));
ck("actual_target_imports",same(S.match(/^import .+$/gm).map(s=>s.slice(7)),P.target.imports));
ck("target_graph_imports",same(P.graph[P.target.module],P.target.imports));
ck("two_public_theorems",S.match(/^theorem /gm).length===2&&K.full_theorem_assertions===2);
ck("zero_new_private_proof_copies",!/^private (?:theorem|def) /m.test(S));
ck("zero_public_predicates",!/^def /m.test(S)&&K.definition_signatures===0&&K.definition_body_assertions===0);
for(const e of K.theorem_endpoints){
 ck("source_full_type:"+e.local_name,S.includes(e.header+" := by"));
 ck("audit_full_type:"+e.local_name,A.includes("example"+e.raw_type+" :=\n  _root_."+e.name+" t n d can head"));
 ck("five_arguments:"+e.local_name,same(e.callers,["t","n","d","can","head"]));
 ck("no_public_guards:"+e.local_name,!/room|positive|[45]≤|[45] ≤|t−|t-/.test(e.raw_type));
 ck("source_axioms:"+e.local_name,S.includes("#print axioms "+e.name));
 ck("audit_axioms:"+e.local_name,A.includes("#print axioms "+e.name));
}
const refs=[
["P196.Direct196Overflow.BTenEighteenZeroNineReturn","reference/BTenEighteenZeroNineReturn.lean"],
["P196.Actual196FourteenSourceNineReturnSlice01","reference/Actual196FourteenSourceNineReturnSlice01.lean"],
["P196.Actual196TwoFourteenPZeroAOneFiveFiveThree","reference/Actual196TwoFourteenPZeroAOneFiveFiveThree.lean"]];
for(const[n,path]of refs){pin("exact_ref:"+n,F[path],P.providers[n].source);ck("actual_ref_imports:"+n,same(F[path].match(/^import .+$/gm).map(x=>x.slice(7)),P.providers[n].imports));}
ck("six_private_aliases",U.private_alias_count===6&&U.utilities.filter(x=>x.visibility==="private").length===6);
ck("four_named_public_apis",U.named_public_api_count===4&&U.utilities.filter(x=>x.visibility==="public").length===4);
for(const d of U.utilities){
 ck("whole_decl:"+d.qualified_name,F[d.reference_path].includes(d.declaration));
 ck("decl_hash:"+d.qualified_name,H.sha256(d.declaration)===d.declaration_sha256);
 ck("zero_novelty:"+d.qualified_name,d.new_proof_credit===0&&!d.proof_copied_into_candidate);
 if(d.visibility==="private")ck("private_call:"+d.name,S.includes(d.macro+"["+d.name+"]"));
}
ck("Ten_private_module",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
ck("Ten_private_namespace",S.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
ck("Old_private_module",S.includes("let supplier := `P196.Actual196TwoFourteenPZeroAOneFiveFiveThree"));
ck("Old_private_namespace",S.includes("let space := `Actual196TwoFourteenPZeroAOne"));
ck("official_private_names",S.match(/Lean.mkPrivateNameCore supplier \(space \+\+ n.getId\)/g).length===2);
ck("one_actual_selection_per_public",S.match(/accepted141Old\[three_nongrowing_actual_relation\]/g).length===2);
ck("one_room_derivation_per_public",S.match(/accepted141Ten\[actual_room_five_of_three\]/g).length===2);
ck("actual_source_clock_and_width_same",S.match(/obtain ⟨r,R,canR,width,_next,maps,zero,_raw⟩/g).length===2);
ck("typed_zero_q_normalization",S.match(/change carry q R=0 at zero/g).length===2);
ck("terminal_same315",S.includes("actual_three_ten_small_impossible\n    (t-1) R 5 r (by omega) (by decide) canR sourceHead"));
ck("terminal_same7012",S.includes("actual_seven_zero_twelve_impossible (t-1) R r canR sourceHead"));
ck("special_zero_inverse",S.match(/accepted141Ten\[ng_zero_one_zero\]/g).length===1);
ck("five_positive_non9_inverses",S.match(/accepted141Ten\[ng_old_inverse\]/g).length===5);
ck("six_actual_ng_cells",S.match(/accepted141Ten\[ng_cell\]/g).length===6);
ck("no_unavailable_by_contra",!S.includes("by_contra"));ck("no_admission",!/(?:^|\n)\s*(?:sorry|admit|axiom)\b/.test(S));
const cases=[{head:[7,0,12],src:[3,10,5],low:[0,1,0],far:[1,0,1]},{head:[14,1,4],src:[7,0,12],low:[0,0,1],far:[0,1,0]}];
for(const x of cases){const rows=solve(x.head);ck("all_raw_modes:"+x.head,same(rows,[{mode:"NG",head:x.src,low:x.low,far:x.far}]));
 ck("room5_outer:"+x.head,x.head[0]!==x.head[2]);ck("room5_middle:"+x.head,x.head[1]!==x.head[2]);}
const saved=JSON.parse(F["evidence/original_scalar_equations.json"]);
for(const x of saved)ck("saved_raw_equations:"+x.head,same(x.raw,solve(x.head)));
ck("14113_retained",saved.find(x=>same(x.head,[5,6,5,9])).raw.some(r=>same(r.head.slice(0,3),[14,1,13])));
ck("14104_retained",saved.find(x=>same(x.head,[5,6,5,14])).raw.some(r=>same(r.head.slice(0,3),[14,10,4])));
ck("2132_retained",saved.filter(x=>x.head[0]===5).every(x=>x.raw.some(r=>r.mode==="NG"&&same(r.head.slice(0,3),[2,13,2]))));
return{schema:"p196.author_source_identity_api_checks.v1",status:C.every(x=>x.pass)?"PASS_AUTHOR_SOURCE_ONLY_PENDING_INDEPENDENT_PEER_AND_NATIVE":"FAIL",checks:C,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,independent:false,native_actions:0,provider_replays:0};};