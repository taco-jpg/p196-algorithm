return function check(F,H,solve){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=F["BFourteenOneThirteenFourthZero.lean"],A=F["BFourteenOneThirteenFourthZero.full3.audit.lean"],P=JSON.parse(F["dependency_plan.json"]),B=JSON.parse(F["reference/inherited137_plan.json"]),O=JSON.parse(F["reference/original138_plan.json"]),U=JSON.parse(F["utility_attribution.json"]),T=JSON.parse(F["public_contract.json"]),E=JSON.parse(F["evidence/original_scalar_equations.json"]);
 const imp=s=>s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
 const pin=(n,b,p)=>{ck(n+":bytes",H.utf8(b).length===p.bytes);ck(n+":sha256",H.sha256(b)===p.sha256);};
 pin("source",S,P.target.source);pin("audit",A,P.target.audit);pin("inherited137",F["reference/inherited137_plan.json"],P.inherited_provider_table);
 ck("137literalproviders",Object.keys(P.providers).length===137&&P.accepted_provider_count===137&&same(P.providers,B.providers));
 ck("old138baseline",Object.keys(O.providers).length===138);
 for(const[m,r]of Object.entries(P.providers)){
   ck("old138_whole:"+m,same(r,O.providers[m]));
   ck("provider_identity:"+m,r.module===m&&r.source.bytes>0&&/^[a-f0-9]{64}$/.test(r.source.sha256)&&/^[a-f0-9]{40}$/.test(r.source.git_blob)&&r.object.bytes>0&&/^[a-f0-9]{64}$/.test(r.object.sha256)&&/^[a-f0-9]{40}$/.test(r.object.git_blob));
   ck("provider_imports:"+m,same(P.graph[m],r.imports.filter(x=>x.startsWith("P196."))));
 }
 ck("zero_pending",P.pending_provider_count===0);
 ck("138nodes",P.node_count===138&&Object.keys(P.graph).length===138);
 ck("imports_exact",same(imp(S),P.target.imports)&&same(P.graph[P.target.module],P.target.imports.filter(x=>x.startsWith("P196."))));
 const seen=new Set(),active=new Set();let ok=true;
 function walk(m){if(active.has(m)){ok=false;return;}if(seen.has(m))return;if(!P.graph[m]){ok=false;return;}active.add(m);for(const d of P.graph[m])walk(d);active.delete(m);seen.add(m);}
 walk(P.target.module);ck("minimal_acyclic_complete",ok&&seen.size===138&&Object.keys(P.graph).every(x=>seen.has(x)));
 const pos=new Map(P.topological_order.map((m,i)=>[m,i]));ck("topological_order",pos.size===138&&P.topological_order.length===138&&Object.entries(P.graph).every(([m,ds])=>ds.every(d=>pos.get(d)<pos.get(m))));
 const roots=[...new Set([...P.target.imports,...Object.values(P.providers).flatMap(r=>r.imports)].filter(x=>!x.startsWith("P196.")))].sort();ck("Lean_Std_roots",same(roots,["Lean","Std"])&&same(roots,P.standard_runtime_roots.slice().sort()));
 let refs=0;
 for(const[m,r]of Object.entries(P.providers)){const k="reference/"+m.slice(5)+".lean";if(F[k]){refs++;pin("reference:"+m,F[k],r.source);ck("reference_imports:"+m,same(imp(F[k]),r.imports));}}
 ck("ten_complete_refs",refs===10);
 ck("no_pending1414_import",!P.target.imports.some(x=>x.endsWith("BFourteenOneFourImpossible"))&&!P.providers["P196.Direct196Overflow.BFourteenOneFourImpossible"]);
 ck("full3_public_count",(S.match(/^theorem /gm)||[]).length===3&&T.full_theorem_count===3&&P.target.full_theorem_count===3);
 ck("zero_predicates",!/^def /m.test(S)&&T.definition_count===0&&P.target.definition_endpoints.length===0);
 ck("contract_literal",same(T.theorems,P.target.theorem_endpoints)&&same(T.source,P.target.source)&&same(T.audit,P.target.audit));
 for(const e of T.theorems){
  ck("full_source:"+e.local_name,S.includes(e.header+" := by"));
  ck("full_audit:"+e.local_name,A.includes("example"+e.raw_type+" :=\n  _root_."+e.name+" "+e.callers.join(" ")));
  ck("source_print:"+e.local_name,S.includes("#print axioms "+e.local_name));
  ck("audit_print:"+e.local_name,A.includes("#print axioms _root_."+e.name));
  ck("entry_only:"+e.local_name,same(e.callers,["t","n","d","can","head"])&&!/\b(room|width|clock|age)\b/.test(e.raw_type));
 }
 ck("audit_scope",imp(A).length===1&&imp(A)[0]===P.target.module&&A.includes("SevenColumnProjection")&&(A.match(/^example/gm)||[]).length===3);
 ck("no_holes",!/\b(sorry|admit|axiom|native_decide)\b/.test(S+"\n"+A));
 ck("no_by_contra",!/\bby_contra\b/.test(S));
 ck("six_aliases",U.private_aliases.length===6);
 for(const x of U.private_aliases){
  const b=F["reference/"+x.module.slice(5)+".lean"];
  ck("alias_private_header:"+x.name,new RegExp("^private theorem "+x.name+"\\b","m").test(b));
  ck("alias_called:"+x.name,S.includes(x.macro+"["+x.name+"]"));
  ck("alias_exact_body:"+x.name,b.includes(x.whole_existing_declaration));
  ck("alias_not_copied:"+x.name,!S.includes(x.whole_existing_declaration.trim()));
 }
 const calls=[...S.matchAll(/(accepted14113(?:Ten|Five))\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]+"."+x[2]);
 ck("alias_closure",same([...new Set(calls)].sort(),U.private_aliases.map(x=>x.macro+"."+x.name).sort()));
 ck("two_official_macros",(S.match(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)||[]).length===2);
 ck("private_module_names",S.includes("\x60P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("\x60P196.Actual196TwoFourteenPZeroAOneFiveFiveThree")&&S.includes("\x60Actual196TwoFourteenPZeroAOne"));
 ck("15_public_2_foundational",U.public_apis.length===15&&U.foundational_apis.length===2&&U.accepted_helper_proof_copies===0);
 for(const x of [...U.public_apis,...U.foundational_apis]){
  const b=F["reference/"+x.module.slice(5)+".lean"];
  ck("public_exact_declaration:"+x.name,b.includes(x.whole_existing_declaration)&&new RegExp("^theorem "+x.name+"\\b","m").test(b));
  ck("public_source_call:"+x.name,new RegExp("\\b"+x.name+"\\b").test(S));
 }
 ck("explicit_width_q_normalization",S.includes("change nextWidth q R=n at next"));
 ck("own_NG_source_clock",S.includes("actual_width_four_positive (t-1) R r (by omega) canR")&&S.includes("(t-1) R r priorClock (by omega) canR q0 (by omega)"));
 ck("accepted_equal_not_reproved",S.includes("growing_equal_balance 7 a B b c")&&S.includes("accepted14113Ten[growing_five_nine_fourth_bound] C b c hb hc bc"));
 ck("nested_carry_normalization",S.includes("rw [Alow,Blow,Bform] at hvC")&&S.includes("rw [Alow,Aform] at hvB"));
 ck("reverse_port_preserved",S.includes("rw [Bform] at hyC")&&S.includes("have bc : b≤c"));
 ck("actual_selections_one_per_bound",(S.match(/ZeroGapASecondActual\.previous_columns /g)||[]).length===1&&(S.match(/:=\n    actual_nongrowing_four_relation /g)||[]).length===2);
 ck("same3107_bound_row",S.includes("actual_three_ten_seven_fourth_le_ten (t-1) R r canR source3"));
 ck("same7016_bound_row",S.includes("actual_seven_zero_sixteen_fourth_le_nine (t-1) R r canR source3"));
 ck("neutral9_kept",S.includes("have narrow : D=9 ∨ D=10")&&S.includes("have fixed : D=9 ∧ z=1")&&!S.includes("D≤8"));
 ck("source_mode_actual7016",S.includes("accepted14113Five[seven_zero_growing_impossible] 16"));
 ck("source_mode_actual14113",S.includes("forward_head_gt_ten_nongrowing q R ad (by omega)"));
 ck("unique_inverse_legal_outputs",![...S.matchAll(/nongrowing_inverse_unique (\d+)/g)].some(x=>[0,9,18].includes(Number(x[1]))));
 ck("zero_cell_exact_reuse",S.includes("accepted14113Five[nongrowing_zero_one_boundary] A1 z1 hz1 hy1 hv1"));
 ck("wrapped_fourth_ports",S.includes("v=lowDigit D 0+lowDigit D z")&&S.includes("v=lowDigit D 1+lowDigit D z"));
 for(const[key,h]of [["three_ten_seven",[3,10,7]],["seven_zero_sixteen",[7,0,16]],["fourteen_one_thirteen",[14,1,13]]]){
  ck(key+":19fourths",E.rows[key].length===19);
  for(const r of E.rows[key])ck(key+":original_scalar:"+r.fourth,same(r.rows,solve([...h,r.fourth])));
 }
 const g=E.rows.three_ten_seven.flatMap(r=>r.rows.filter(x=>x.mode==="G").map(x=>({fourth:r.fourth,...x})));
 ck("growing3107_95_profiles",g.length===95&&g.every(x=>x.fourth<=10)&&same(g,E.summary.growing3107));
 ck("NG3107_all_actual_head1_high",E.rows.three_ten_seven.every(r=>r.rows.filter(x=>x.mode==="NG").every(x=>x.head[0]===1&&x.head[1]===15)));
 const seven=E.rows.seven_zero_sixteen.flatMap(r=>r.rows.filter(x=>x.head[3]<=10).map(x=>({fourth:r.fourth,...x})));
 ck("7016_raw_modes_and_heads",E.rows.seven_zero_sixteen.every(r=>r.rows.every(x=>x.mode==="NG"&&same(x.head.slice(0,3),[3,10,7])&&same(x.low.slice(0,3),[0,1,0])&&same(x.far.slice(0,3),[1,0,1]))));
 ck("7016_retained_0_1_9",same(seven,E.summary.after_actual3107_bound)&&same(seven.map(x=>x.fourth),[0,1,9]));
 ck("7016_neutral9_source",seven.some(x=>x.head[3]===9&&x.fourth===9&&x.low[3]===0&&x.far[3]===1));
 const fourteen=E.rows.fourteen_one_thirteen.flatMap(r=>r.rows.filter(x=>x.head[3]<=9).map(x=>({fourth:r.fourth,...x})));
 ck("14113_raw_modes_and_heads",E.rows.fourteen_one_thirteen.every(r=>r.rows.every(x=>x.mode==="NG"&&same(x.head.slice(0,3),[7,0,16])&&same(x.low.slice(0,3),[0,0,1])&&same(x.far.slice(0,3),[0,1,1]))));
 ck("14113_retained_zero",same(fourteen,E.summary.after_actual7016_bound)&&fourteen.length===1&&fourteen[0].fourth===0&&fourteen[0].head[3]===9&&fourteen[0].low[3]===1&&fourteen[0].far[3]===1);
 ck("native_replay_restoration_zero",P.native_actions===0&&P.accepted_provider_replays===0&&P.accepted_provider_rebuilds===0&&P.object_reads===0&&P.restoration_actions===0);
 return {schema:"p196.14113-author-static-checks.v1",status:C.every(x=>x.pass)?"SOURCE_CHECKS_PASSED_INDEPENDENT_PEER_NATIVE_PENDING":"FINDING",independent:false,checks:C,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,counts:{providers:137,nodes:138,full_theorems:3,predicates:0,private_aliases:6,named_public_apis:15,foundational_apis:2,complete_reference_sources:10},native_actions:0,accepted_proof_replay:0,original_transition_queries:0};
};