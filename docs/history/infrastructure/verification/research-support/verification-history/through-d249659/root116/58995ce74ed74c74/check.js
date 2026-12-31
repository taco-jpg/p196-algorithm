return function review(I,H,solve){
const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pc=(n,b,p)=>{ck(n+":bytes",H.utf8(b).length===p.bytes);ck(n+":sha256",H.sha256(b)===p.sha256);};
for(const[n,x]of Object.entries(I.candidate))pc(n,x.body,x.pin);
pc("baseline124",I.baseline124.body,I.baseline124.pin);pc("union127",I.original_union127.body,I.original_union127.pin);
const P=JSON.parse(I.candidate.plan.body),B=JSON.parse(I.baseline124.body),U=JSON.parse(I.original_union127.body),S=I.candidate.source.body,A=I.candidate.audit.body;
ck("127accepted",Object.keys(P.providers).length===127&&P.accepted_provider_count===127);
ck("zero_pending",P.pending_provider_count===0);
ck("128nodes",Object.keys(P.graph).length===128&&P.node_count===128);
ck("union_whole_rows",same(P.providers,U.providers));ck("baseline124count",Object.keys(B.providers).length===124);
for(const[n,r]of Object.entries(B.providers))ck("old124_whole:"+n,same(r,P.providers[n]));
for(const[n,r]of Object.entries(P.providers)){ck("module:"+n,r.module===n);ck("graph_imports:"+n,same(r.imports.filter(x=>x.startsWith("P196.")),P.graph[n]));}
const standard=new Set(["Lean","Std"]),seen=new Set(),active=new Set(),order=[];
function visit(n){if(standard.has(n))return;if(active.has(n))throw new Error("cycle");if(seen.has(n))return;if(!P.graph[n])throw new Error(n);active.add(n);for(const d of P.graph[n])visit(d);active.delete(n);seen.add(n);order.push(n);}
visit(P.target.module);
ck("all128_reachable",seen.size===128&&Object.keys(P.graph).every(n=>seen.has(n)));
ck("acyclic_order",Object.entries(P.graph).every(([n,ds])=>ds.every(d=>standard.has(d)||order.indexOf(d)<order.indexOf(n))));
ck("Lean_Std_only",same([...new Set(Object.values(P.providers).flatMap(r=>r.imports).concat(P.target.imports).filter(n=>!P.graph[n]))].sort(),["Lean","Std"]));
ck("actual_target_imports",same(S.match(/^import .+$/gm).map(x=>x.slice(7)),P.target.imports));
ck("target_graph",same(P.graph[P.target.module],P.target.imports.filter(x=>x.startsWith("P196."))));
ck("two_public_theorems",S.match(/^theorem /gm).length===2&&P.target.full_theorem_assertions===2);
ck("zero_public_definitions",!/^def /m.test(S)&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0);
for(const e of P.target.theorem_endpoints){const n=e.name.split(".").pop();
 ck("source_full_type:"+n,S.includes("theorem "+n+e.raw_type+" := by"));
 ck("audit_full_type:"+n,A.includes("example"+e.raw_type+" :=\n  "+e.name+" t n d can head"));
 ck("exact5callers:"+n,same(e.callers,["t","n","d","can","head"]));
 ck("no_public_room_clock:"+n,!/room|positive|[345]≤|[345] ≤|0<t|0 < t/.test(e.raw_type));
 ck("source_axioms:"+n,S.includes("#print axioms "+n+"\n"));ck("audit_axioms:"+n,A.includes("#print axioms "+e.name));}
for(const[n,x]of Object.entries(I.references)){pc("ref:"+n,x.body,x.pin);ck("ref_actual_imports:"+n,same(x.body.match(/^import .+$/gm).map(v=>v.slice(7)),P.providers[n].imports));}
const api=[
["P196.Direct196Overflow.BTenEighteenZeroNineReturn","private theorem actual_room_five_of_three"],
["P196.Actual196TwoFourteenOuterOneZeroFiveFamilyThreeFourThreeObstruction","private theorem actual_nongrowing_three_relation"],
["P196.Actual196FourteenSourceNineReturnSlice01","theorem nongrowing_uncons"],
["P196.Actual196FourteenSourceNineReturnSlice01","theorem overflow_uncons"],
["P196.Actual196FourteenSourceNineReturnSlice01","theorem short_forward_nongrowing"],
["P196.Actual196FourteenSourceNineReturnSlice01","theorem forward_head_gt_ten_nongrowing"],
["P196.Actual196FourteenSourceNineReturnSlice02","theorem actual_width_five_three"],
["P196.Actual196FourteenSourceNineReturnSlice02","theorem actual_three_large_impossible"],
["P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness","theorem nongrowing_inverse_unique"],
["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","theorem growing_source_balance"],
["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","theorem growing_output_bounds"],
["P196.Agent104P620Witness.PrefixInverse","theorem OverflowTail.outer_carry"]];
for(const[n,h]of api)ck("supplier_header:"+h,I.references[n].body.includes(h));
ck("Ten_private_module",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
ck("Ten_private_namespace",S.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
ck("Core_private_module",S.includes("let supplier := `P196.Actual196TwoFourteenOuterOneZeroFiveFamilyThreeFourThreeObstruction"));
ck("Core_private_namespace",S.includes("let space := `Actual196TwoFourteenOuterOneZero"));
ck("official_private_aliases",S.match(/Lean.mkPrivateNameCore supplier \(space \+\+ n.getId\)/g).length===2);
ck("old_helpers_not_copied",!S.includes("private theorem actual_room_five_of_three")&&!S.includes("private theorem actual_nongrowing_three_relation"));
ck("one_adapter_per_public",S.match(/accepted1525Core\[actual_nongrowing_three_relation\]/g).length===2);
ck("one_room_per_public",S.match(/accepted1525Ten\[actual_room_five_of_three\]/g).length===2);
ck("reverse_carry_retained",S.includes("obtain ⟨r,hr,reverse⟩ := tail.outer_carry")&&S.includes("hA hz hr hy hv reverse"));
ck("nested_carry_tail_normalized",S.includes("rw [low,form] at tail"));
ck("own_predecessor_clock",S.includes("actual_width_five_three (t-1) R r (by omega) prev"));
ck("accepted_large_applied_same_row",S.includes("actual_three_large_impossible (t-1) R r (by omega) (by omega) prev h0 (by omega)"));
ck("superseded_31510_reproof_removed",!S.includes("three_fifteen_ten_nongrowing_source")&&!S.includes("three_fifteen_ten_growing_impossible")&&!S.includes("theorem actual_three_fifteen_ten_impossible"));
ck("no_bare_by_contra",!S.includes("by_contra"));ck("no_admission",!/(?:^|\n)\s*(?:sorry|admit|axiom)\b/.test(S));
for(const[n,x]of Object.entries(I.original_three_gate_results)){pc("original_result:"+n,x.body,x.pin);const G=JSON.parse(x.body),R=P.providers[n];
 ck("result_module:"+n,G.target.module===n);ck("result_source:"+n,same(G.target.source,R.source));ck("result_object:"+n,same(G.object,R.object));
 ck("original_three_gates:"+n,G.stages.length===3&&same(G.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"]));
 ck("original_all_pass:"+n,G.status==="PASSED"&&G.stages.every(s=>s.exit_code===0&&!s.wall_timeout&&s.status==="passed"));
 ck("original_preservation:"+n,G.same_object_unchanged&&G.input_files_unchanged&&G.terminal_identity_errors.length===0);
 ck("no_four_gate_upgrade:"+n,R.authority.current_full_type_audit_imputed===false);}
const cases=[{head:[7,11,2],pred:[3,15,10],low:[0,1,1],far:[1,1,1]},{head:[15,2,5],pred:[7,11,2],low:[0,1,0],far:[1,0,0]}],scalar=[];
for(const x of cases){const rows=solve(x.head);scalar.push({head:x.head,rows});ck("all_raw_modes:"+x.head,same(rows,[{mode:"NG",head:x.pred,low:x.low,far:x.far}]));for(const v of x.head)ck("inverse_domain:"+x.head+":"+v,1<=v&&v<=17&&v!==9);}
return{schema:"p196.independent_source_api_checks.v1",status:C.every(x=>x.pass)?"PASS_SOURCE_REVIEW_PENDING_NATIVE":"FAIL",checks:C,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,scalar,independent:true,native_actions:0,accepted_provider_replays:0};};