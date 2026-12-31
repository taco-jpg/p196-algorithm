const checks=[];
const need=(id,pass,details)=>checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const S=I.selected.source,F=I.selected.full,A=I.selected.imported;
const C=JSON.parse(I.selected.contracts),P=JSON.parse(I.selected.plan),O=JSON.parse(I.parent.plan);
const E=I.expected,T=P.targets[0],API=JSON.parse(I.selected.consulted_apis);
const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
const prints=s=>[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
function decl(src,name){const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(src);if(!m)return null;const rest=src.slice(m.index);const end=/\n(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|end|macro)\b|\n#print\b/.exec(rest);return end?rest.slice(0,end.index):rest;}
function binderNames(header){let level=0,start=0;const out=[];for(let j=0;j<header.length;j++){if(header[j]==="("){if(!level)start=j+1;level++;}else if(header[j]===")"){level--;if(!level){const g=header.slice(start,j),colon=g.indexOf(":");if(colon>0)out.push(...g.slice(0,colon).trim().split(/\s+/));}}}return out;}
for(const[k,b,p]of [["source",S,E.source],["full",F,E.full],["imported",A,E.imported],["plan",I.selected.plan,E.plan]])need(k+"_exact",eq(H.pin(b),p));
need("immutable_c72_source",H.pin(I.parent.source).git_blob===E.parent_source_git);
need("immutable_c72_plan",H.pin(I.parent.plan).git_blob===E.parent_plan_git);
need("parent_full_imported_pins",eq(H.pin(I.parent.full),O.targets[0].audit)&&eq(H.pin(I.parent.imported),O.targets[0].imported_audit));
need("source_only",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
need("zero_native_and_objects",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
need("exact_two_imports",eq(imports(S),["Lean",O.targets[0].module])&&eq(T.imports,imports(S)));
need("module_join",T.module===E.module&&C.module===E.module);
need("target_pins",eq(T.source,E.source)&&eq(T.audit,E.full)&&eq(T.imported_audit,E.imported));
need("source_no_placeholders",!/(^|\W)(sorry|admit|axiom|unsafe|native_decide|by_contra)(\W|$)/m.test(S));
need("no_new_kernel_or_table_computation",!/(#eval|decide\s*\+kernel|lookupC|FwdW3)/.test(S));
const names=["actual_fifteen_nine_fifteen_twelve_high_impossible","actual_fifteen_nine_fifteen_eight_high_impossible","actual_fifteen_nine_fifteen_cross_upper_zero"];
const endpoints=names.map(n=>E.namespace+"."+n);
need("exact_three_public_theorems",eq([...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),names));
need("no_public_predicate",!/^def /m.test(S)&&T.predicate_bodies===0&&C.predicate_bodies===0);
need("endpoint_joins",eq(T.theorem_endpoints,endpoints)&&eq(C.declarations.map(x=>x.endpoint),endpoints)&&T.full_theorems===3);
const fixedHeaders=[
"\n    (t n v : Nat) (d : Nat → Nat) (room : 6≤n)\n    (fifth : v=16 ∨ v=17)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 5=[15,9,15,12,v]) : False",
"\n    (t n v : Nat) (d : Nat → Nat) (room : 6≤n)\n    (fifth : v=11 ∨ v=12)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 5=[15,9,15,8,v]) : False",
"\n    (t n b u c f : Nat) (d : Nat → Nat) (room : 6≤n)\n    (bbit : b<2) (ubit : u<2) (cbit : c<2) (fbit : f<2)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 5=\n      [15,9,15,3+5*b+9*c,7+u-5*b+9*f]) :\n    b≠c → f=0"
];
for(let i=0;i<names.length;i++){
 const d=decl(S,names[i]),h=d.slice(("theorem "+names[i]).length,d.indexOf(" := by"));
 need("manual_full_type_"+i,h===fixedHeaders[i]&&C.declarations[i].literal_type===fixedHeaders[i]);
 const args=i<2?["t","n","v","d","room","fifth","can","head"]:["t","n","b","u","c","f","d","room","bbit","ubit","cbit","fbit","can","head"];
 need("complete_public_arguments_"+i,eq(binderNames(h),args)&&args.length===E.public_argument_counts[i]);
 need("literal_full_audit_"+i,F.includes("example"+fixedHeaders[i]+" := by\n  exact _root_."+endpoints[i]+" "+args.join(" ")));
 if(i<2){
 need("same_actual_NG_predecessor_"+i,d.includes("reuseG15ResidualCore[actual_fifteen_predecessor] t n d room can first"));
 need("same_predecessor_map_"+i,d.includes("q (columnSum d n) K n 5")&&d.includes("(by omega) maps head"));
 need("both_neutral_branches_"+i,d.includes("rcases choices with ⟨q1,far3⟩ | ⟨q1,far3⟩"));
 need("first_branch_actual_exclusion_"+i,d.includes("(t-1) K e (by omega) canE source")&&d.includes("reuseG15ResidualCore[actual_seven_nine_seventeen_impossible]"));
 need("selected_fourth_cell_"+i,d.includes("q K 3 1 0 "+(i===0?"12":"8")+" ad"));
 need("selected_fifth_cell_"+i,d.includes("q K 4 0 1 v ad"));
 need("same_actual_upper_call_"+i,d.includes("(t-1) K "+(i===0?"5":"3")+" (q 4) e (by omega) "+(i===0?"(Or.inr rfl)":"(Or.inl rfl)")+" canE source"));
 }
}
need("exact_scope_heads",eq(C.scope.heads,E.heads)&&C.scope.own_width_lower_bound===6&&!C.scope.public_extra_time_premise);
need("first_remaining_fifth18",S.includes("have q4 : q 4=18 := by\n      rcases fifth with hv | hv <;> omega"));
need("second_remaining_fifth_at_least15",S.includes("have large : 15≤q 4 := by\n      rcases fifth with hv | hv <;> omega"));
for(const[n,b]of [["source",S],["full",F],["imported",A]])need(n+"_ordered_queries",eq(prints(b).map(q=>q.includes(".")?q:E.namespace+"."+q),endpoints));
need("unqualified_source_queries_in_exact_namespace",S.includes("namespace "+E.namespace+"\n")&&S.trimEnd().endsWith("end "+E.namespace));
need("audit_imports",eq(imports(F),[E.module])&&eq(imports(A),[E.module]));
need("audit_three_full_examples",(F.match(/^example\b/gm)||[]).length===3);
need("exact_query_contract",eq(C.stage_query_counts,E.gate_query_counts)&&eq(E.gate_query_counts,[3,0,3,3]));
need("parent_compile_zero_queries",prints(I.parent.source).length===0);
const helper=decl(S,"actual_seven_fourteen_seventeen_small_fourth_upper");
for(const[id,fragment]of [
 ["private_exact_w_guard","(fourth : w=3 ∨ w=5)"],
 ["private_expected_bound",": v≤w+11 := by"],
 ["same_actual_G_source","t n d room can first (Or.inr second)"],
 ["accepted_second_balance","growing_actual_interior_balance q K 1 7 7 1 ad"],
 ["third_emission","17=(q 2+a)%10+(7+9*a+b)%10"],
 ["third_reverse","b=(q 2+c)/10"],
 ["all_three_reflected_bits","a=0 ∧ b=1 ∧ q 2=9 ∧ c=1"],
 ["third_low_zero","have low3 : carry q 3=0"],
 ["third_far_one","have far3 : carry q (K-3)=1"],
 ["fourth_emission","w=(q 3+carry q 3)%10+(q 2+carry q (K-3))%10"],
 ["fourth_reverse_index","show K-1-3=K-4 by omega"],
 ["fourth_source","have q3 : q 3=w+10"],
 ["fourth_low_one","have low4 : carry q 4=1"],
 ["upper_reflected_index","show K-4+1=K-3 by omega"],
 ["existing_output_bound_reuse","reuseG15ResidualCore[following_bounds] q K 4 (w+1) 1 ad"],
 ["same_fifth_output","rw [out4] at bounds"]
])need(id,helper.includes(fragment));
need("no_unjustified_far4_assignment",!helper.includes("carry q (K-4)=0")&&!helper.includes("carry q (K-4)=1"));
need("room5_inherited_for_G_source",I.parent.source.includes("Admissible K (columnSum e K) ∧ 5≤K ∧ K+1=n"));
need("exact_core_macro_module",S.includes("let supplier := `P196.Direct196Overflow.BFifteenZeroNineGrowingCuts"));
need("exact_core_macro_namespace",S.includes("let space := `Direct196Overflow.BFifteenZeroNineGrowingCuts"));
need("exact_Ten_macro_module",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
need("exact_Ten_macro_namespace",S.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
const actualCoreNames=[...new Set([...S.matchAll(/reuseG15ResidualCore\[([A-Za-z0-9_]+)\]/g)].map(m=>m[1]))];
need("seven_complete_core_APIs",eq(actualCoreNames,API.pending_parent.complete_declarations.map(d=>d.name))&&actualCoreNames.length===7);
for(const d of API.pending_parent.complete_declarations){
 need("core_API_whole_"+d.name,decl(I.parent.source,d.name)===d.body);
 need("core_API_namespace_"+d.name,d.module===O.targets[0].module&&d.namespace==="Direct196Overflow.BFifteenZeroNineGrowingCuts"&&d.private===true);
}
for(const[m,b]of Object.entries(I.accepted_source_bodies)){
 need("accepted_source_exact_"+m,eq(H.pin(b),((({bytes,sha256,git_blob})=>({bytes,sha256,git_blob}))(O.providers[m].source))));
 need("accepted_source_imports_"+m,eq(imports(b),O.providers[m].imports));
}
for(const d of API.accepted_suppliers){
 need("accepted_API_unique_"+d.name,d.matches.length===1);
 for(const m of d.matches)need("accepted_API_whole_"+d.name,I.accepted_source_bodies[m.module].slice(m.offset,m.offset+m.body.length)===m.body);
}
need("existing_following_bound",decl(I.parent.source,"following_bounds").includes("Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds"));
need("124_literal_provider_count",Object.keys(P.providers).length===124&&Object.keys(O.providers).length===124);
for(const[m,r]of Object.entries(P.providers))need("whole_provider_row_"+m,eq(r,O.providers[m]));
need("sole_pending_c72",eq(Object.keys(P.pending_providers),[O.targets[0].module]));
need("whole_pending_record_literal",eq(P.pending_providers[O.targets[0].module],O.targets[0]));
need("pending_object_not_invented",P.pending_providers[O.targets[0].module].object===null&&P.pending_providers[O.targets[0].module].status==="SOURCE_ONLY_UNCOMPILED");
const graph=P.graph,roots=P.standard_roots;
for(const[m,imps]of Object.entries(O.graph))need("inherited_graph_node_"+m,eq(graph[m],imps));
need("new_graph_edge",eq(graph[E.module],["Lean",O.targets[0].module]));
let reachable=new Set(),active=new Set(),cycle=false;
function visit(m){if(roots.includes(m))return;if(active.has(m)){cycle=true;return;}if(reachable.has(m))return;active.add(m);need("graph_node_exists_"+m,Object.hasOwn(graph,m));for(const p of graph[m]||[])visit(p);active.delete(m);reachable.add(m);}
visit(E.module);
need("acyclic",!cycle);
need("exact_reachable126",reachable.size===126&&Object.keys(graph).length===126&&P.node_count===126&&P.reachable_node_count===126);
need("exact_project_edges194",Object.values(graph).flat().filter(m=>!roots.includes(m)).length===194&&P.project_import_edges===194);
need("literal_topological_prefix",eq(P.topological_order.slice(0,-1),O.topological_order)&&P.topological_order.at(-1)===E.module);
const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
need("topological_order",Object.entries(graph).every(([m,deps])=>deps.every(d=>roots.includes(d)||pos[d]<pos[m])));
need("minimal_closure",eq(P.minimal_target_closures[E.module],P.topological_order)&&P.topological_order.every(m=>reachable.has(m)));
const oldTen=JSON.parse(I.original_residual_ten),four=JSON.parse(I.selected_four_evidence);
need("four_selection_original_pin",eq(H.pin(I.original_residual_ten),four.original_ten));
need("literal_four_selection",eq(four.rows,oldTen.rows.filter(r=>r.p===1)));
need("exact_assigned_heads",eq(four.rows.map(r=>r.head),E.heads));
need("no_new_enumeration",four.enumerations_performed===0&&E.no_new_enumeration===true);
need("saved_only_local_empty",four.rows.every(r=>r.next_count===0&&!r.proposed_cut));
need("saved_neutral_alternatives",four.rows.every(r=>r.pred.length===2&&r.pred[0].q[1]===9&&r.pred[1].q[1]===14));
need("saved_selected_actual_shapes",eq(four.rows.map(r=>r.selected[0].q),[[7,14,17,5,18],[7,14,17,5,18],[7,14,17,3,15],[7,14,17,3,16]]));
need("p0_root_lane_untouched",!S.includes("[15,0,")&&four.rows.every(r=>r.p===1));
need("author_not_independent",I.qualifications.includes("The author is not an independent peer."));
const parameter=decl(S,"actual_fifteen_nine_fifteen_cross_upper_zero");
need("parameter_no_new_predecessor",!parameter.includes("reuseG15ResidualCore[")&&!parameter.includes("previous_columns"));
need("parameter_same_row_first_case",parameter.includes("actual_fifteen_nine_fifteen_twelve_high_impossible\n        t n (7+u-5*b+9*f) d room (by omega) can image"));
need("parameter_same_row_second_case",parameter.includes("actual_fifteen_nine_fifteen_eight_high_impossible\n        t n (7+u-5*b+9*f) d room (by omega) can image"));
need("parameter_retains_both_u_bits",parameter.includes("(ubit : u<2)")&&!parameter.includes("u=0")&&!parameter.includes("u=1"));
need("parameter_cross_only",parameter.includes("b≠c → f=0")&&parameter.includes("have fone : f=1 := by omega"));
const failed=checks.filter(c=>!c.pass);
return {schema:"p196-g15-nine-residual-author-check-result-v1",status:failed.length?"FAIL_SOURCE_CHECK":"PASS_SOURCE_CHECK_ONLY_UNCOMPILED",passed:checks.length-failed.length,failed:failed.length,checks,selected:E,full_theorems:3,predicates:0,provider_count:124,pending_count:1,node_count:126,project_edge_count:194,gate_query_counts:[3,0,3,3],new_inverse_enumerations:0,native_actions:0,kernel_actions:0,accepted_provider_replays:0,qualification:"Executed JavaScript identity, literal type/audit, API, source-dependency and saved-record-selection checks only. The Lean proof is uncompiled; these checks do not establish kernel acceptance."};
