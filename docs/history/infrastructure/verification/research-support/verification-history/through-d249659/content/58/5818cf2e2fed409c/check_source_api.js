"use strict";
const checks=[];function ck(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})})}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
for(const[k,v]of Object.entries(I))if(v&&typeof v==="object"&&typeof v.body==="string"&&v.pin)ck("whole_identity:"+k,pinEq(H.pin(v.body),v.pin));
const P=JSON.parse(I.plan.body),Q=JSON.parse(I.parent_plan.body),B=JSON.parse(I.baseline124.body),C=JSON.parse(I.contract.body),A=JSON.parse(I.argument.body),M=JSON.parse(I.author_packet.body);
const target="P196.Direct196Overflow.BFifteenZeroGrowingUpperCuts",core="P196.Direct196Overflow.BFifteenZeroNineGrowingCuts",space="Direct196Overflow.BFifteenZeroGrowingUpperCuts";
const names=["actual_fifteen_zero_six_three_fifth_upper","actual_fifteen_zero_fifteen_seventeen_fifth_upper","actual_fifteen_zero_parameter_restrictions"],endpoints=names.map(n=>space+"."+n);
const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const norm=s=>s.replace(/\s+/g," ").trim();
function signature(s,n){const re=new RegExp("^theorem\\s+"+n+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing theorem "+n);const begin=m.index+m[0].length,end=s.indexOf(":=",begin);return norm(s.slice(begin,end));}
function header(s,n){const re=new RegExp("^(?:(?:private|protected)\\s+)?(?:theorem|def)\\s+"+n+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing API "+n);return s.slice(m.index,s.indexOf(":=",m.index)+2);}
ck("three_public_theorems",eq([...I.source.body.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]),names));
ck("two_private_bound_helpers",(I.source.body.match(/^private theorem /gm)||[]).length===2);
ck("no_new_definition_or_predicate",!/^(?:private\s+)?def\s/m.test(I.source.body));
ck("source_imports",eq(imports(I.source.body),["Lean",core]));
ck("full_audit_import",eq(imports(I.full_audit.body),[target]));
ck("imported_audit_import",eq(imports(I.imported_audit.body),[target]));
const examples=[...I.full_audit.body.matchAll(/^example\b/gm)].map(m=>{const b=m.index+m[0].length,e=I.full_audit.body.indexOf(":=",b);return norm(I.full_audit.body.slice(b,e));});
ck("full_three_examples",examples.length===3);
for(let i=0;i<names.length;i++){ck("full_literal_type:"+names[i],signature(I.source.body,names[i])===examples[i]);ck("full_exact_application:"+names[i],I.full_audit.body.includes("exact "+endpoints[i]));}
const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
ck("source_queries_zero",queries(I.source.body).length===0);
ck("imported_queries_literal",eq(queries(I.imported_audit.body),endpoints));
ck("full_queries_literal",eq(queries(I.full_audit.body),endpoints));
ck("contract_query_order",eq(C.ordered_queries,endpoints));
ck("contract_query_counts",eq(C.expected_query_counts,[0,0,3,3]));
ck("contract_four_stages",eq(C.ordered_stages,["compile","default_official_same_object_replay","imported_axiom_audit","full_literal_audit"]));
for(const k of ["source","plan","full_audit","imported_audit"])ck("contract_pin:"+k,pinEq(C[k],I[k].pin));
ck("contract_disabled",C.dispatch_enabled===false&&C.accepted===false&&C.source_status==="SOURCE_ONLY_UNCOMPILED");
ck("contract_resource_metadata",C.max_total_seconds===600&&C.address_space_bytes===8589934592&&C.cpu_threads===1);
ck("no_proof_escape",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(I.source.body));
ck("core_pending_identity",pinEq(P.pending_providers[core].source,I.pending_core.pin));
ck("core_pending_not_admitted",P.pending_providers[core].object===null&&P.pending_providers[core].status==="SOURCE_ONLY_UNCOMPILED");
ck("core_whole_row_promotion_literal",eq(P.pending_providers[core],Q.targets[0]));
ck("target_counts",P.targets.length===1&&P.targets[0].module===target&&P.targets[0].full_theorems===3&&P.targets[0].predicate_bodies===0);
ck("target_pending_status",P.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&P.targets[0].object===null);
ck("target_all_names",eq(P.targets[0].theorem_endpoints,endpoints)&&eq(P.targets[0].definition_endpoints,[]));
ck("target_source_identity",pinEq(P.targets[0].source,I.source.pin));
ck("target_full_identity",pinEq(P.targets[0].audit,I.full_audit.pin));
ck("target_imported_identity",pinEq(P.targets[0].imported_audit,I.imported_audit.pin));
ck("target_complete_import_header",eq(P.targets[0].imports,imports(I.source.body)));
ck("core_complete_import_header",eq(P.pending_providers[core].imports,imports(I.pending_core.body)));
const modules=Object.keys(P.providers),pending=Object.keys(P.pending_providers);
ck("exact124_provider_set",modules.length===124&&eq(modules,Object.keys(Q.providers))&&eq(modules,Object.keys(B.providers)));
for(const m of modules){ck("literal_parent_provider:"+m,eq(P.providers[m],Q.providers[m]));ck("literal_old124_provider:"+m,eq(P.providers[m],B.providers[m]));}
ck("one_pending_core",eq(pending,[core]));
ck("declared_counts",P.inherited_provider_count===124&&P.pending_provider_count===1&&P.target_count===1&&P.node_count===126&&P.reachable_node_count===126&&P.project_import_edges===194);
const rows={...P.providers,...P.pending_providers,[target]:P.targets[0]},nodes=Object.keys(P.graph),order=P.topological_order,index=new Map(order.map((m,i)=>[m,i]));
ck("graph_node_set",nodes.length===126&&eq([...nodes].sort(),Object.keys(rows).sort()));
ck("topological_node_set",order.length===126&&new Set(order).size===126&&nodes.every(m=>index.has(m)));
let edges=0;
for(const m of nodes){ck("graph_declared_imports:"+m,eq(P.graph[m],rows[m].imports));const deps=P.graph[m];ck("known_dependencies:"+m,deps.every(d=>rows[d]||P.standard_roots.includes(d)));ck("topological_predecessors:"+m,deps.filter(d=>d.startsWith("P196.")).every(d=>index.get(d)<index.get(m)));edges+=deps.filter(d=>d.startsWith("P196.")).length;}
ck("count194_project_edges",edges===194);
for(const m of Object.keys(Q.graph))ck("literal_parent_graph:"+m,eq(P.graph[m],Q.graph[m]));
const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])if(d.startsWith("P196."))walk(d);}walk(target);
ck("minimal_reachability126",seen.size===126);
ck("minimal_target_order_literal",eq(P.minimal_target_closures[target],order.filter(m=>seen.has(m))));
ck("new_project_edge_only",edges-Object.values(Q.graph).flat().filter(d=>d.startsWith("P196.")).length===1);

for(const[k,m]of [["ten_api","P196.Direct196Overflow.BTenEighteenZeroNineReturn"],["last_api","P196.Actual196TwoFourteenOuterLastRows"],["slice03_api","P196.Actual196FourteenSourceNineReturnSlice03"],["foundation_api","P196.Foundations.LychrelDigitSums"]])ck("consulted_api_row_identity:"+m,pinEq(P.providers[m].source,I[k].pin));
const tick=String.fromCharCode(96);
for(const[alias,module,ns]of [["reuseG15UpperCore",core,"Direct196Overflow.BFifteenZeroNineGrowingCuts"],["reuseG15UpperTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],["reuseG15UpperLast","P196.Actual196TwoFourteenOuterLastRows","Actual196TwoFourteenOuterAncestry"]]){
ck("private_alias:"+alias,I.source.body.includes('macro "'+alias+'[" n:ident "]"')&&I.source.body.includes("let supplier := "+tick+module+"\n  let space := "+tick+ns));
}
const coreNames=["actual_seven_ten_or_fourteen_growing","transfer_prefix","growing_seven_first","following_bounds","actual_fifteen_predecessor","nongrowing_fifteen_zero_front"];
for(const n of coreNames)ck("called_core_API:"+n,header(I.pending_core.body,n).startsWith("private theorem "+n));
for(const n of ["ng_cell","ng_old_inverse","growing_emission"])ck("called_Ten_API:"+n,header(I.ten_api.body,n).startsWith("private theorem "+n));
ck("called_Last_API",header(I.last_api.body,"growing_actual_minus_one_balance").includes("p = 1 ∧ DecimalDigits.carry q (K-i) = 0 ∧ q i = 9"));
ck("called_balance_API",header(I.slice03_api.body,"growing_actual_interior_balance").includes("(hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)"));
ck("actual_G_ownwidth5",header(I.pending_core.body,"actual_seven_ten_or_fourteen_growing").includes("Admissible K (columnSum e K) ∧ 5≤K ∧ K+1=n"));
ck("actual_NG_samewidth",header(I.pending_core.body,"actual_fifteen_predecessor").includes("Admissible K (columnSum e K) ∧ K=n"));
ck("actual_G_previous_clock",header(I.pending_core.body,"actual_seven_ten_or_fourteen_growing").includes("Canonical (orbit 196 (t-1)) e K"));
ck("actual_NG_previous_clock",header(I.pending_core.body,"actual_fifteen_predecessor").includes("Canonical (orbit 196 (t-1)) e K"));
ck("core_following_output_bound",header(I.pending_core.body,"following_bounds").includes("nextColumns q K i≤A+10"));
ck("original_physical_reverse_relation",header(I.foundation_api.body,"folded_carry_transition").includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
ck("reverse_q3_used",I.source.body.includes("have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2")&&I.source.body.includes("rw [show K-1-3=K-4 by omega,far3] at reverse3"));
ck("low4_explicit_fold",I.source.body.includes("change (q 3+carry q 3)/10=0\n    rw [q3,low3]"));
ck("inner_first_bound_on_same_row",I.source.body.includes("actual_seven_ten_two_eleven_fifth_upper (t-1) K (q 4) e\n    (by omega) canE source"));
ck("inner_second_bound_on_same_row",I.source.body.includes("actual_seven_ten_seven_eight_fifth_upper (t-1) K (q 4) e\n    (by omega) canE source"));
ck("first_fifth_cell_physical_ports",I.source.body.includes("ng_cell] q K 4 1 1 v ad\n    (by omega) zero low4 far4 out4"));
ck("second_fifth_cell_physical_ports",I.source.body.includes("ng_cell] q K 4 0 1 v ad\n    (by omega) zero low4 far4 out4"));
ck("exactly_two_old_inverse_calls",(I.source.body.match(/reuseG15UpperTen\[ng_old_inverse\]/g)||[]).length===2);
ck("first_inverse_output3",I.source.body.includes("ng_old_inverse] (q 3) 0 1 3"));
ck("second_inverse_output17",I.source.body.includes("ng_old_inverse] (q 3) 0 0 17"));
ck("two_full_fifth_relations",(I.source.body.match(/obtain ⟨bound,lowbit,farbit,lowEq,highEq,balance⟩ := cell4/g)||[]).length===2);
ck("nat_subtraction_conversion_explicit",I.source.body.includes("have amount : 7+u-5=2+u := by omega"));
ck("no_added_public_clock",names.every(n=>!/\b(?:late|clock|age|ht)\b/.test(signature(I.source.body,n))));
ck("public_room6_and_canonical",names.every(n=>signature(I.source.body,n).includes("(room : 6≤n)")&&signature(I.source.body,n).includes("Canonical (orbit 196 t) d n")));
ck("first_public_literal_bound",signature(I.source.body,names[0]).endsWith("(head : wordPrefix (columnSum d n) 5=[15,0,6,3,v]) : v≤4"));
ck("second_public_literal_bound",signature(I.source.body,names[1]).endsWith("(head : wordPrefix (columnSum d n) 5=[15,0,15,17,v]) : v≤9"));
ck("third_public_full_parameters",signature(I.source.body,names[2]).includes("(jbit : j<2) (bbit : b<2) (ubit : u<2) (cbit : c<2) (fbit : f<2)")&&signature(I.source.body,names[2]).endsWith("(j=0 → 1≤b+c) ∧ (j=1 → b=1 → c=1 → f=0)"));
ck("argument_six_disjoint_rows",A.rows_eliminated===6&&A.enumeration_actions===0);
ck("argument_exact_source",pinEq(A.source,I.source.pin)&&A.dependency.source===I.pending_core.pin.git_blob&&A.dependency.status==="SOURCE_ONLY_UNCOMPILED");
ck("author_packet_identity",pinEq(M.selected_source,I.source.pin)&&M.provider_count===124&&M.pending_provider_count===1&&M.native_actions===0);
ck("source_scope_no_execution",I.scope.native_actions===0&&I.scope.enumeration_actions===0&&I.scope.object_acquisitions===0);
return {schema:"p196-g15-zero-upper-distinct-peer-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_REVIEW_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:I.scope,source_status:"SOURCE_ONLY_UNCOMPILED",graph:{inherited:124,pending:1,target:1,nodes:126,project_edges:194},enumeration_actions:0};
