
const checks=[];
function need(id,pass,details){checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const S=I.selected.source,F=I.selected.full,A=I.selected.imported,C=JSON.parse(I.selected.contracts),P=JSON.parse(I.selected.plan),O=JSON.parse(I.inherited_provider_plan),E=JSON.parse(I.selected.execution_contract),T=P.targets[0],M=T.module;
const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
for(const [n,s,p]of [["source",S,T.source],["full",F,T.audit],["imported",A,T.imported_audit]])need(n+"_identity",eq(H.pin(s),p));
need("source_only_status",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
need("no_native_or_provider_replay",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
need("full4_predicate0",C.theorems.length===4&&T.full_theorems===4&&C.definitions.length===0&&T.predicate_bodies===0);
need("exact_imports",eq(imports(S),T.imports)&&eq(T.imports,["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
need("no_pending_import",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
need("no_placeholder",!/(^|\W)(sorry|admit|axiom|native_decide|unsafe|by_contra)(\W|$)/m.test(S));
need("no_old_finite_certificate",!/(lookupC|FwdW3|noPalindromeFor|#eval|decide\s*\+kernel)/.test(S));
const names=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
need("public_name_order",eq(names,C.theorems.map(x=>x.name.split(".").at(-1))));
for(const[i,c]of C.theorems.entries()){
 const n=c.name.split(".").at(-1),a=S.indexOf("theorem "+n),b=S.indexOf(" := by",a);
 need("header_"+i,S.slice(a,b)===c.source_header);
 need("literal_full_type_"+i,F.includes(c.example_header+" := by"));
 need("full_argument_application_"+i,F.includes("exact _root_."+c.name+" "+c.arguments.join(" ")));
 need("full_query_"+i,F.split("#print axioms "+c.name).length===2);
 need("imported_query_"+i,A.split("#print axioms "+c.name).length===2);
 need("room_and_actual_"+i,c.source_header.includes("(room : 6≤n)")&&c.source_header.includes("Canonical (orbit 196 t) d n"));
 need("no_extra_clock_"+i,!/100|105|first.?hit|t-/.test(c.source_header));
}
need("public_argument_counts",eq(C.theorems.map(x=>x.arguments.length),[6,8,10,19]));
need("source_query_zero",!S.includes("#print axioms")&&E.source_compile_query_count===0&&E.source_print_commands.length===0);
need("four_stage_query_contract",eq(E.expected_axiom_queries,[0,0,4,4])&&E.activation===false&&eq(E.source,H.pin(S)));
for(const[m,r]of Object.entries(P.providers)){
 need("literal_provider_"+m,eq(r,O.providers[m]));
 need("provider_graph_"+m,eq(P.graph[m],r.imports));
 need("original_identity_and_authority_"+m,!!r.source.git_blob&&!!r.object.git_blob&&!!r.authority);
}
const seen=new Set(),active=new Set(),top=[];
function visit(m){if(P.standard_roots.includes(m)||seen.has(m))return;if(active.has(m)||!P.graph[m])throw Error("graph "+m);active.add(m);for(const x of P.graph[m])visit(x);active.delete(m);seen.add(m);top.push(m);}
visit(M);const edges=Object.values(P.graph).reduce((n,a)=>n+a.filter(x=>!P.standard_roots.includes(x)).length,0);
need("124_accepted_125_nodes",Object.keys(P.providers).length===124&&seen.size===125&&Object.keys(P.graph).length===125&&P.node_count===125);
need("193_project_edges",edges===193&&P.project_import_edges===193);
need("minimal_topological_closure",eq(top,P.topological_order)&&eq(top,P.minimal_target_closures[M]));
for(const[m,s]of Object.entries(I.consulted_provider_sources)){
 const p=H.pin(s),r=P.providers[m];need("supplier_identity_"+m,p.bytes===r.source.bytes&&p.sha256===r.source.sha256&&p.git_blob===r.source.git_blob);
 need("supplier_full_imports_"+m,eq(imports(s),r.imports));
}
const api=JSON.parse(I.consulted_api_bodies);
need("21_whole_API_bodies",api.apis.length===21);
for(const a of api.apis){need("one_defining_body_"+a.name,a.matches.length===1);for(const m of a.matches){const s=I.consulted_provider_sources[m.module];need("exact_API_slice_"+a.name,s.slice(m.offset,m.offset+m.body.trimEnd().length)===m.body.trimEnd());need("API_in_closure_"+a.name,seen.has(m.module));}}

for(const[id,fragment]of [
["neutral9_fork","((q 1=9 ∧ carry q (K-3)=1) ∨"],
["neutral14_fork","(q 1=14 ∧ carry q (K-3)=0))"],
["actual_neutral_exclusion","actual_seven_nine_seventeen_impossible (t-1) K e"],
["actual_width_clock","actual_width_five_three (t-1) K e"],
["accepted_head15_mode","forward_head_gt_ten_nongrowing q K ad"],
["accepted_minus_one_balance","reuseG15Last[growing_actual_minus_one_balance]"],
["correct_private_namespace","let space := `Actual196TwoFourteenOuterAncestry"],
["reflected_third","show K-1-2=K-3 by omega"],
["reflected_fourth","show K-1-3=K-4 by omega"],
["first_upper","show K-1+1=K by omega"],
["second_upper","show K-2+1=K-1 by omega"],
["third_upper","show K-3+1=K-2 by omega"]])need(id,S.includes(fragment));
need("four_actual_predecessor_calls",S.split("ZeroGapASecondActual.previous_columns").length===5);
for(const x of ["(p=0 → j=1 → 1≤b+c)","(p=1 → b+c≤1)","(p=0 → j=0 → b≠c → f=1)"])need("cut_"+x,C.theorems[3].source_header.includes(x));
const R=JSON.parse(I.targeted_new_equations.executed_result);
need("new_equations_qualified",R.status==="ACTUAL_BOUNDED_JAVASCRIPT_LOCAL_EQUATIONS_SOURCE_ONLY");
need("48_five_prefixes",R.cuts.length===48);
need("12_selected_prefixes",R.proposed_count===12&&R.cuts.filter(x=>x.proposed_cut).length===12&&R.violating.length===0);
function validNG(head,r){let lo=0,hi=0;for(let i=0;i<head.length;i++){const x=r.q[i],z=r.far[i+1],a=r.low[i+1];if(x<0||x>18||!Number.isInteger(x)||z<0||z>1||a<0||a>1||r.low[i]!==lo||r.far[i]!==hi||a!==Math.floor((x+lo)/10)||hi!==Math.floor((x+z)/10)||(x+lo)%10+(x+z)%10!==head[i])return false;lo=a;hi=z;}return true;}
function validG(head,r){if(r.low[0]!==0||r.far[0]!==1||1+r.q[0]%10!==head[0]||Math.floor((r.q[0]+r.far[1])/10)!==1)return false;for(let i=0;i<head.length;i++){const x=r.q[i],lo=r.low[i],hi=r.far[i],a=r.low[i+1],z=r.far[i+1];if(x<0||x>18||a!==Math.floor((x+lo)/10)||hi!==Math.floor((x+z)/10)||a<0||a>1||z<0||z>1)return false;if(i>0&&(x+lo)%10+(r.q[i-1]+hi)%10!==head[i])return false;}return true;}
for(const[i,r]of R.local.entries()){need("probe_ng_"+i,r.ng.every(x=>validNG(r.head,x)));need("probe_g_"+i,r.g.every(x=>validG(r.head,x)));}
need("3918_saved_exact_source",eq(R.local[0].ng.map(x=>x.q),[[1,14,18]])&&R.local[0].g.length===0);
need("7917_saved_both_sources",eq(R.local[1].ng.map(x=>x.q),[[3,9,18],[3,14,18]])&&R.local[1].g.length===0);
need("71071_saved_g_empty",R.local[2].g.length===0);
for(const[i,b]of R.bounds.entries()){
 need("all_bound_profiles_"+i,b.profiles.every(x=>validG([...b.head,x.fifth],x)));
 need("38_bound_profiles_"+i,b.count===38&&b.profiles.length===38);
 need("bound_range_"+i,b.minimum===Math.min(...b.profiles.map(x=>x.fifth))&&b.maximum===Math.max(...b.profiles.map(x=>x.fifth)));
}
need("saved_three_ranges",eq(R.bounds.map(x=>[x.minimum,x.maximum]),[[8,18],[4,14],[6,16]]));
for(const[i,r]of R.cuts.entries()){
 need("first_NG_original_equations_"+i,r.pred.every(x=>validNG(r.head,x)));
 const expected=(r.p===0&&r.j===1&&r.b===0&&r.c===0)||(r.p===1&&r.b===1&&r.c===1)||(r.p===0&&r.j===0&&r.b!==r.c&&r.f===0);
 need("precise_parameter_cut_"+i,r.proposed_cut===expected&&(!expected||r.next_count===0));
}
need("other_ten_local_empty_not_promoted",R.cuts.filter(x=>!x.proposed_cut&&x.next_count===0).length===10&&I.qualifications.some(x=>x.includes("other ten")));
const L=JSON.parse(I.existing_table_lookups.executed_result);need("seven_lookup_paths_only",L.rows.length===7&&L.status==="ACTUAL_JAVASCRIPT_DATA_LOOKUP_KERNEL_NOT_RUN");
need("lookup_not_proof_dependency",!S.includes("lookupC")&&!S.includes("late_prefix_mem"));
const W=I.original_same_w_source;
need("exact_original_W",H.pin(W).git_blob==="965684e957d3cd1529390644f1225b09afaf0992");
need("SAME_W_room",W.includes("9≤R"));
need("SAME_W_canonical",W.includes("Canonical (orbit 196 (t-2)) z R"));
need("SAME_W_head",W.includes("wordPrefix (columnSum z R) 5=[15,9*p,6+9*j,3+5*b+9*c,7+u-5*b+9*f]"));
need("SAME_W_bits",["p<2","j<2","c<2","f<2","h<2","p≤j"].every(x=>W.includes(x)));
const failed=checks.filter(x=>!x.pass);
return{schema:"p196-g15-actual-cuts-author-check-result.v1",status:failed.length?"FAIL_SOURCE_CHECK":"PASS_SOURCE_CHECK_ONLY_UNCOMPILED",passed:checks.length-failed.length,failed:failed.length,checks,selected:{source:H.pin(S),full:H.pin(F),imported:H.pin(A),plan:H.pin(I.selected.plan)},new_local_parameter_rows:48,new_formalized_parameter_rows:12,new_formalized_port_profiles:24,remaining_local_empty_rows_not_promoted:10,full_theorems:4,predicates:0,provider_count:124,node_count:125,edge_count:193,gate_query_counts:[0,0,4,4],native_actions:0,kernel_actions:0,accepted_provider_replays:0,qualification:"Executed JavaScript source, identity, API, graph and saved-new-equation checks only. No Lean elaboration, kernel acceptance, accepted certificate replay or actual-occurrence inference."};
