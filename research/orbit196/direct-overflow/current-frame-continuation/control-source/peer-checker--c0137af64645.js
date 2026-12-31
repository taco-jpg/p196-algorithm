function(I,H){
const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),ws=s=>s.replace(/\s+/g," ").trim();
const clean=s=>ws(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""));
const F=I.files,J=k=>JSON.parse(F[k].body),S=F.Source.body,A=F.Full.body,M=F.Imported.body,P=J("Plan"),T=P.targets[0],D=J("Data"),Old=J("OldPlan"),U=J("AuthorInputs"),Raw=J("Raw"),ns="Direct196Overflow.COneAOneLiveParentPhysical",mod="P196."+ns;
for(const[k,v]of Object.entries(F))check("whole_selected_pin:"+k,eq(H.pin(v.body),v.pin));
check("literal_source_full_imported_binding",eq(T.source,F.Source.pin)&&eq(T.audit,F.Full.pin)&&eq(T.imported_audit,F.Imported.pin));
check("author_input_selected_bodies",U.source===S&&U.full===A&&U.imported===M&&eq(U.plan,P)&&U.old_source===F.OldSource.body&&eq(U.old_plan,Old)&&eq(U.data,D)&&eq(U.raw,Raw));
check("single_target_uncompiled",P.targets.length===1&&T.module===mod&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&P.status==="SOURCE_ONLY_UNCOMPILED");
check("zero_pending",P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0);
check("exact_three_original_provider_rows",eq(P.providers,Old.providers)&&eq(P.providers,U.originals)&&P.provider_count===3);
check("old_closed_peer_reused",P.parents.original_physical_peer==="dc7be93fa2a193acaf1537a25dc9547ee807acbe"&&P.parents.original_physical_packet==="7470cee6bec7e01034e08065f5630b4fe2080bc3");
const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
check("single_original_import",eq(imports(S),["P196.Agent104P620Witness.ActualPrefix"])&&eq(T.imports,imports(S)));
check("audit_imports_literal",eq(imports(A),[mod])&&eq(imports(M),[mod]));
const oldmod=Old.targets[0].module;
check("graph_exact_namespace_delta",eq(P.graph,Object.fromEntries(Object.entries(Old.graph).map(([k,v])=>[k===oldmod?mod:k,v]))));
check("topological_order_exact_delta",eq(P.topological_order,Old.topological_order.map(k=>k===oldmod?mod:k)));
check("four_reachable_nodes_three_edges",P.node_count===4&&P.reachable_node_count===4&&Object.keys(P.graph).length===4&&P.project_import_edges===3&&Object.values(P.graph).reduce((n,a)=>n+a.filter(k=>P.graph[k]).length,0)===3);
const defs=T.contracts.filter(c=>c.kind==="definition"),thms=T.contracts.filter(c=>c.kind==="theorem"),oldcs=Old.targets[0].contracts;
check("six_definitions_two_theorems",defs.length===6&&thms.length===2&&T.full_theorem_count===2&&T.predicate_bodies===6&&T.full_literal_declarations===8);
check("eight_literal_full_examples",(A.match(/^example\b/gm)||[]).length===8);
for(const c of defs){
 const short=c.name.split(".").at(-1),binder=c.header.slice(0,c.header.lastIndexOf(":")).trim();
 check("definition_source:"+short,ws(S).includes(ws("def "+short+" "+c.header+" := "+c.body)));
 check("definition_full_inverse:"+short,ws(A).includes(ws("example "+binder+" : "+c.name+" "+c.arguments+" = "+c.body+" := rfl")));
}
for(const c of thms){
 const short=c.name.split(".").at(-1);
 check("public_type_source:"+short,ws(S).includes(ws("theorem "+short+" "+c.header+" := by")));
 check("public_type_full:"+short,ws(A).includes(ws("example "+c.header+" := "+c.name+" "+c.arguments)));
 check("no_actual_orbit_premise_or_assertion:"+short,!/Canonical|orbit196|Lychrel196\.orbit/.test(c.header));
}
check("contracts_exact_selected_input",eq(T.contracts,U.contracts));
const qs=T.query_names;check("contract_query_order",eq(qs,T.contracts.map(c=>c.name)));
check("source_axiom_queries",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>ns+"."+x[1]),qs));
check("full_axiom_queries",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),qs));
check("imported_check_queries",eq([...M.matchAll(/^#check (.+)$/gm)].map(x=>x[1]),qs));
check("imported_axiom_queries",eq([...M.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),qs));
check("ordered_native_events",eq(P.ordered_native_events,[8,0,16,8])&&qs.length===8);
check("no_holes_unsafe_native_or_custom_axioms",!/\b(sorry|admit|native_decide|unsafe|axiom|by_contra)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
let inverse=S.replaceAll(ns,"Direct196Overflow.COneAOnePhysicalCompletions").replace(defs[0].body,oldcs[0].body)
 .replace(/^    wordPrefix \(gRow variant\) 7=\[10,15,1,16,16,7,11\] ∧\n/gm,"")
 .replace(/^      wordPrefix \(gRow v\) 7=\[10,15,1,16,16,7,11\] ∧\n/gm,"")
 .replaceAll("gHead,rHead,pHead,cHead,rLow,rFar,pLow,pFar,eighth","rHead,pHead,cHead,rLow,rFar,pLow,pFar,eighth")
 .replace("rRow ⟨4,by decide⟩ 9=2","rRow ⟨4,by decide⟩ 9=1");
check("entire_operative_source_inverse_to_closed43e",clean(inverse)===clean(F.OldSource.body));
check("added_G_head_only_public_extension",ws(thms[0].header.replace("wordPrefix (gRow variant) 7=[10,15,1,16,16,7,11] ∧",""))===ws(oldcs.find(c=>c.name.endsWith(".physical_completions")).header));
check("only_exit_value_changed",ws(thms[1].header.replace("9=2","9=1"))===ws(oldcs.find(c=>c.name.endsWith(".nine_pair_can_exit")).header));
check("new_G_head_in_both_finite_types",(S.match(/wordPrefix \(gRow (?:variant|v)\) 7=\[10,15,1,16,16,7,11\] ∧/g)||[]).length===3);
check("new_G_head_witness_passed_through",(S.match(/gHead,rHead,pHead,cHead,rLow,rFar,pLow,pFar,eighth/g)||[]).length===2);
check("ordinary_kernel_obligations",(S.match(/decide \+kernel/g)||[]).length===2&&S.includes("have checked : ∀ v : Fin 5,")&&S.includes("exact checked variant"));
check("original_admissibility_propagation_unchanged",(S.match(/have ad[RPC] := admissible_next/g)||[]).length===3&&S.includes("· intro i hi center\n      omega"));
const grow=defs[0].body.match(/\[[0-9,]+\]/g).map(JSON.parse);check("five_supplied_literal_rows",grow.length===5&&D.results.length===5);
check("same_live_parent_literal",eq(D.source_parent,[10,15,1,16,16,7,11])&&D.source_raw_index===45&&D.source_cache_index===14398);
check("raw_slice_exact_selected_source",eq(U.raw,Raw)&&P.parents.saved_raw_slice===F.Raw.pin.git_blob&&D.original_raw_slice===F.Raw.pin.git_blob);
check("raw45_membership_only",eq(Raw.row.word,[1,7,7,8,14,14,9])&&eq(Raw.row.all[45],D.source_parent)&&Raw.row.edges.some(w=>eq(w,D.source_parent)));
check("old_source_data_kept",eq(D.old_physical_source,F.OldSource.pin)&&eq(D.source,F.Source.pin)&&eq(P.parents.selected_live_data,F.Data.pin));
check("original_probe_pinned_without_reexecution",D.original_completed_probe.git_blob==="8ea6cddaca9d0bcbd41bd6a2076c049c0acdbf3a");
check("mask_slice_exact_locator",eq(U.live_mask.pair_checkpoint,F.PairMask.pin)&&eq(P.parents.joint_pair_round16,F.PairMask.pin));
const mask=U.live_mask;check("mask_status_qualification",J("PairMask").status==="COMPUTATIONAL_NECESSARY_ONLY"&&J("PairMask").through_round===16&&mask.pair_round===16&&mask.index===14398&&mask.plain_live===true&&mask.eighth_mask===524287);
function step(q){const n=q.length,c=[0],d=[];for(let k=0;k<n;k++){const u=q[k]+c[k];d.push(u%10);c.push(Math.floor(u/10));}if(c[n]!==0)d.push(c[n]);return{q:d.map((x,k)=>x+d[d.length-1-k]),c,width:d.length};}
for(let v=0;v<5;v++){
 const g=grow[v],d=D.results[v],r=step(g),p=step(r.q),cur=step(p.q);
 check("literal_G_and_fixed_width:"+v,eq(g,d.G)&&g.length===28&&d.K===28);
 check("G_admissible_literal:"+v,g[0]>0&&g.every((x,k)=>x<=18&&x===g[27-k]));
 check("same_G_head_and_raw_index:"+v,eq(g.slice(0,7),D.source_parent)&&d.raw_index===45&&d.parent_cache_index===14398);
 check("three_maps_full_rows:"+v,eq(r.q,d.R)&&eq(p.q,d.P)&&eq(cur.q,d.C));
 check("three_widths:"+v,r.width===29&&p.width===29&&cur.width===29);
 check("same_R_P_current_heads:"+v,eq(r.q.slice(0,7),[1,7,7,8,14,14,9])&&eq(p.q.slice(0,7),[2,14,14,17,9,9,9])&&eq(cur.q.slice(0,7),[5,9,10,15,9,9,9]));
 check("exact_R_P_cut7:"+v,p.c[7]===1&&p.c[22]===0&&cur.c[7]===1&&cur.c[22]===0);
 check("each_selected_eighth:"+v,r.q[7]===[1,2,3,4,9][v]&&d.value===r.q[7]);
 check("all_successor_admissibility_data:"+v,[r.q,p.q,cur.q].every(q=>q.length===29&&q[0]>0&&q.every((x,k)=>x<=18&&x===q[28-k])&&q[14]%2===0));
 check("chosen_pair_in_supplied_necessary_mask:"+v,((mask.pair_masks[g[7]]>>>g[8])&1)===1&&d.parent_pruning.pair_live===true);
}
check("new_nine_pair_exit_two",eq(D.results[4].R.slice(7,10),[9,9,2]));
check("data_qualification",D.qualification.includes("not actual196 membership")&&D.qualification.includes("does not establish an infinite backward history"));
check("plan_qualification",P.scope.includes("necessary computation only")&&P.scope.includes("No actual196 occurrence")&&P.scope.includes("Completed forward search was not repeated"));
return{schema:"p196-live-parent-physical-distinct-delta-peer-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY_UNCOMPILED":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:{supplied_literal_witnesses:5,primitive_forward_successors:15,completion_DP:0,inverse_evaluations:0,orbit_evaluations:0,mask_propagation_replays:0,native_Lean_checker_calls:0,original_provider_replays:0,mask_slice_scope:"Selected author-provided necessary mask values joined to the original checkpoint; no independent full pruning recomputation or actual-history inference."}};
}