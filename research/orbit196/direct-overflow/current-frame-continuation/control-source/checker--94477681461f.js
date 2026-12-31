function(I,H){
 const S=I.source.body,F=I.full.body,A=I.imported.body,P=JSON.parse(I.plan.body),R=JSON.parse(I.raw.body),E=JSON.parse(I.evidence.body),target=P.targets[0],ns="Direct196Overflow.BFourCZeroEighthCaps",checks=[],t=(name,v)=>checks.push({name,pass:!!v}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 for(const[k,v]of Object.entries(I))if(v&&typeof v.body==="string"&&v.pin)t("whole_input:"+k,eq(H.pin(v.body),v.pin));
 t("unchanged_mathematical_source",I.source.pin.git_blob==="a3ae8a93759f5ead7bd937fa317fe2f2dc1a8adc");
 const names=target.contracts.map(c=>c.name),sourceNames=S.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>ns+"."+l.slice(14));
 t("five_source_queries",eq(sourceNames,names)&&names.length===5);
 t("five_imported_types",eq(A.split("\n").filter(l=>l.startsWith("#check ")).map(l=>l.slice(7)),names));
 t("five_imported_axioms",eq(A.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)),names));
 t("five_full_axioms",eq(F.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)),names));
 t("five_full_typed_examples",(F.match(/^example /gm)||[]).length===5);
 for(const c of target.contracts){const bare=c.name.slice(ns.length+1);if(c.kind==="definition"){t("source_literal_definition:"+bare,S.includes("def "+bare+" "+c.header+" :=\n  "+c.body));t("full_literal_definition:"+bare,F.includes(c.name+" "+c.arguments+" = "+c.body+" := rfl"));}else{t("source_complete_theorem_header:"+bare,(S.includes("theorem "+bare+"\n    "+c.header+" := by")||S.includes("theorem "+bare+" "+c.header+" := by")));t("full_complete_theorem_type_and_call:"+bare,F.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));}}
 t("no_proof_escape",![S,F,A].some(s=>/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s/m.test(s)));
 t("all_kernel_finite_proofs",(S.match(/decide \+kernel/g)||[]).length===2);
 const defs=target.contracts.filter(c=>c.kind==="definition"),rawHeads=defs[0].body.replace(/^if variant\.val=0 then /,"").split(/ else if variant\.val=\d then | else /).map(s=>JSON.parse(s)),rawBlocks=defs[1].body.replace(/^if variant\.val=0 then /,"").split(/ else if variant\.val=\d then | else /).map(s=>JSON.parse(s));
 t("four_exact_heads",eq(rawHeads,R.targets)&&rawHeads.length===4);
 t("four_exact_saved_tree_bodies",eq(rawBlocks,R.paths.map(x=>x.chronological)));
 t("36_retained_raw_paths",rawBlocks.reduce((s,x)=>s+x.length,0)===36&&eq(R.paths.map(x=>x.raw_paths),[17,5,5,9]));
 t("no_missing_original_rows",R.missing.length===0&&R.rows.length===12);
 const flattened=rawBlocks.flat();t("all36_classifications_same_heads",E.cases.length===36&&E.cases.every(c=>flattened.some(h=>eq(h,c.heads))));
 t("29_empty7_rejected_saved_counts",E.counts.raw===36&&E.counts.new_empty===29&&E.counts.saved_rejected===7&&E.new_inverse_evaluations===0);
 const counts={};for(const c of E.cases)counts[c.kind]=(counts[c.kind]||0)+1;t("seven_explicit_old_rejections",counts.SAVED_4194_REJECTION===7);
 t("original_full_raw_coverage_formula",S.includes("(fastPrefixPredecessors (familyHead variant)).all")&&S.includes("(fastPrefixPredecessors a).all")&&S.includes("(fastPrefixPredecessors b).all"));
 t("oldest_invariant_or_empty_disjunction",target.contracts.find(c=>c.name.endsWith(".recorded_case")).header.includes("¬ Mem Agent124.FwdW3.fset (c.take 3) ∨"));
 const witnesses=[];for(let v=0;v<4;v++)for(let n=3;n<=12;n++){const h=rawHeads[v];let found=null;for(let i=0;i<Math.min(7,n);i++){const j=n-1-i;if(j>=0&&j<7&&j<n&&h[i]!==h[j]){found={i,j,left:h[i],right:h[j]};break;}}t("in_width_reflection:"+v+":"+n,found!==null);witnesses.push({variant:v,width:n,...found});}
 t("room13_clock19",S.includes("have room : 13≤n")&&S.includes("have clock : 19≤t")&&S.includes("canonical_unique can canE"));
 t("three_same_factory_applications",(S.match(/reuseCZeroFourPrevious\[previous_with_fast_head\]/g)||[]).length===3);
 t("oldest_actual_time_and_row",S.includes("(((t-1)-1)-1) nC c canC (by omega)")&&S.includes("change ¬ Mem Agent124.FwdW3.fset (wordPrefix (columnSum c nC) 3) at rejected"));
 t("same_physical_trace_rows",S.includes("(columnSum c nC) (columnSum b nB) (columnSum a nA) (columnSum d n)")&&S.includes("adC stepC.1 stepC.2")&&S.includes("adB stepB.1 stepB.2")&&S.includes("adA stepA.1 stepA.2"));
 t("no_clock_width_guards_on_public_endpoint",!/(clock|room)\s*:/.test(target.contracts.find(c=>c.name.endsWith(".actual_czero_four_heads_impossible")).header));
 const graph=P.graph,seen=new Set(),active=new Set(),order=[];function visit(k){if(seen.has(k))return;if(active.has(k)||!graph[k])throw Error("bad graph "+k);active.add(k);for(const d of graph[k])if(d.startsWith("P196."))visit(d);active.delete(k);seen.add(k);order.push(k);}visit(target.module);
 t("exact_dependency_closure90",seen.size===90&&Object.keys(graph).length===90&&eq(order,P.topological_order));
 t("project_edges155",Object.values(graph).flat().filter(x=>x.startsWith("P196.")).length===155&&P.project_import_edges===155);
 t("source_imports_literal",eq(target.imports,S.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7))));
 t("all_provider_nodes_known",Object.keys(P.providers).length===88&&Object.keys(P.pending_providers).length===1&&Object.keys(graph).every(k=>k===target.module||P.providers[k]||P.pending_providers[k]));
 t("only_accepted1902_custody_pending",Object.keys(P.pending_providers)[0]==="P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"&&P.pending_providers[Object.keys(P.pending_providers)[0]].status==="LOCAL_FOUR_GATE_VERIFIED_COMPLETE_OBJECT_CUSTODY_PENDING");
 t("events5_0_10_5",eq(target.source_stage_query_contract,[5,0,10,5]));
 t("all_target_pins",eq(target.source,I.source.pin)&&eq(target.audit,I.full.pin)&&eq(target.imported_audit,I.imported.pin));
 t("native_no_execution",P.native_actions===0&&P.provider_replays===0&&P.inverse_evaluations===0&&P.orbit_computations===0);
 return {schema:"p196.four-czero-root-audit-completion-checks.v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,reflection_witnesses:witnesses,raw_recomputations:0,provider_executions:0,native_calls:0};
}