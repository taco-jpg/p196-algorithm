function checkAcceptedGrowingTemplate(c,H){
 const checks=[],C=(id,ok)=>checks.push({id,pass:!!ok}),same=H.equal;
 const src=c.source.raw,drv=c.driver.raw,ds=c.declarations,root="P196.OriginalArithmeticGuard.AcceptedGrowingTemplate";
 C("source.complete_identity",same(H.textPin(src),c.source.pin));
 C("driver.complete_identity",same(H.textPin(drv),c.driver.pin));
 C("own.scope_marker",src.includes("SOURCE_ONLY_NOT_COMPILED."));
 C("own.exact_imports",same([...src.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),["P196.OriginalArithmeticGuard.LiteralAgent8Bridge","P196.OriginalArithmeticGuard.GrowingCollarUniformView","P196.OriginalArithmeticGuard.CanonicalGrowingEntry"]));
 C("driver.import_only_own",same([...drv.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),[root]));
 C("own.declaration_counts",ds.length===13&&ds.filter(x=>x.kind==="theorem").length===11&&ds.filter(x=>x.kind==="def").length===2);
 C("own.no_unsound_or_evaluated_commands",!/\b(?:sorry|admit|native_decide|run_tac|ofReduceBool)\b|^axiom\s|^unsafe\s|^#eval\b/m.test(src));
 C("own.exact_options",src.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
 C("driver.noncomputable",drv.includes("\nnoncomputable section\n")&&drv.trimEnd().endsWith("\nend"));
 for(const d of ds){
  C("own."+d.local_name+".header",src.slice(d.source_start_utf16,d.source_start_utf16+d.header.length)===d.header);
  C("own."+d.local_name+".whole_decl",src.slice(d.source_start_utf16,d.source_start_utf16+d.complete_declaration.length)===d.complete_declaration);
  C("driver."+d.local_name+".full_type",drv.includes("example : "+d.full_type+" :=\n  @"+d.name));
  C("own."+d.local_name+".qualified_name",d.name===root+"."+d.local_name);
 }
 const labels=[...src.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1]),driverLabels=[...drv.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1]);
 C("audit.ordered_source",same(labels,ds.filter(x=>x.kind==="theorem").map(x=>x.local_name)));
 C("audit.ordered_driver",same(driverLabels,labels.map(x=>root+"."+x)));
 C("driver.exact_example_count",(drv.match(/^example\s*:/gm)||[]).length===13);
 C("driver.word_disambiguation",!/(?<![A-Za-z0-9_.])Word\b/.test(drv));
 const names=Object.keys(c.nodes),rows=c.closure.nodes,order=c.closure.topological_order,pos=Object.fromEntries(order.map((x,i)=>[x,i]));
 C("closure.count_and_own",names.length===71&&rows.length===71&&order.length===71&&order.at(-1)===root&&new Set(order).size===71);
 const actualEdges=[];
 for(const row of rows){
  const n=c.nodes[row.module];
  C("closure."+row.module+".source",same(H.textPin(n.source_text),row.source));
  const imports=[...n.source_text.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim());
  C("closure."+row.module+".imports",same(imports,row.imports)&&same(imports,n.imports));
  for(const dep of imports.filter(x=>x.startsWith("P196."))){actualEdges.push({consumer:row.module,provider:dep});C("edge."+row.module+"->"+dep,!!c.nodes[dep]&&pos[dep]<pos[row.module]);}
  if(row.status==="ACTUAL_ORIGINAL_GUARD_PASS_PROVIDER"){
   const p=c.provider_graph.providers.find(x=>x.module===row.module);
   C("authority."+row.module+".exact_source_object",!!p&&same(p.source,row.source)&&same(p.object,row.object));
  }else C("authority."+row.module+".no_invented_object",row.object===undefined||row.object===null);
 }
 C("closure.exact_edges",actualEdges.length===95&&same(actualEdges,c.closure.project_edges));
 C("closure.explicit_status_counts",same(c.closure.counts.statuses,{ACTUAL_ORIGINAL_GUARD_PASS_PROVIDER:28,EXACT_SOURCE_AVAILABLE_OBJECT_AUTHORITY_UNRESOLVED:37,INDEPENDENT_SOURCE_PEER_CLOSED_NATIVE_PENDING:1,REPORTED_SOURCE_PEER_CLOSED_NATIVE_PENDING:1,SELECTED_GUARD11_UNCOMPILED:3,OWN_SOURCE_ONLY_UNCOMPILED:1}));
 for(const row of rows.filter(x=>x.status==="SELECTED_GUARD11_UNCOMPILED"))C("selected."+row.module,c.selected_subjects.some(x=>x.module===row.module&&same(x.source,row.source))&&row.object===null);
 C("contracts.complete_count",c.direct_contracts.length===46);
 for(const d of c.direct_contracts){
  const s=c.nodes[d.module].source_text;
  C("contract."+d.name+".source_pin",same(d.source,c.nodes[d.module].source));
  C("contract."+d.name+".complete_excerpt",s.slice(d.source_start_utf16,d.source_end_utf16)===d.complete_declaration);
  C("contract."+d.name+".header",s.slice(d.source_start_utf16,d.source_start_utf16+d.header.length)===d.header&&!/^private\b/.test(d.header));
 }
 C("source.no_numeric_private_import",!/\b(?:full_fold|width_foldPrefix|columns_foldPrefix)\b/.test(src));
 const get=name=>ds.find(x=>x.local_name===name).complete_declaration;
 C("semantic.literal_word_reconstruction",get("ready_word_eq_of_coefficients").includes("simp only [width, columns, he]")&&get("ready_word_eq_of_coefficients").includes("(ready_fold hu).symm")&&!get("ready_word_eq_of_coefficients").includes("value"));
 C("semantic.original_DFA_counter",get("CounterAccepted").includes("M.final")&&get("CounterAccepted").includes("(M.run (M.run M.start [2 * a - 9, 2 * a])")&&get("CounterAccepted").includes("(List.replicate n 18)")&&get("counterAccepted_iff").includes("rw [M.run_append, M.run_append]"));
 C("semantic.same_accepted_original_word",get("AcceptedTemplateImage").includes("Ready v ∧ M.accepts v ∧ G v ∧ ¬ FiniteBad v")&&get("AcceptedTemplateImage").includes("CounterAccepted M a b h n"));
 C("semantic.exact_template_literal_next",get("accepted_template_of_eq").includes("template_fullCoefficients a b h n")&&get("accepted_template_of_eq").includes("rw [fullCoefficients_stepWord v hr, ← ht]"));
 C("semantic.original_closure_successor",get("accepted_template_successor").includes("ready_step_accepted M hc p.2.1 p.2.2.1")&&get("accepted_template_successor").includes("ready_bad_rejected M hs hr hb"));
 C("semantic.positive_stock_guard",get("accepted_template_normalized").includes("(hn : 0 < n)")&&get("accepted_template_normalized").includes("literal_Agent8_step a b h n ha5 ha9 hb5 hb8 hh hn"));
 C("semantic.zero_stock_literal_boundary",get("zero_stock_original_step").includes("(hr : Ready (afterNearFullWord a b h 0))")&&get("zero_stock_original_step").includes("[2 * a - 9, 2 * a, 2 * b + 1, lateCap b h,")&&!get("zero_stock_original_step").includes("normalizeSegments"));
 C("semantic.no_canonical_acceptance_premise",get("accepted_same_image_upper_template").includes("(hw : M.accepts w)")&&!get("accepted_same_image_upper_template").includes("M.accepts (GrowingCollarFamily.sourceWord"));
 C("semantic.two_step_congruence_orientation",get("accepted_same_image_upper_template").includes("stepWord (stepWord z)) himage).symm.trans hthree"));
 C("semantic.three_actual_acceptance_steps",["have hw1 := ready_step_accepted M hc hr hw","have hw2 := ready_step_accepted M hc hr1 hw1","have hw3 := ready_step_accepted M hc hr2 hw2"].every(x=>get("accepted_same_image_upper_template").includes(x)));
 C("semantic.same_original_profile",get("odd_entry_accepted_template").includes("old.first_edge.growing_caps hn hG")&&get("odd_entry_accepted_template").includes("provenance_canonical_middle M v m w old hG")&&get("odd_entry_accepted_template").includes("old.source_ready old.source_accepted"));
 C("semantic.odd_counter_and_original_image",get("odd_entry_accepted_template").includes("(2 * ((m - 2) / 2))")&&get("odd_entry_accepted_template").includes("simpa only [old.image, hab] using ht"));
 C("semantic.H2_source_choice_once",get("H2_odd_template_entry").includes("obtain ⟨w, old⟩ := H2_odd_entry_provenance")&&get("H2_odd_template_entry").includes("⟨w, old, fun hG hn =>"));
 const final=get("original_accepted_template_normal_form");
 C("semantic.final_original_premises",final.includes("(hc : Closed M) (hs : Safe M)")&&final.includes("(hseed : M.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word))"));
 C("semantic.final_same_H2_language",final.includes("P.accepts v ↔ H2 M v")&&final.includes("((hP v).mp hv) hshape"));
 C("semantic.final_conditional_only",final.includes("P.accepts v → OddNearFull18At v m →")&&final.includes("carry (columns w) (width w) = 1 → (m - 2) % 2 = 1 →"));
 const inv=JSON.parse(c.addition_inverse.raw);
 C("inverse.whole_addition",inv.before.source_text===""&&inv.after.source_text===src&&H.textPin(inv.after.source_text).git_blob===c.source.pin.git_blob&&inv.operations.length===1&&inv.operations[0].before===""&&inv.operations[0].after===src&&inv.existing_source_bytes_modified===0);
 const neg=JSON.parse(c.negative_reply.raw);
 C("custody.exact_saved_reply",neg.status==="NO_EXACT_MATCH_IN_TWO_HELD_CONTEXTS"&&neg.requested_sources.length===18&&neg.checked_catalogs.length===2);
 C("custody.no_independent_global_absence_claim",c.closure.qualifications.some(x=>x.includes("no global absence"))&&neg.template_source.imports.length===1&&neg.template_source.imports[0]==="Std");
 C("coordination.no_search_or_execution",Object.values(c.coordination.new_searches_or_execution).every(x=>x===0));
 return {schema:"P196_ACCEPTED_GROWING_TEMPLATE_AUTHOR_STATIC_CHECKS_V1",comparison_count:checks.length,open_findings:checks.filter(x=>!x.pass),checks,source_execution:0,provider_execution:0,native_acceptance:false,numerical_search:0,scope:"Text/hash/declaration/caller joins only. Mathematical proof checking awaits independent review and the original authorized Lean entry."};
}
