(function checkHeadElevenBOneFourth(I,U,H){
const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),identity=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
const s=I.source.raw,a=I.audit.raw,c=I.conservation,ds=H.declarations(s),pub=ds.filter(d=>d.header.startsWith("theorem ")),defs=ds.filter(d=>d.header.startsWith("def ")),priv=ds.filter(d=>d.header.startsWith("private theorem "));
ok("complete_source_identity",identity(s,I.source.pin));ok("complete_audit_identity",identity(a,I.audit.pin));ok("source_audit_full_readbacks",I.source.status==="FULL_READBACK_EXACT"&&I.audit.status==="FULL_READBACK_EXACT");
ok("complete_source_partition_inverse",Object.values(c.source_parts).join("")===s);
ok("one_full15_public_endpoint",pub.length===1&&pub[0].header===I.interface.complete_header&&H.inputs(pub[0].header).length===15);
ok("full15_exact_order",U.eq(H.inputs(pub[0].header),["s","r","q","p","u","v","w","LS","LR","LQ","LP","LU","LV","LW","data"]));
ok("whole_parent_only_data_hypothesis",pub[0].header.includes("(data : FourFourteenSixteenSixOlderData s r q p u v w LS LR LQ LP LU LV LW)")&&!pub[0].header.includes("bitOne"));
ok("three_complete_new_definitions",defs.length===3&&c.new_definitions.every(d=>ds.find(x=>x.name===d.name)?.raw===d.complete_declaration&&identity(d.complete_declaration,d.block_pin)));
ok("whole_parent_first_conjunct",defs[2].raw.includes("FourFourteenSixteenSixOlderData s r q p u v w LS LR LQ LP LU LV LW ∧"));
ok("conclusion_side_local_B1_guard",defs[2].raw.includes("(carry u (LU - 2) = 1 → BOneEarlierFourthData q p u LQ LP LU LV LW)"));
ok("four_preceding_rows_preserved",(defs[0].raw.match(/∨/g)||[]).length===3&&defs[0].raw.includes("(X = 9 ∧ H = 1 ∧ Y = 0)")&&defs[0].raw.includes("(X = 10 ∧ H = 0 ∧ Y = 1)")&&defs[0].raw.includes("(X = 14 ∧ H = 0 ∧ Y = 9)")&&defs[0].raw.includes("(X = 14 ∧ H = 1 ∧ Y = 10)"));
ok("fourteen_guarded_fields",defs[1].raw.split(":=")[1].split("∧").length===14&&I.field_ledger.length===14);
ok("same_reflected_q_index",defs[1].raw.includes("carry q 4 = carry q (LQ - 3)")&&defs[1].raw.includes("q 3 + 8 = p 3 + 9 * carry q (LQ - 3)"));
ok("q_reflected_fourth_not_fixed",defs[1].raw.includes("carry q (LQ - 4) ≤ 1")&&!/carry q \(LQ - 4\) = [01]/.test(defs[1].raw));
ok("three_new_isolated_scalars",priv.length===3&&c.new_private_scalars.every(d=>ds.find(x=>x.name===d.name)?.raw===d.complete_declaration&&identity(d.complete_declaration,d.block_pin)));
ok("full_typed_audit",a.includes(I.interface.audit_complete_header+" := by")&&(a.match(/^example/gm)||[]).length===1);
ok("ordered_audit_application",a.includes(I.interface.ordered_application));
ok("qualified_check_and_axioms",a.includes("#check @"+I.interface.qualified_name)&&a.includes("#print axioms "+I.interface.qualified_name)&&(a.match(/^#print axioms /gm)||[]).length===1);
ok("only_standard_source_options",U.eq(s.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false"]));
ok("only_standard_audit_options",U.eq(a.match(/^set_option .*$/gm),["set_option autoImplicit false"]));
ok("no_placeholders_axioms_or_resource_changes",!/\b(sorry|admit|axiom|native_decide|run_tac)\b|maxHeartbeats|maxRecDepth|maxMemory|set_option linter/.test(s));
ok("no_actual_or_new_canonical_call",!/canonical_exists|physical_step_of_orbit|orbit196|Canonical/.test(s));

ok("fourteen_nodes_twenty_one_edges",I.context.length===14&&I.graph.project_nodes===14&&I.graph.project_edges===21&&I.graph.edges.length===21);
for(const r of I.context)ok("complete_context_identity_"+r.module,identity(r.complete_text,r.pin));
ok("thirteen_whole_parent_records_literal",c.whole_parent_record_hashes.length===13&&c.whole_parent_record_hashes.every((h,j)=>h.module===I.context[j].module&&U.eq(h.pin,I.context[j].pin)&&h.sha256===U.sha256(U.canonical(I.context[j]))));
ok("old_context_order_preserved",U.eq(I.context.slice(0,13).map(r=>r.module),c.old_context_order));
ok("single_parent_import",U.eq([...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.FourFourteenSixteenSixOlderGrowth"]));
const es=[],xs=[];for(const r of I.context)for(const m of r.complete_text.matchAll(/^import (\S+)$/gm))(m[1]==="Std"?xs:es).push({from:r.module,to:m[1]});
ok("literal_complete_import_graph",U.eq(es,I.graph.edges)&&U.eq(xs,I.graph.external_edges)&&U.eq(I.graph.nodes,I.context.map(r=>r.module)));
ok("all_project_imports_present",es.every(e=>I.context.some(r=>r.module===e.to)));
ok("dependency_first_order",es.every(e=>I.context.findIndex(r=>r.module===e.to)<I.context.findIndex(r=>r.module===e.from)));
ok("whole_parent_source_audit_identities",identity(c.parent_complete_source_and_audit.source.raw,c.parent_complete_source_and_audit.source.pin)&&identity(c.parent_complete_source_and_audit.audit.raw,c.parent_complete_source_and_audit.audit.pin));
ok("parent_definition_literal",I.context[12].complete_text.includes(c.whole_parent_definition)&&H.declarations(I.context[12].complete_text).find(d=>d.name==="FourFourteenSixteenSixOlderData").raw===c.whole_parent_definition);
ok("four_exact_called_public_interfaces",I.called_apis.length===4);
for(const api of I.called_apis){const r=I.context.find(x=>x.module===api.module);ok("exact_called_interface_"+api.name,!!r&&H.declarations(r.complete_text).some(d=>d.name===api.name&&d.header===api.complete_header)&&U.eq(H.inputs(api.complete_header),api.outer_explicit_inputs));}
ok("all_fifteen_imported_definitions_literal",I.imported_definitions.length===15&&I.imported_definitions.every(d=>I.context.find(r=>r.module===d.module)?.complete_text.includes(d.complete_declaration)));
ok("genuine_parent_peer_complete_identity",identity(I.parent_peer.raw,I.parent_peer.pin)&&I.parent_peer.status==="FULL_READBACK_EXACT");
const R=JSON.parse(I.parent_peer.raw);
ok("parent_peer_distinct_source_authority",R.genuine_independent===true&&R.all_checks_pass===true&&R.independent_check_count===56&&R.source_corrections.length===0&&R.audit_corrections.length===0);
ok("parent_peer_exact_source_audit_join",R.subjects.head.source.blob===I.context[12].pin.blob&&R.complete_selected_sources.head.source===I.context[12].complete_text&&R.complete_selected_sources.head.audit===c.parent_complete_source_and_audit.audit.raw);
ok("parent_peer_exact_thirteen_node_graph",U.eq(R.graphs[1].nodes,c.old_context_order)&&U.eq(R.graphs[1].edges,I.graph.edges.slice(0,20))&&U.eq(R.graphs[1].external_edges,I.graph.external_edges));
ok("accepted_basis_three_preserved",I.original_context.selected_basis_three.records.length===3&&I.original_context.selected_basis_three.whole_basis_preserved===true);
ok("external_IncomingPrefix_custody_separate",I.original_context.external_accepted_IncomingPredecessorPrefix.module==="P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"&&I.original_context.new_restore_selection===false&&I.original_context.global_admission_changes===0);
ok("extended911_native_boundary_preserved",I.extended911_historical_native_boundary.extended_supplier_source.blob==="911fb61dcee393da6777ffcfcc736534b2173d7b"&&I.extended911_historical_native_boundary.source_level_header_matching_does_not_establish_native_acceptance===true);

const body=pub[0].raw;
ok("whole_parent_kept_in_constructor",body.includes("refine ⟨data, ?_⟩")&&body.indexOf("intro bitOne")>body.indexOf("refine ⟨data, ?_⟩"));
ok("same_local_one_data",body.includes("have oneKeep := oneData bitOne")&&body.includes("have coverKeep := wholeCover"));
ok("input_source_bounds_use_correct_projection",body.includes("carry_bounded p LP haP.2.2.1")&&body.includes("carry_bounded q LQ haQ.2.2.1"));
ok("source_fits_precede_fourth_calls",body.indexOf("have iP : 3 < LP")<body.indexOf("physical_fourth_nongrowth")&&body.indexOf("have iQ : 3 < LQ")<body.indexOf("physical_fourth_growth"));
ok("same_nongrowing_p_u_law",body.includes("physical_fourth_nongrowth p u LP LU pu haP pNongrowing iP"));
ok("p_low_and_high_three_one_from_parent",body.includes("simpa only [zeroA, Nat.sub_zero] using pLowThree")&&body.includes("pHighThree.trans bitOne"));
ok("preceding_scalar_exact_same_ports",body.includes("bone_preceding_fourth (p 3) (carry p (LP - 4)) (u 3)")&&body.includes("pFacts.coefficient_le pBitH pHigh pEmission uValues"));
ok("complete_growth_cover_reused",body.includes("rcases qModes with nongrowing | growing")&&body.includes("have zeroQ := nongrowing.1")&&body.includes("exact ⟨third, lowThree⟩"));
ok("q_third_and_low_three_same_reflected_two",body.includes("q 2 = 8 + 9 * carry q (LQ - 2)")&&body.includes("carry q 3 = carry q (LQ - 2)"));
ok("same_growing_q_p_law",body.includes("physical_fourth_growth q p LQ LP qp haQ qGrowth iQ"));
ok("new_q_scalar_correct_ports",body.includes("growing_middle_fourth_relation (q 3) (carry q (LQ - 2))")&&body.includes("(carry q (LQ - 3)) (carry q (LQ - 4)) (carry q 4) (p 3)")&&body.includes("qFacts.coefficient_le bitD bitE qBitF qHigh qLow qEmission pRange.1 pRange.2"));
ok("derived_width_initial_six",body.includes("have qInitial : 6 ≤ LQ := by omega"));
ok("same_word_six_width_reflection",body.includes("have reflected := haQ.2.2.2.1 2")&&body.includes("have same : q 2 = q 3")&&body.includes("bitD bitE (same.symm.trans qThird.1) qValues"));
ok("complete_fourteen_field_constructor",body.includes("exact ⟨pLowFour, qExact.1, qExact.2, pExact.2, pRange.1, pRange.2,\n    qValues, bitE, qBitF, qWide, by omega, by omega, by omega, by omega⟩"));

const preceding=[];for(let X=0;X<=18;X++)for(let J=0;J<=1;J++){const Y=(X+1)%10+(X+J)%10;if(Math.floor((X+J)/10)===1&&[0,1,9,10].includes(Y))preceding.push([X,J,Y,Math.floor((X+1)/10)]);}
ok("bounded_preceding_scalar_four_rows",U.eq(preceding,[[9,1,0,1],[10,0,1,1],[14,0,9,1],[14,1,10,1]]));
let total=0,matched=0,retained=[];for(let X=0;X<=18;X++)for(let D=0;D<=1;D++)for(let F=0;F<=1;F++){const E=Math.floor((X+F)/10),K=Math.floor((X+D)/10),P=(X+D)%10+(8+9*D+E)%10;if(P>=9&&P<=14){total++;if(K===E&&X+8===P+9*E)matched++;if([9,10,14].includes(P))retained.push({X,D,E,F,K,P});}}
ok("bounded_middle_scalar_all_interval_rows",total===48&&matched===48);
ok("both_D_and_F_values_retained",retained.length===24&&[1,2,6,10,11,15].every(X=>retained.filter(r=>r.X===X).length===4));
ok("width_six_bit_collision_excluded",[0,1].every(D=>[0,1].every(E=>[1,2,6].every(A=>8+9*D!==A+9*E))));
ok("no_execution_or_new_witness_actions",Object.values(I.actions).every(x=>x===0));
ok("source_only_native_pending",I.status==="SOURCE_ONLY_NOT_RUN"&&I.context.at(-1).status==="SOURCE_ONLY_NOT_RUN");
return{schema:"p196-head11-bone-fourth-author-result-v1",role:"AUTHOR_NOT_INDEPENDENT",source:I.source.pin,audit:I.audit.pin,checks,checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,pass:checks.every(x=>x.pass),scalar_sanity:{scope:"Closed plain-Nat scalar checks only, not a prefix census, word enumeration, occurrence or native proof.",preceding_rows:preceding,middle_interval_cases:total,middle_parent_cases:retained.length},native:"NOT_RUN",performance:"UNMEASURED",qualification:"Source/API/conservation reproduction plus bounded scalar sanity; independent review and Lean elaboration remain separate."};
})
