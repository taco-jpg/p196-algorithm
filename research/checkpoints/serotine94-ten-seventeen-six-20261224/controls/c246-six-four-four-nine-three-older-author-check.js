(function checkSixFourFourNineThreeOlder(I,U,H){
const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),identity=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
const s=I.source.raw,a=I.audit.raw,c=I.conservation,ds=H.declarations(s),pub=ds.filter(d=>d.header.startsWith("theorem ")),priv=ds.filter(d=>d.header.startsWith("private theorem "));
ok("source_complete_identity",identity(s,I.source.pin));ok("audit_complete_identity",identity(a,I.audit.pin));ok("source_and_audit_full_readbacks",I.source.status==="FULL_READBACK_EXACT"&&I.audit.status==="FULL_READBACK_EXACT");
ok("complete_source_partition_inverse",Object.values(c.source_parts).join("")===s);
ok("one_public_full17",pub.length===1&&pub[0].header===I.interface.complete_header&&H.inputs(pub[0].header).length===17);
ok("exact_full17_input_order",U.eq(H.inputs(pub[0].header),["y","z","u","v","LY","LZ","LU","LV","B","haZ","haU","haV","zy","uz","vu","bit","prefixData"]));
ok("both_correlated_B_targets_in_caller",pub[0].header.includes("(bit : B ≤ 1)")&&pub[0].header.includes("(prefixData : Prefix y LY 6 4 (4 + 5 * B)) : False"));
ok("no_extra_fit_clock_or_fourth_caller",!/\b(fit|clock|Canonical|orbit|fourth)\b/.test(pub[0].header));
ok("no_new_definitions",ds.filter(d=>d.header.startsWith("def ")).length===0&&I.result_definitions.length===0);
ok("eleven_private_helpers",priv.length===11&&c.literal_helpers.length===9&&c.new_private_scalars.length===2);
ok("helper_donor_complete_identity",identity(c.complete_helper_donor.raw,c.complete_helper_donor.pin));
for(const h of c.literal_helpers){const old=H.declarations(c.complete_helper_donor.raw).find(d=>d.name===h.name),selected=ds.find(d=>d.name===h.name);ok("literal_helper_"+h.name,old?.raw===h.raw&&selected?.raw===h.raw&&c.complete_helper_donor.raw.slice(h.start,h.end)===h.raw&&s.slice(h.selected_start,h.selected_end)===h.raw&&identity(h.raw,h.block_pin));}
ok("new_scalar_declarations_exact",c.new_private_scalars.every(d=>ds.find(x=>x.name===d.name)?.raw===d.raw&&identity(d.raw,d.block_pin)));
ok("new_scalar_pair_exact_names",U.eq(c.new_private_scalars.map(d=>d.name),["growing_three_second_two_scalar","growing_nine_delay_not_small"]));
ok("one_typed_audit_example",(a.match(/^example/gm)||[]).length===1);
ok("complete_audit_header",a.includes(pub[0].header.replace("theorem "+pub[0].name,"example")+" := by"));
ok("ordered_full17_audit_application",a.includes(I.interface.ordered_application));
ok("qualified_audit_queries",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+I.interface.qualified_name)&&a.includes("#check @"+I.interface.qualified_name));
ok("source_options_only_standard",U.eq(s.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false"]));
ok("audit_options_only_standard",U.eq(a.match(/^set_option .*$/gm),["set_option autoImplicit false"]));
ok("no_placeholders_or_new_axioms",!/\b(sorry|admit|axiom|native_decide|run_tac)\b/.test(s));
ok("no_resource_option_change",!/maxHeartbeats|maxRecDepth|maxMemory|set_option linter/.test(s+a));
ok("no_actual_clock_or_new_canonical_calls",!/canonical_exists|physical_step_of_orbit|orbit196|Canonical/.test(s));

ok("minimal_five_nodes_five_edges",I.context.length===5&&I.graph.project_nodes===5&&I.graph.project_edges===5&&I.graph.edges.length===5);
ok("whole_four_original_records_inverse",U.eq(I.context.slice(0,4),c.unchanged_original_records)&&c.original_record_hashes.every((h,j)=>h.module===I.context[j].module&&h.sha256===U.sha256(U.canonical(I.context[j]))));
for(const r of I.context)ok("complete_context_identity_"+r.module,identity(r.complete_text,r.pin));
ok("single_direct_accepted_import",U.eq([...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"]));
const derivedEdges=[],externalEdges=[];for(const r of I.context){const ims=[...r.complete_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);for(const to of ims)(to==="Std"?externalEdges:derivedEdges).push({from:r.module,to});}
ok("complete_literal_graph_edges",U.eq(derivedEdges,I.graph.edges)&&U.eq(externalEdges,I.graph.external_edges)&&U.eq(I.graph.nodes,I.context.map(r=>r.module)));
ok("all_project_imports_present",derivedEdges.every(e=>I.context.some(r=>r.module===e.to)));
ok("dependency_first_order",derivedEdges.every(e=>I.context.findIndex(r=>r.module===e.to)<I.context.findIndex(r=>r.module===e.from)));
ok("four_original_descriptors",I.original_basis.complete_original_descriptors.length===4&&I.original_basis.complete_original_descriptors.every(d=>{const r=I.context.find(x=>x.module===d.module);return r&&d.source.bytes===r.pin.bytes&&d.source.sha256===r.pin.sha256;}));
ok("nine_complete_called_interfaces",I.called_apis.length===9);
for(const api of I.called_apis){const r=I.context.find(x=>x.module===api.module);ok("exact_called_API_"+api.name,!!r&&H.declarations(r.complete_text).some(d=>d.name===api.name&&d.header===api.complete_header)&&U.eq(H.inputs(api.complete_header),api.outer_explicit_inputs));}
ok("all_imported_definitions_literal",I.imported_definitions.every(d=>{const r=I.context.find(x=>x.module===d.module);return r&&r.complete_text.includes(d.complete_declaration);}));
ok("correct_DecimalDigits_carry_namespace",I.called_apis.find(d=>d.name==="carry_bounded").qualified_name==="DecimalDigits.carry_bounded");
ok("unchanged_accepted_head_provider",I.context[3].pin.blob==="18379bfb0083776f7c822eb47e1e5be929e55076"&&I.accepted_head_one_evidence.descriptor.selected_source.blob===I.context[3].pin.blob);
ok("ordinary_acceptance_exact",identity(I.accepted_head_one_evidence.receipt.raw,I.accepted_head_one_evidence.receipt.pin));
ok("accepted_audit_complete_identity",identity(I.accepted_head_one_evidence.audit.raw,I.accepted_head_one_evidence.audit.pin));
const acceptance=JSON.parse(I.accepted_head_one_evidence.receipt.raw);
ok("accepted_original_source_audit_join",acceptance.status==="passed"&&acceptance.source.blob===I.context[3].pin.blob&&acceptance.imported_audit_source.blob===I.accepted_head_one_evidence.audit.pin.blob&&acceptance.endpoints.includes("Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming.one_head_second_le_ten"));
ok("acceptance_scope_retained",acceptance.verification_scope==="TARGET_ONLY"&&acceptance.canonical_accepted_module_key===null&&acceptance.accepted_dependency_rebuilds===0&&acceptance.accepted_dependency_replays===0);

const body=pub[0].raw;
ok("target_admissibility_on_same_edge",body.includes("physical_step_admissible z y LZ LY haZ zy"));
ok("target_fit_before_every_zy_map",body.indexOf("have fitY : 4 ≤ LY")<body.indexOf("zy.2 0")&&body.includes("have same : y 0 = y 2")&&body.includes("prefixData.2.2.2"));
ok("same_head_six_second_four_mode_call",body.includes("small_second_nongrowing z LZ 6 4 haZ fitZThree"));
ok("same_even_first_two_inverse",body.includes("physical_even_head_second z y LZ LY 3 2 0 haZ zy prefixData.1"));
ok("same_correlated_third_inverse",body.includes("physical_zero_ports_third z y LZ LY (2 + 2 * B) B")&&body.includes("nongrowingZ lowTwoZ highTwoZ bit thirdForm"));
ok("derived_z_fit_before_uz_third",body.indexOf("have fitZ : 4 ≤ LZ")<body.indexOf("uz.2 2"));
ok("derived_u_fit_from_same_uz",body.includes("source_fit_three u z LU LZ uz fitZ"));
ok("retained_emitted_three_two_two_plus_twice_B",body.includes("have headU : nextColumns u LU 0 = 3")&&body.includes("have secondU : nextColumns u LU 1 = 2")&&body.includes("have thirdU : nextColumns u LU 2 = 2 + 2 * B"));
ok("complete_two_modes_on_same_u",body.includes("by_cases nongrowingU : carry u LU = 0")&&body.includes("have growingU : carry u LU = 1"));
ok("NG_head_one_zero_low_reflected_one",body.includes("zero_high_inverse_scalar (u 0) (carry u (LU - 1)) (carry u 1) 1 1"));
ok("NG_second_eleven_from_exact_high_one_law",body.includes("high_one_inverse_scalar 2 (u 1) (carry u (LU - 2))")&&body.includes("(carry u 2) 11 0"));
ok("accepted_bound_uses_same_v_and_derived_fit",body.includes("have fitV : 2 ≤ LV")&&body.includes("have width := vu.1")&&body.includes("one_head_second_le_ten v LV haV fitV headV")&&body.includes("(vu.2 1 (by omega)).symm.trans second.1"));
ok("growing_scalar_uses_same_high_ports",body.includes("growing_three_second_two_scalar (u 1)")&&body.includes("(carry u (LU - 1)) (carry u (LU - 2)) (carry u 2)"));
ok("growing_third_uses_fitted_reflected_index",body.includes("have indexTwo : LU - 2 + 1 = LU - 1")&&body.includes("next_column_overflow_interior u LU 2"));
ok("unbounded_coefficient_final_scalar",body.includes("growing_nine_delay_not_small (u 2) (carry u 3) (2 + 2 * B)")&&c.new_private_scalars[1].header.includes("(_small : T ≤ 8)")&&!c.new_private_scalars[1].header.includes("X ≤"));
ok("all_carry_bounds_use_coefficient_projection",!s.includes("carry_bounded u LU haU.1")&&!s.includes("carry_bounded p L ha.1"));
ok("logical_C0_parent_separate_and_unchanged",I.logical_czero_parent.pin.blob==="4ad7888540545b9af62fb62eda7bdacc11d325bf"&&I.logical_czero_parent.generic_definition.includes("Prefix z LZ 6 4 (4 + 5 * B)")&&!I.context.some(r=>r.module===I.logical_czero_parent.whole_module));
ok("zero_native_original_ref_control_or_new_witness_actions",Object.values(I.actions).every(n=>n===0));
ok("new_source_status_explicit",I.status==="SOURCE_ONLY_NOT_RUN"&&I.context.at(-1).status==="SOURCE_ONLY_NOT_RUN");
return{schema:"p196-six-four-four-nine-three-older-author-result-v1",role:"AUTHOR_NOT_INDEPENDENT",source:I.source.pin,audit:I.audit.pin,checks,checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,pass:checks.every(x=>x.pass),native:"NOT_RUN",performance:"UNMEASURED",qualification:"Exact source/API/conservation checks only; separate authored mathematical assessments are not Lean execution or an independent peer."};
})
