(function verifyHeadSixteenSource(){
const N="spatial_remaining_head_obstruction_",G=eval(load("RootGitObjectIntegrityUtilitiesSource")),P=eval(load(N+"parser").text),checks=[];
const o=r=>load(N+r),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function ck(name,pass,detail){checks.push({name,status:pass?"PASS":"FAIL",detail});}
const source=o("source"),api=JSON.parse(o("api").text),deps=JSON.parse(o("dependencies").text),prior=JSON.parse(o("combined_dependencies").text),reuse=JSON.parse(o("adapter_reuse").text),compat=JSON.parse(o("compatibility").text);
const imports=t=>[...P.mask(t).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
for(const role of load(N+"candidate_roles_before_checks")){const a=o(role);ck("complete_text_identity:"+role,same(G.textPin(a.text),a.pin),a.pin);}
const own=P.declarations(source.text);
ck("four_complete_declarations",own.length===4,{count:own.length});
ck("three_public_endpoints",own.filter(d=>!d.private).length===3,{count:own.filter(d=>!d.private).length});
ck("exact_own_declarations",same(own,api.declarations),{source:source.pin,api:o("api").pin});
for(const d of api.declarations){ck("own_header:"+d.name,source.text.slice(d.start_utf16,d.type_end_utf16)===d.header,{type_end_utf16:d.type_end_utf16});ck("own_definition:"+d.name,source.text.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);ck("own_header_hash:"+d.name,same(G.textPin(d.header),d.header_pin),d.header_pin);ck("own_definition_hash:"+d.name,same(G.textPin(d.definition),d.definition_pin),d.definition_pin);}
for(const d of api.complete_supplier_declarations){const a=o(d.role);ck("supplier_source:"+d.qualified_name,same(a.pin,d.source),a.pin);ck("supplier_header:"+d.qualified_name,a.text.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);ck("supplier_definition:"+d.qualified_name,a.text.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);ck("supplier_header_hash:"+d.qualified_name,same(G.textPin(d.header),d.header_pin),d.header_pin);ck("supplier_definition_hash:"+d.qualified_name,same(G.textPin(d.definition),d.definition_pin),d.definition_pin);}
ck("24_complete_supplier_spans",api.complete_supplier_declarations.length===24,{count:api.complete_supplier_declarations.length});
ck("ten_private_aliases",api.private_aliases.length===10,{count:api.private_aliases.length});
for(const a of api.private_aliases){ck("private_alias_text:"+a.token,source.text.slice(a.start_utf16,a.end_utf16)===a.definition,a.definition_pin);ck("private_alias_hash:"+a.token,same(G.textPin(a.definition),a.definition_pin),a.definition_pin);const supplier=api.complete_supplier_declarations.find(s=>s.qualified_name===a.target);ck("private_alias_exact_target:"+a.token,!!supplier&&supplier.private&&same(supplier.source,a.source)&&same(supplier.header_pin,a.header_pin)&&same(supplier.definition_pin,a.complete_definition_pin),{target:a.target,module:a.module});}
ck("exact_direct_imports",same(imports(source.text),api.imports)&&same(api.imports,deps.targets[0].imports),api.imports);
ck("exact_option_commands",same([...source.text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]),api.options);
const actualPrints=[...source.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>api.namespace+"."+m[1]);
ck("exact_three_prints",same(actualPrints,api.printed_endpoints)&&same(actualPrints,api.public_types.map(d=>d.name)),actualPrints);
ck("single_namespace",[...source.text.matchAll(/^namespace /gm)].length===1&&[...source.text.matchAll(/^end /gm)].length===1,{namespace:api.namespace});
ck("source_raw_gate_tokens_absent",!/(?:\bsorry\b|\badmit\b|\baxiom\s+|\bunsafe\b|native_decide|set_option\s+linter)/.test(source.text),source.pin);
for(const d of own.filter(d=>!d.private)){ck("same_positive_return:"+d.name,d.header.includes("(hk : 0<k)")&&d.header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)"),d.header_pin);ck("same_supplied_run:"+d.name,d.header.includes("(hrun : ∀ i, i<n → cell (fullRow k R 8)")&&d.header.includes("(hn : 3≤n)"),d.header_pin);ck("no_extra_parity_residue_head:"+d.name,!/(?:hresidue|hleading|heven|hodd)/.test(d.header),d.header_pin);}
const main=own.find(d=>d.name==="returning_margin_two_first_cap_sixteen_impossible"),scalar=own.find(d=>d.name==="positive_entry_not_sixteen");
ck("main_exact_anchor",main.header.includes("(hanchor : 2+n+3=(R 0).length)"),main.header);
ck("main_exact_head16_conclusion",main.header.endsWith("cell (fullRow k R 8) 8≠16"),main.header_pin);
ck("actual_d_not_specialized",main.definition.includes("have cformula : A 6 10=d+9*H 6 10 := by omega")&&!main.definition.includes("at hresidue"),main.definition_pin);
ck("same_lift_sync",main.definition.includes("have sync : H 6 10=L 6 11 := lifted.1")&&main.definition.includes("have coefficient : A 6 10=d+9*L 6 11"),main.definition_pin);
ck("actual_source_index_guards",main.definition.includes("(hj : j<8+(R 0).length)")&&main.definition.includes("existingHeadSixteenLength k R hk h"),main.definition_pin);
ck("actual_second_cell_exclusion",main.definition.includes("existingHeadSixteenSecondNotEighteen k R hk h (by omega) run10 run11 run12"),main.definition_pin);
ck("odd_crop_shift_j11_to10",main.definition.includes("change A 8 10=(A 7 11+L 7 11)%10+(A 7 11+H 7 12)%10"),main.definition_pin);
ck("actual_reverse_successor_12",main.definition.includes("have h712 : H 7 12=0")&&main.definition.includes("have h711 : H 7 11=0"),main.definition_pin);
ck("actual_low_exit_11",main.definition.includes("have low711 := low_step 7 10 (by omega)")&&main.definition.includes("rw [l711] at low711"),main.definition_pin);
ck("actual_overwritten_left_ports",main.definition.includes("have low68 : L 6 8=1 := port6.1")&&main.definition.includes("have high68 : H 6 8=0 := port6.2")&&main.definition.includes("have low78 : L 7 8=0 := rfl"),main.definition_pin);
ck("actual_scalar_arguments_exact",main.definition.includes("(A 6 8) (A 6 9) d (H 6 10) (L 6 9) (L 6 10) (H 6 9)\n    (A 7 9) (A 7 10) (L 7 9) (L 7 10) (A 8 8) (A 8 9)"),main.definition_pin);
ck("scalar_positive_parameter_preserved",scalar.header.includes("(_hd0 : 0<d) (_hd8 : d≤8)"),scalar.header_pin);
ck("scalar_second_not18_preserved",scalar.header.includes("(_bne : b≠18)"),scalar.header_pin);
ck("scalar_bound_and_two_fibers",scalar.definition.includes("have mb : m≤8")&&scalar.definition.includes("(v=8 ∧ q=0 ∧ s=0) ∨ (v=17 ∧ q=1 ∧ s=1)")&&scalar.definition.includes("have mform : m=d+8"),scalar.definition_pin);
let forward=reuse.old_complete_adapter_prefix;
for(const g of reuse.groups){ck("adapter_group_before:"+g.index,same(G.textPin(forward),g.before_full_pin),g.before_full_pin);ck("adapter_occurrences:"+g.index,forward.split(g.before).length-1===g.count,{count:g.count});forward=forward.split(g.before).join(g.after);ck("adapter_group_after:"+g.index,same(G.textPin(forward),g.after_full_pin),g.after_full_pin);}
ck("adapter_forward_exact",forward===reuse.new_complete_adapter_prefix,{old:reuse.old_prefix_pin,current:reuse.new_prefix_pin});
let reverse=reuse.new_complete_adapter_prefix;for(const g of [...reuse.groups].reverse()){ck("adapter_reverse_occurrences:"+g.index,reverse.split(g.after).length-1===g.count,{count:g.count});reverse=reverse.split(g.after).join(g.before);}
ck("adapter_reverse_exact",reverse===reuse.old_complete_adapter_prefix,reuse.old_prefix_pin);
ck("provider_source_unchanged",same(reuse.provider_source,o("r2head").pin)&&reuse.provider_source_edited===false,o("r2head").pin);
const strict=own.find(d=>d.name==="returning_margin_two_first_cap_strict_range"),broad=own.find(d=>d.name==="returning_right_anchored_eighteen_strict_remaining_cases");
ck("strict_range_reuses_exact_combined_type",strict.definition.includes("returning_margin_two_first_cap_remaining_range")&&strict.definition.includes("exact False.elim (not16 sixteen)"),strict.definition_pin);
ck("broad_partition_reuses_exact_r_bound",broad.definition.includes("returning_right_anchored_eighteen_remaining_cases")&&broad.definition.includes("subst r"),broad.definition_pin);
ck("strict_partition_has_no16_arm",!broad.header.includes("=16")&&broad.header.includes("3≤r")&&broad.header.includes("8≤6")&&broad.header.includes("8≤14"),broad.header_pin);
ck("original102_full_count",Object.keys(deps.original622_records).length===102,{count:Object.keys(deps.original622_records).length});
for(const[m,r]of Object.entries(deps.original622_records)){ck("original_complete_record:"+m,same(r,prior.original622_records[m]),{record:r});ck("original_imports:"+m,same(deps.logical_modules[m].imports,r.imports),{imports:r.imports});}
ck("original_order_unchanged",same(deps.original622_order,prior.original622_order),{count:deps.original622_order.length});
ck("seven_separate_accepted",deps.separately_accepted_logical_prerequisite_count===7,{count:deps.separately_accepted_logical_prerequisite_count});
ck("logical134",Object.keys(deps.logical_modules).length===134&&deps.logical_order.length===134,{count:deps.logical_order.length});
ck("pending24",deps.pending_suppliers.length===24&&deps.pending_provider_count===24,{count:deps.pending_suppliers.length});
ck("one_new_target",deps.targets.length===1&&deps.new_target_count===1,{target:deps.targets[0]});
const seen=new Set();for(const m of deps.logical_order){const r=deps.logical_modules[m];for(const imp of r.imports)ck("topological_edge:"+m+"<-"+imp,seen.has(imp)||deps.toolchain_imports.includes(imp),{module:m,import:imp});ck("unique_module:"+m,!seen.has(m),{kind:r.kind});seen.add(m);}
const reached=new Set();function walk(m){if(reached.has(m)||deps.toolchain_imports.includes(m))return;reached.add(m);const r=deps.logical_modules[m];if(!r)throw Error("Unbound import "+m);for(const i of r.imports)walk(i);}walk(api.module);
ck("full_exact_transitive_logical_closure",reached.size===134&&[...seen].every(m=>reached.has(m)),{reached:reached.size,listed:seen.size});
for(const role of load(N+"provider_roles")){if(role==="fouredge")continue;const a=o(role);let found=Object.entries(deps.logical_modules).filter(([m,r])=>r.source?.git_blob===a.pin.git_blob);if(!found.length)found=Object.entries(deps.original622_records).filter(([m,r])=>r.source_sha256===a.pin.sha256).map(([m])=>[m,deps.logical_modules[m]]);ck("provider_selected:"+role,found.length===1,{pin:a.pin,modules:found.map(([m])=>m)});if(found.length===1)ck("provider_imports:"+role,same(imports(a.text),found[0][1].imports),{imports:imports(a.text)});}
for(const[m,r]of Object.entries(prior.logical_modules)){const current=deps.logical_modules[m];if(m===prior.targets[0].module){const compare={...current,kind:r.kind};ck("previous_target_to_pending_only",same(compare,r),{old:r.kind,current:current.kind});}else ck("previous_full_binding:"+m,same(current,r),{module:m});}
const four="P196.NeutralNineCap.EightBulkFourEdgeLocalCycles";
ck("reviewed_fouredge_selected",same(deps.logical_modules[four].source,o("fouredge_repair").pin),deps.logical_modules[four].source);
ck("failed_fouredge_explicit_history",same(deps.logical_modules[four].historical_failed_source,o("fouredge").pin),deps.logical_modules[four].historical_failed_source);
ck("same_interface_compatibility",same(deps.logical_modules[four].source_interface_compatibility,o("compatibility").pin),o("compatibility").pin);
for(const d of compat.declarations){ck("repair_complete_header:"+d.name,d.old_span.header===d.current_span.header,{old:d.old_span.header_pin,current:d.current_span.header_pin});}
ck("accepted_profile_source_exact",same(deps.separate_profile.exact_accepted_module.source,o("exact_profile").pin),o("exact_profile").pin);
ck("accepted_profile_root_exact",same(deps.separate_profile.root,o("profile_acceptance").pin),o("profile_acceptance").pin);
ck("no_runtime_union_or_plan",deps.runtime_input_map===null&&deps.compile_plan===null&&deps.accepted_object_union_created===false,{runtime_input_map:deps.runtime_input_map,compile_plan:deps.compile_plan});
ck("uncompiled_no_actual_claim",api.native_acceptance===null&&api.scope.interval_occurrence===false&&api.scope.actual_realization_claim===false,api.scope);
const failed=checks.filter(c=>c.status!=="PASS");
return{schema:"e8-margin-two-head-sixteen-static-checks-v1",status:failed.length?"BLOCKED":"PASS_SOURCE_TEXT_API_DEPENDENCY_CHECKS_ONLY_UNCOMPILED",source:source.pin,api:o("api").pin,dependencies:o("dependencies").pin,check_count:checks.length,pass_count:checks.length-failed.length,fail_count:failed.length,checks,scope:"Exact complete text, API, same-source adapter and import/record/interface checks only. No Lean execution, graph enumeration, original acquisition, binary read or ref action."};
})