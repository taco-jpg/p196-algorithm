(function verifyCombinedSource(){
const C="spatial_combined_margin_two_exclusion_",G=eval(load("RootGitObjectIntegrityUtilitiesSource")),P=eval(load(C+"parser").text),checks=[];
function ck(name,pass,detail){checks.push({name,status:pass?"PASS":"FAIL",detail});}
const obj=r=>load(C+r),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const source=obj("source"),api=JSON.parse(obj("api").text),deps=JSON.parse(obj("dependencies").text),prior=JSON.parse(obj("residue_one_joint_dependencies").text),compat=JSON.parse(obj("compatibility").text);
for(const role of load(C+"candidate_roles_before_checks")){const a=obj(role);ck("complete_body_pin:"+role,same(G.textPin(a.text),a.pin),{pin:a.pin});}
const own=P.declarations(source.text);ck("seven_own_declarations",own.length===7,{actual:own.length});ck("six_public_endpoints",own.filter(x=>!x.private).length===6,{actual:own.filter(x=>!x.private).length});
ck("exact_own_declarations",same(own,api.declarations),{source:source.pin,api:obj("api").pin});
for(const d of api.declarations){ck("own_header_slice:"+d.name,source.text.slice(d.start_utf16,d.type_end_utf16)===d.header,{header_pin:d.header_pin});ck("own_definition_slice:"+d.name,source.text.slice(d.start_utf16,d.end_utf16)===d.definition,{definition_pin:d.definition_pin});ck("own_header_pin:"+d.name,same(G.textPin(d.header),d.header_pin),d.header_pin);ck("own_definition_pin:"+d.name,same(G.textPin(d.definition),d.definition_pin),d.definition_pin);}
for(const d of api.complete_supplier_declarations){const text=obj(d.role).text;ck("supplier_source_pin:"+d.qualified_name,same(obj(d.role).pin,d.source),d.source);ck("supplier_header_slice:"+d.qualified_name,text.slice(d.start_utf16,d.type_end_utf16)===d.header,{header_pin:d.header_pin});ck("supplier_definition_slice:"+d.qualified_name,text.slice(d.start_utf16,d.end_utf16)===d.definition,{definition_pin:d.definition_pin});ck("supplier_header_pin:"+d.qualified_name,same(G.textPin(d.header),d.header_pin),d.header_pin);ck("supplier_definition_pin:"+d.qualified_name,same(G.textPin(d.definition),d.definition_pin),d.definition_pin);}
const imports=t=>[...P.mask(t).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
ck("exact_direct_imports",same(imports(source.text),api.imports),api.imports);
ck("exact_target_imports",same(deps.targets[0].imports,api.imports),deps.targets[0].imports);
ck("all_prints_exact_order",same([...source.text.matchAll(/^#print axioms ([A-Za-z0-9_'.]+)$/gm)].map(m=>api.namespace+"."+m[1]),api.public_types.map(t=>t.name)),api.printed_endpoints);
ck("exact_options",same([...source.text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]),api.options);
ck("single_namespace",[...source.text.matchAll(/^namespace /gm)].length===1&&[...source.text.matchAll(/^end /gm)].length===1,{namespace:api.namespace});
ck("new_source_no_forbidden_tokens",!/(?:\bsorry\b|\badmit\b|\baxiom\s+|\bunsafe\b|native_decide|set_option\s+linter)/.test(source.text),{source:source.pin});
for(const d of own.filter(x=>!x.private)){ck("same_positive_return_type:"+d.name,d.header.includes("(hk : 0<k)")&&d.header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)"),{header:d.header});}
const byName=new Map(own.map(d=>[d.name,d]));
const main=byName.get("returning_margin_two_seven_or_fifteen_impossible"),partition=byName.get("returning_right_anchored_eighteen_remaining_cases");
ck("main_has_no_parity_residue_premise",!main.header.includes("heven")&&!main.header.includes("hodd")&&!main.header.includes("%9"),main.header);
ck("main_retains_interval_anchor_head",main.header.includes("(hn : 3≤n)")&&main.header.includes("(hanchor : 2+n+3=(R 0).length)")&&main.header.includes("(hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)")&&main.header.includes("8=7 ∨ cell (fullRow k R 8) 8=15"),main.header);
ck("partition_has_no_head_premise",!partition.header.includes("(hleading"),partition.header);
const bridge=byName.get("returning_margin_two_first_edge_residue");
ck("bridge_actual_cut_two_one_edge",bridge.definition.includes("returning_phase_six_four_edge_steps k R hk h 2 1 (by omega)"),bridge.definition_pin);
ck("bridge_exact_shared_rows",bridge.header.includes("FourEdgeStep (marginTwoState k R 0) (marginTwoState k R 1) d")&&bridge.header.includes("cell (fullRow k R 6) 10%9=d"),bridge.header_pin);
const step=P.declarations(obj("fouredge_repair").text).find(d=>d.name==="FourEdgeStep");
ck("ten_step_conjuncts",step.definition.split("∧").length===10,{count:step.definition.split("∧").length});
ck("last_step_label_equality",/\)%9=d/.test(step.definition.replace(/\s/g,"")),{definition:step.definition});
ck("label_unique_only_shared_final_equality",byName.get("four_edge_label_unique").definition.includes("exact hd.symm.trans he"),byName.get("four_edge_label_unique").definition);
const even=byName.get("returning_even_margin_two_seven_or_fifteen_impossible");
ck("even_actual_residue_bound_before_split",even.definition.indexOf("returning_margin_two_first_edge_residue")<even.definition.indexOf("rcases hd"),even.definition_pin);
ck("even_reuses_one_and_four",even.definition.includes("returning_even_margin_two_residue_one_impossible")&&even.definition.includes("even_four_interval_word_impossible"),even.definition_pin);
const ecode=P.declarations(obj("even_source").text).find(d=>d.name==="evenEntryCodes").definition;
const seeds=P.declarations(obj("even_finite").text).find(d=>d.name==="fourSeeds").definition;
ck("four_seed_literal_identity",ecode.includes("else [2464,2740,2593,2869]")&&seeds.replace(/\s/g,"").includes("[2464,2740,2593,2869]"),{evenEntryCodes:ecode,fourSeeds:seeds});
ck("odd_exact_existing_theorem_reused",main.definition.includes("returning_odd_margin_two_seven_or_fifteen_impossible"),main.definition_pin);
ck("parity_exhaustive_mod_two",main.definition.includes("Nat.mod_lt n (by decide)")&&main.definition.includes("have hodd : n%2=1 := by omega"),main.definition_pin);
ck("original102_count",Object.keys(deps.original622_records).length===102,{count:Object.keys(deps.original622_records).length});
for(const [module,rec]of Object.entries(deps.original622_records)){ck("original_full_record:"+module,same(rec,prior.original622_records[module]),{record:rec});ck("original_import_record:"+module,same(deps.logical_modules[module].imports,rec.imports),{imports:rec.imports});}
ck("original_order_exact",same(deps.original622_order,prior.original622_order),{count:deps.original622_order.length});
ck("separate_accepted_count",deps.separately_accepted_logical_prerequisite_count===7,{count:deps.separately_accepted_logical_prerequisite_count});
ck("logical133",Object.keys(deps.logical_modules).length===133&&deps.logical_order.length===133,{count:deps.logical_order.length});
ck("pending23",deps.pending_suppliers.length===23&&deps.pending_provider_count===23,{count:deps.pending_suppliers.length});
ck("single_new_target",deps.targets.length===1&&deps.new_target_count===1,{targets:deps.targets});
const seen=new Set();
for(const module of deps.logical_order){const rec=deps.logical_modules[module];for(const imp of rec.imports)ck("topological_edge:"+module+"<-"+imp,seen.has(imp)||deps.toolchain_imports.includes(imp),{module,import:imp});ck("unique_logical_module:"+module,!seen.has(module),{module,kind:rec.kind});seen.add(module);}
for(const role of load(C+"provider_roles")){if(role==="fouredge")continue;const a=obj(role);let matches=Object.entries(deps.logical_modules).filter(([m,r])=>r.source?.git_blob===a.pin.git_blob);if(!matches.length)matches=Object.entries(deps.original622_records).filter(([m,r])=>r.source_sha256===a.pin.sha256).map(([m])=>[m,deps.logical_modules[m]]);ck("provider_selected:"+role,matches.length===1,{role,source:a.pin,matches:matches.map(x=>x[0])});if(matches.length===1)ck("provider_imports:"+role,same(imports(a.text),matches[0][1].imports),{role,imports:imports(a.text)});}
const four="P196.NeutralNineCap.EightBulkFourEdgeLocalCycles";
ck("current_fouredge_exact",same(deps.logical_modules[four].source,obj("fouredge_repair").pin),deps.logical_modules[four]);
ck("failed_fouredge_retained",same(deps.logical_modules[four].historical_failed_source,obj("fouredge").pin),deps.logical_modules[four].historical_failed_source);
const inv=JSON.parse(obj("fouredge_repair_inverse").text).regions[0],old=obj("fouredge").text,now=obj("fouredge_repair").text;
ck("fouredge_whole_forward",old.slice(0,inv.offset_utf16)+inv.new_text+old.slice(inv.offset_utf16+inv.old_text.length)===now,{inverse:obj("fouredge_repair_inverse").pin});
ck("fouredge_whole_reverse",now.slice(0,inv.offset_utf16)+inv.old_text+now.slice(inv.offset_utf16+inv.new_text.length)===old,{inverse:obj("fouredge_repair_inverse").pin});
for(const d of compat.declarations){ck("repair_header_exact:"+d.name,d.old_span.header===d.current_span.header,{old:d.old_span.header_pin,current:d.current_span.header_pin});ck("repair_declaration_delta:"+d.name,(d.name==="actual_four_edge_step")!==d.entire_definition_equal,{changed:!d.entire_definition_equal});}
for(let i=0;i<compat.macros.length;i++)ck("repair_macro_exact:"+i,compat.macros[i].historical.text===compat.macros[i].current.text,compat.macros[i]);
ck("same_fouredge_public_supplier",P.declarations(old).find(d=>d.name==="returning_phase_six_four_edge_steps").definition===P.declarations(now).find(d=>d.name==="returning_phase_six_four_edge_steps").definition,{old:obj("fouredge").pin,current:obj("fouredge_repair").pin});
ck("no_runtime_union",deps.runtime_input_map===null&&deps.compile_plan===null&&deps.accepted_object_union_created===false,{runtime_input_map:deps.runtime_input_map,compile_plan:deps.compile_plan});
const failed=checks.filter(x=>x.status!=="PASS");
return{schema:"e8-combined-margin-two-static-checks-v1",status:failed.length?"BLOCKED":"PASS_SOURCE_TEXT_API_DEPENDENCY_CHECKS_ONLY_UNCOMPILED",source:source.pin,api:obj("api").pin,dependencies:obj("dependencies").pin,check_count:checks.length,pass_count:checks.length-failed.length,fail_count:failed.length,checks,scope:"Exact text/API/import/record/interface checks only. No Lean elaboration, finite graph search, proof execution, original acquisition or ref action."};
})
