function checkStrictZeroRunWidth(I,H,includeTypes=true){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass,detail=null)=>rows.push({name,pass:!!pass,detail});
 const T=I.types,R=new Function(T.reader.text+";return makeTypeReader();")();
 const nat=new Function(T.explicit_nat_binders.text+";return nat;")();
 const aliases=new Function(T.zero_argument_alias.text+";return aliases;")();
 const N=R.normalizer(Object.fromEntries(Object.entries(T.definitions).map(([n,d])=>[n,{params:d.params,ast:nat(aliases(d.ast))}])));
 const C=a=>N(nat(aliases(a))),full=d=>d.groups.reduceRight((r,g)=>["bind","∀",g.name,g.ast,r],d.resultAst);
 const ns="P196.Research.OneEightLow111FirstHitHeadElevenZeroRunStrictWidth";
 if(includeTypes)for(const spec of T.interfaces){
  const s=R.declaration(I.source.raw,spec.name),a=R.declaration(I.audit.raw,spec.literal);
  ck("arity:"+spec.name,s.groups.length===spec.arity&&a.groups.length===spec.arity);
  s.groups.forEach((g,j)=>ck("input:"+spec.name+":"+g.name,eq(C(g.ast),C(a.groups[j].ast))));
  ck("result:"+spec.name,eq(C(s.resultAst),C(a.resultAst)));
  ck("whole:"+spec.name,eq(C(full(s)),C(full(a))));
  const ids=new Set(a.header.match(/[A-Za-z_][A-Za-z0-9_'.]*/g)||[]);
  ck("no_alias:"+spec.name,Object.keys(T.definitions).every(n=>!ids.has(n))&&!ids.has("Decimal196Conjecture"));
 }
 for(const k of ["source","audit","types_file","api_file","generator","late_source","parent_types_file","foundation","previous_source","even_source","prefix_source","firsthit_source","nominal_file"]){
  ck("exact_pin:"+k,eq(H.fingerprint(I[k].raw),I[k].pin),I[k].pin);
 }
 for(const [name,v]of Object.entries({reader:T.reader,renderer:T.renderer,nat:T.explicit_nat_binders,alias:T.zero_argument_alias})){
  ck("exact_utility:"+name,eq(H.fingerprint(v.text),v.pin));
 }
 ck("current_type_source",eq(T.source,I.source.pin));
 ck("current_type_audit",eq(T.audit,I.audit.pin));
 ck("type_inventory_42",Object.keys(T.definitions).length===42&&T.map_entry_count===42);
 ck("type_reach_39",T.reached_count===39&&eq(T.unused,["ProfiledRun","NongrowthRun","TerminalGuard"]));
 ck("nominal_definitions_bound",eq(T.nominal_structures,I.nominal_file.pin)&&eq(I.api.nominal.pin,I.nominal_file.pin));
 ck("three_new_definition_names",eq(T.new_definition_names,["StrictLateZeroRunData","ActualStrictZeroRunAncestry","FullHeadElevenStrictZeroRunCases"]));
 for(const n of T.new_definition_names){
  const d=R.defFrom(I.source.raw,n);
  ck("new_complete_definition:"+n,eq(d.params,T.definitions[n].params)&&eq(d.ast,T.definitions[n].ast));
  ck("new_definition_origin:"+n,eq(T.definition_origins[n].pin,I.source.pin));
 }
 for(const n of ["LateZeroRunData","ActualLateZeroRunAncestry","FullHeadElevenLateZeroRunCases"]){
  const d=R.defFrom(I.late_source.raw,n);
  ck("direct_parent_template:"+n,eq(d.params,T.definitions[n].params)&&eq(d.ast,T.definitions[n].ast));
 }
 const inherited=Object.keys(T.definitions).filter(n=>!T.new_definition_names.includes(n)&&!["LateZeroRunData","ActualLateZeroRunAncestry","FullHeadElevenLateZeroRunCases"].includes(n));
 ck("all_36_other_inherited_templates_exact",inherited.length===36&&inherited.every(n=>eq(T.definitions[n],I.parent_types.definitions[n])));
 ck("removed_descendant_aliases",["ZeroDeparturePort","ZeroDepartureCore","HeadElevenZeroDepartureProfiled","FullHeadElevenZeroDepartureCases"].every(n=>!T.definitions[n]));
 const names=[...I.source.raw.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 ck("complete_13_declarations",names.length===13,names);
 ck("four_public_names",eq([...I.source.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]),T.interfaces.map(x=>x.name)));
 ck("four_literal_names",eq([...I.audit.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]),T.interfaces.map(x=>x.literal)));
 for(const spec of T.interfaces){
  const s=R.declaration(I.source.raw,spec.name),a=R.declaration(I.audit.raw,spec.literal);
  ck("ordered_input_names:"+spec.name,eq(s.groups.map(g=>g.name),a.groups.map(g=>g.name)));
  ck("direct_literal_application:"+spec.name,a.body==="by\n  exact "+ns+"."+spec.name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
 }
 ck("source_eight_outputs",eq(I.source.raw.match(/^#(?:check|print axioms) .+$/gm),T.interfaces.flatMap(x=>["#check "+ns+"."+x.name,"#print axioms "+ns+"."+x.name])));
 ck("audit_eight_outputs",eq(I.audit.raw.match(/^#(?:check|print axioms) .+$/gm),T.interfaces.flatMap(x=>["#check "+ns+"LiteralAudit."+x.literal,"#print axioms "+ns+"LiteralAudit."+x.literal])));
 ck("sole_parent_import",eq(I.source.raw.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenZeroRunLateCore"]));
 ck("sole_literal_import",eq(I.audit.raw.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenZeroRunStrictWidthCore"]));
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 8000000"];
 ck("source_parent_options_exact",eq(I.source.raw.match(/^set_option .+$/gm),options)&&eq(I.late_source.raw.match(/^set_option .+$/gm),options));
 ck("literal_options_exact",eq(I.audit.raw.match(/^set_option .+$/gm),options));
 ck("no_axiom_escape_or_native_decision",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b|Lean\.PrivateName|#eval/.test(I.source.raw+"\n"+I.audit.raw));
 for(const n of ["even_half_prefix_complete","earlier_zero_prefix_even"]){
  const a=R.declaration(I.source.raw,n),b=R.declaration(I.late_source.raw,n);
  ck("zero_credit_copy_header:"+n,a.header===b.header);
  ck("zero_credit_copy_body:"+n,a.body===b.body);
 }
 const body=n=>R.declaration(I.source.raw,n).body;
 const scalar=body("even_output_zero_boundary");
 ck("boundary_smallness_from_actual_backward_quotient",scalar.includes("have sumSmall : x+h<10 := by omega")&&scalar.includes("have xSmall : x<10 := by omega"));
 ck("boundary_parity_uses_bit_after_remainder_normalization",scalar.includes("rw [Nat.mod_eq_of_lt xSmall,Nat.mod_eq_of_lt sumSmall] at even")&&scalar.includes("have zero : h=0 := by omega"));
 const prefix=body("flat_even_prefix_carries");
 ck("prefix_actual_induction",prefix.includes("induction i with")&&prefix.includes("have prior := ih (by omega)"));
 ck("prefix_initial_paired_zero",prefix.includes("exact ⟨rfl,by simpa only [Nat.sub_zero] using flat⟩"));
 ck("prefix_current_width_derived",prefix.includes("have inWidth : i<N := by omega"));
 ck("prefix_original_folded_transition",prefix.includes("folded_carry_transition q N i inWidth admissible.2.2.2.1"));
 ck("prefix_backward_zero_same_reflected_boundary",prefix.includes("rw [prior.2] at row")&&prefix.includes("exact row.symm"));
 ck("prefix_physical_even_image",prefix.includes("have row := prefixEven i before")&&prefix.includes("folded_emission_no_overflow q N i inWidth"));
 ck("prefix_reflected_bit_derived",prefix.includes("carry_bounded q N admissible.2.2.1"));
 ck("prefix_next_low_zero",prefix.includes("rw [prior.1,Nat.add_zero,quotient] at row"));
 ck("prefix_next_reflection_same_index",prefix.includes("have index : N-(i+1)=N-1-i := by omega"));
 const mid=body("flat_even_strict_half_middle");
 ck("centre_same_two_boundaries",mid.includes("flat_even_prefix_carries q N b")&&mid.includes("prefixEven b (Nat.le_refl b)"));
 ck("centre_even_width_identity",mid.includes("have index : N-1-b=b+1 := by omega"));
 ck("centre_backward_quotient_zero",mid.includes("have backward : (q b+carry q (b+1))/10=0"));
 ck("centre_smallness_and_actual_forward_carry",mid.includes("have small : q b<10 := by omega")&&mid.includes("row.trans (Nat.div_eq_of_lt small)"));
 ck("centre_exact_flat_image",mid.includes("folded_emission_no_overflow q N b")&&mid.includes("rw [pair.1,index,middleCarry,Nat.add_zero] at row"));
 const actual=body("actual_even_half_prefix_high_head_palindrome");
 ck("actual_predecessor_same_positive_clock",actual.includes("previous_columns t N d positive canonical"));
 ck("actual_q_is_column_sum",actual.includes("let q := columnSum p K")&&actual.includes("canonical_admissible (orbit 196 (t-1)) p K previous"));
 ck("high_head_forces_flat_actual_predecessor",actual.includes("folded_emission_overflow q K 0 admissible.1 grow")&&actual.includes("have bounded := Nat.mod_lt (q 0)"));
 ck("high_head_original_physical_output",actual.includes("have image : nextColumns q K 0=columnSum d N 0 := physical 0 canonical.1"));
 ck("two_argument_nextWidth_application",actual.includes("have imageWidth : nextWidth q K=N := physicalWidth")&&!actual.includes("nextWidth q K K"));
 ck("actual_width_preserves_original_N",actual.includes("subst K")&&!actual.includes("subst N"));
 ck("actual_prefix_exact_physical_map",actual.includes("have image : nextColumns q N i=columnSum d N i := physical i (by omega)"));
 ck("actual_centre_exact_physical_map",actual.includes("have image : nextColumns q N b=columnSum d N b := physical b (by omega)"));
 ck("actual_alleven_complete_half",actual.includes("even_half_prefix_complete (columnSum d N) N (b+1)")&&actual.includes("have centre : i=b := by omega"));
 ck("accepted_actual_high_even_palindrome_called_once",(actual.match(/actual_even_high_head_palindrome/g)||[]).length===1);
 const strict=R.defFrom(I.source.raw,"StrictLateZeroRunData"),old=R.defFrom(I.late_source.raw,"LateZeroRunData");
 const flat=s=>s.replace(/\s+/g,"");
 ck("strict_data_whole_same_ef_parent_prefix",flat(strict.raw.body).startsWith(flat(old.raw.body)+"∧"));
 ck("strict_data_appends_width10_or_same_nine",strict.raw.body.includes("2*m+10≤W")&&strict.raw.body.endsWith("EarlierRunWord 14 9 m)"));
 ck("strict_data_retains_old_width9",strict.raw.body.includes("2*m+9≤W"));
 const bridge=body("same_strict_late_data");
 ck("same_parent_witnesses_selected_once",(bridge.match(/:= parent\.2/g)||[]).length===1&&bridge.includes("time,room,e,f,eCanonical,fCanonical"));
 ck("same_zero_case_old_lower_bound",bridge.includes("rcases remaining with ⟨zero,lower⟩ | nine"));
 ck("same_equality_case_derived",bridge.includes("have minimal : W=2*m+9 := by omega"));
 ck("same_earlier_width_even",bridge.includes("have width : W-1=2*(m+3)+2 := by omega"));
 ck("same_earlier_positive_time_internal",bridge.includes("(t-2) (W-1) (m+3) f (by omega) fCanonical width high prefixEven"));
 ck("same_first_hit_excludes_earlier_palindrome",bridge.includes("first (t-2) (Nat.sub_le _ _) forced.2"));
 ck("same_all_old_fields_and_new_remaining",bridge.includes("ePrefix,rows,eWidth,fWidth,firstMap,secondMap,remaining,strongRemaining"));
 const endpoint=R.declaration(I.source.raw,"actual_unfinished_zero_run_strict_width"),parent=R.declaration(I.late_source.raw,"actual_unfinished_zero_run_late_first_hit");
 ck("actual_all_ten_original_inputs_exact",eq(endpoint.groups,parent.groups));
 ck("actual_parent_called_once",(endpoint.body.match(/actual_unfinished_zero_run_late_first_hit/g)||[]).length===1);
 ck("actual_whole_parent_retained",body("ActualStrictZeroRunAncestry")==="ActualLateZeroRunAncestry t W m d ∧ StrictLateZeroRunData t W m d");
 const global=R.declaration(I.source.raw,"first_hit_full_head_eleven_strict_zero_run_cases"),gp=R.declaration(I.late_source.raw,"first_hit_full_head_eleven_late_zero_run_cases");
 ck("global_all_seven_original_inputs_exact",eq(global.groups,gp.groups));
 ck("global_full_parent_and_same_selected_witness",body("FullHeadElevenStrictZeroRunCases").startsWith("FullHeadElevenLateZeroRunCases t L d ∧")&&global.body.includes("parent.2 W g e incoming grow profile m positive fit pattern"));
 ck("global_history_restricted_without_new_guard",global.body.includes("exact first s (Nat.le_trans before (Nat.sub_le _ _)) hp"));
 ck("global_same_actual_t_minus_three",global.body.includes("same_strict_late_data (t-3) W m g ancestry earlierFirst"));
 ck("iff_accepted_first_hit_reduction",body(T.interfaces[3].name).includes("exists_first_hit_canonical_of_not_conjecture notConjecture"));
 ck("iff_reverse_uses_same_palindrome",body(T.interfaces[3].name).includes("exact conjecture (t+1) palindrome"));
 ck("no_minimal_terminal_import_or_call",!I.source.raw.includes("MinimalTerminal")&&!I.source.raw.includes("same_profiled_head_eleven_minimal_terminal"));
 ck("no_new_enumeration_or_orbit_screen",!I.source.raw.includes("Fin ")&&!I.source.raw.includes("prefixPredecessors")&&!I.source.raw.includes("List.flatMap"));
 ck("generator_current_whole_audit",new Function(I.generator.raw+";return buildStrictWidthLiteral;")()(I.source.raw,T)===I.audit.raw);
 return rows;
}
