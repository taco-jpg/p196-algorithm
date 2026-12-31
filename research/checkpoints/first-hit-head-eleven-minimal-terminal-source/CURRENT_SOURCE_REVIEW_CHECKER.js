function peerMinimalTerminal(I){
 const U=I.readerInputs,R=Function(U.reader.text+";return makeTypeReader();")();
 const nat=Function(U.explicit_nat_binders.text+";return nat;")();
 const aliases=Function("return ("+U.zero_argument_alias.text+");")();
 const T=I.types,P=I.parentTypes,normal=R.normalizer(T.definitions),N=a=>normal(nat(aliases(a)));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ck(id,pass){checks.push({id,pass:!!pass});if(I.observe)I.observe(checks);}
 function d(s,n){return R.declaration(s,n);}
 function ws(s){return R.strip(s).replace(/\s+/g," ").trim();}
 function rawDecl(raw,name){
  const s=R.strip(raw),re=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m"),m=re.exec(s);
  if(!m)throw Error("missing declaration "+name);
  const q=s.indexOf(":=",m.index),rest=s.slice(q+2);
  const end=/^(?:(?:private )?(?:theorem|def|abbrev|structure|lemma)\s|#(?:check|print)|end\s)/m.exec(rest);
  return {header:s.slice(m.index,q).trim(),body:rest.slice(0,end?end.index:rest.length).trim()};
 }
 function ands(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...ands(a[3])]:[a];}
 function exbody(a){while(a[0]==="bind"&&a[1]==="∃")a=a[4];return a;}
 function subst(a,name,value){if(!Array.isArray(a))return a;if(a[0]==="id"&&a[1]===name)return value;if(a[0]==="bind"&&a[2]===name)return a;return a.map(x=>Array.isArray(x)?subst(x,name,value):x);}
 const S=I.source,A=I.audit,ns="P196.Research.OneEightLow111FirstHitHeadElevenMinimalTerminal",ans=ns+"LiteralAudit";
 ck("frozen_source_identity",eq(I.fingerprint(S),I.descriptor.source));
 ck("frozen_full_identity",eq(I.fingerprint(A),I.descriptor.full_literal));
 ck("descriptor_type_identity",eq(I.fingerprint(I.typesText),I.descriptor.complete_type_inputs));
 ck("current_API_identity",eq(I.fingerprint(I.apisText),I.descriptor.api_inputs));
 ck("sole_ZeroDeparture_import",eq(S.match(/^import .*$/gm),["import OneEightLow111FirstHitHeadElevenZeroDepartureCore"]));
 ck("literal_import_exact_module",eq(A.match(/^import .*$/gm),["import OneEightLow111FirstHitHeadElevenMinimalTerminalCore"]));
 ck("public_three_inventory",eq((S.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.name)));
 ck("literal_three_inventory",eq((A.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.literal)));
 const out=[],aout=[];
 for(const it of T.interfaces){
  const s=d(S,it.name),a=d(A,it.literal);
  ck(it.name+".original_arity",s.groups.length===it.arity&&a.groups.length===it.arity);
  for(let k=0;k<s.groups.length;k++)ck(it.name+".complete_binder."+k,s.groups[k].name===a.groups[k].name&&eq(N(s.groups[k].ast),N(a.groups[k].ast)));
  ck(it.name+".entire_literal_result",eq(N(s.resultAst),N(a.resultAst)));
  ck(it.name+".exact_literal_application",a.body==="by\n  exact "+ns+"."+it.name+(s.groups.length?" "+s.groups.map(x=>x.name).join(" "):""));
  out.push("#check "+ns+"."+it.name,"#print axioms "+ns+"."+it.name);
  aout.push("#check "+ans+"."+it.literal,"#print axioms "+ans+"."+it.literal);
 }
 ck("six_source_outputs_exact_order",eq(S.match(/^#(?:check|print axioms) .*$/gm),out));
 ck("six_full_outputs_exact_order",eq(A.match(/^#(?:check|print axioms) .*$/gm),aout));
 ck("source_options_match_parent",eq(S.match(/^set_option .*$/gm),I.departure_source.match(/^set_option .*$/gm)));
 ck("audit_options_match_source",eq(S.match(/^set_option .*$/gm),A.match(/^set_option .*$/gm)));
 ck("no_bypass_or_opaque_constant",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque)\s/m.test(R.strip(S)+"\n"+R.strip(A)));
 ck("no_native_or_inverse_command",!/^#eval|\b(?:prefixPredecessors|overflowPred|noOverflowPred)\b/m.test(R.strip(S)));
 ck("all_forty_seven_definitions_and_origins",Object.keys(T.definitions).length===47&&Object.keys(T.definition_origins).length===47);
 ck("new_four_definitions_exact",eq(T.new_definition_names,["MinimalTerminalCentre","MinimalTerminalLateData","HeadElevenMinimalTerminalProfiled","FullHeadElevenMinimalTerminalCases"]));
 for(const [name,def]of Object.entries(P.definitions))ck("inherited_complete_definition."+name,eq(def.params,T.definitions[name]?.params)&&eq(def.ast,T.definitions[name]?.ast));
 for(const name of T.new_definition_names){const x=R.defFrom(S,name);ck("new_complete_definition."+name,eq(x.params,T.definitions[name].params)&&eq(nat(x.ast),T.definitions[name].ast));}
 ck("all_47_definition_origin_pins",Object.keys(T.definitions).every(n=>eq(T.definition_origins[n]?.pin,T.new_definition_names.includes(n)?I.descriptor.source:P.definition_origins[n]?.pin)));
 ck("reader_exact_retained_utility",T.reader.text===U.reader.text);
 ck("nominal_structure_input_exact",eq(I.apis.nominal.content,I.nominal));
 for(const name of ["NongrowthRun","ProfiledRun","FullProfiledRun","TerminalGuard"])ck("nominal_type_not_replaced."+name,eq(T.definitions[name],P.definitions[name]));
 const reached=new Set();
 function walk(a){if(!Array.isArray(a))return;if(a[0]==="id"&&T.definitions[a[1]]&&!reached.has(a[1])){reached.add(a[1]);walk(T.definitions[a[1]].ast);}for(const x of a)if(Array.isArray(x))walk(x);}
 for(const it of T.interfaces){const q=d(S,it.name);q.groups.forEach(x=>walk(aliases(nat(x.ast))));walk(aliases(nat(q.resultAst)));}
 ck("complete_reached_closure",reached.size===44&&eq(Object.keys(T.definitions).filter(x=>!reached.has(x)).sort(),["NongrowthRun","ProfiledRun","TerminalGuard"].sort()));
 const selected=d(S,T.interfaces[0].name),global=d(S,T.interfaces[1].name);
 const oldSelected=d(I.departure_source,"same_profiled_head_eleven_zero_departure"),oldGlobal=d(I.departure_source,"first_hit_full_head_eleven_zero_departure_cases");
 ck("unchanged_selected_nine_callers",eq(selected.groups.map(x=>[x.name,N(x.ast)]),oldSelected.groups.map(x=>[x.name,N(x.ast)])));
 ck("unchanged_global_seven_callers",eq(global.groups.map(x=>[x.name,N(x.ast)]),oldGlobal.groups.map(x=>[x.name,N(x.ast)])));
 const selectedDef=R.defFrom(S,"HeadElevenMinimalTerminalProfiled").ast;
 const selectedNorm=N(selectedDef);
 ck("complete_selected_parent_first_conjunct",eq(selectedNorm[2],N(R.parse("HeadElevenZeroDepartureProfiled t L W d e g"))));
 const globalDef=R.defFrom(S,"FullHeadElevenMinimalTerminalCases").ast;
 ck("complete_global_parent_first_conjunct",eq(N(globalDef[2]),N(R.parse("FullHeadElevenZeroDepartureCases t L d"))));
 const centre=R.parse("let C := nextColumns B L\nlet D := nextColumns C L\nc=b+1 ∧ Q (b+1)=16 ∧ B (b+1)=6 ∧ C (b+1)=13 ∧ D (b+1)=7 ∧ carry Q (b+1)=0 ∧ carry Q ((b+1)+1)=1 ∧ carry B (b+1)=1 ∧ carry B ((b+1)+1)=0 ∧ carry C (b+1)=0 ∧ carry C ((b+1)+1)=1");
 ck("exact_centre_five_values_six_carries",eq(N(R.defFrom(S,"MinimalTerminalCentre").ast),N(centre)));
 let late=subst(R.defFrom(I.late_source,"LateZeroRunData").ast,"m",R.parse("b-3"));
 const current=R.defFrom(S,"MinimalTerminalLateData").ast;
 ck("same_late_time",eq(N(late[2]),N(current[2])));
 ck("same_late_room",eq(N(late[3][2]),N(current[3][2])));
 const oldFields=ands(exbody(late[3][3])),newFields=ands(exbody(current[3][3]));
 ck("same_earlier_witness_field_counts",oldFields.length===13&&newFields.length===17);
 for(let k=0;k<oldFields.length;k++)ck("same_earlier_field."+k,eq(N(oldFields[k]),N(newFields[k])));
 const extra=[
  "columnSum e W (b+1)=18",
  "columnSum f (W-1) b=9 ∨ columnSum f (W-1) b=18",
  "columnSum f (W-1) (b+1)=columnSum f (W-1) b",
  "wordPrefix (columnSum f (W-1)) ((b-3)+3)=EarlierRunWord 14 0 (b-3) → columnSum f (W-1) b=9"
 ];
 for(let k=0;k<extra.length;k++)ck("same_earlier_new_field."+k,eq(N(newFields[13+k]),N(R.parse(extra[k]))));
 for(const a of I.apis.rows){
  const raw=rawDecl(I[a.source_key],a.name);
  ck("original_API_header."+a.name,ws(raw.header)===ws(a.header));
  if(a.kind==="def")ck("original_API_body."+a.name,eq(nat(R.parse(raw.body)),nat(R.parse(R.strip(a.body)))));
  else if(a.body!==null)ck("original_API_proof_body."+a.name,ws(raw.body)===ws(a.body));
 }
 for(const c of I.apis.copies){
  const candidate=rawDecl(S,c.name),original=rawDecl(I[c.source_key],c.name);
  ck("zero_credit_original_copy."+c.name,ws(candidate.header+" := "+candidate.body)===ws(original.header+" := "+original.body)&&c.credit===0);
 }
 let original=S;
 for(const x of [...I.delta.edits].reverse()){
  ck("prefreeze_unique_current_span."+I.delta.edits.indexOf(x),original.split(x.after).length===2);
  original=original.replace(x.after,x.before);
 }
 ck("prefreeze_whole_inverse",eq(I.fingerprint(original),I.delta.original_unreviewed_draft));
 let forward=original;for(const x of I.delta.edits)forward=forward.replace(x.before,x.after);
 ck("prefreeze_whole_forward",forward===S);
 ck("prefreeze_full_audit_unchanged",eq(I.fingerprint(A),I.delta.full_literal_unchanged));
 const physical=d(S,"minimal_terminal_physical").body;
 ck("terminal_port_same_core",physical.includes("ports.2 rfl")&&physical.includes("qLowOut")&&physical.includes("qHighIn"));
 ck("three_actual_reflected_indices",["b+1=W-1-(b+1)","W-1-b=(b+1)+1","L-1-(b+1)=(b+1)+1"].every(x=>physical.includes(x)));
 ck("centre_Q_quotient_uses_actual_low_out",physical.includes("rw [qLowOut,Nat.add_zero,qHigh] at row"));
 ck("centre_Q_original_self_parity",physical.includes("qAdmissible.2.2.2.2 (b+1) qMiddleInside qCentre"));
 ck("growing_centre_delay_uses_b_nine_and_high_one",physical.includes("folded_delay_update Q W b bInside")&&physical.includes("rw [qNine,qHighIn] at row"));
 ck("growing_centre_fullmap_same_B",physical.includes("(physical (b+1) middleInside).symm.trans row"));
 ck("first_C_actual_flat_symmetry",physical.includes("admissible_next B L bAdmissible")&&physical.includes("simpa only [nextWidth,flatB,if_pos] using next")&&physical.includes("first_high_le_reflection C L c"));
 ck("flat_middle_indices_for_B_and_C",physical.includes("folded_emission_no_overflow B L (b+1)")&&physical.includes("folded_emission_no_overflow C L (b+1)")&&physical.includes("middleReflection"));
 ck("C_low_uses_actual_previous_column",physical.includes("have cBeforeSmall : C b≤2")&&physical.includes("folded_carry_transition C L b firstB.1"));
 ck("D_small_is_caller_field",physical.includes("have low : D (b+1)≤9 := smallD (b+1) middleInside"));
 ck("Q_sixteen_uses_both_high_and_small",physical.includes("qBound qEven qQuotient highScalar smallScalar"));
 ck("all_six_carries_returned_same_witness",physical.includes("⟨cIndex,sixteen,six,thirteen,seven,qLowOut,qHigh,bLow,bHigh,cLow,cHighCarry⟩"));
 const prior=d(S,"previous_flat_middle").body;
 ck("same_previous_zero_determines_low_b",prior.includes("zero_successor_carry P W (b-1)"));
 ck("same_odd_centre_scalar_equation",prior.includes("rw [centreIndex] at emitted")&&prior.includes("odd_middle_sixteen_preimage"));
 ck("eight_branch_conflicts_with_same_Q_b_nine",prior.includes("Q b=P b%10+P b%10")&&prior.includes("rw [qNine] at atB"));
 const pair=d(S,"previous_growing_middle_pair").body;
 ck("same_even_predecessor_width_and_pair",pair.includes("W-1-1-b=b+1")&&pair.includes("have symmetric : F (b+1)=F b"));
 ck("same_delayed_middle_emission",pair.includes("folded_delay_update F (W-1) b")&&pair.includes("folded_emission_overflow F (W-1) (b+1)")&&pair.includes("rw [symmetric,delay] at emitted"));
 ck("paired_scalar_uses_actual_quotient",pair.includes("(folded_carry_transition F (W-1) b")&&pair.includes("bit quotient row"));
 const ancestor=d(S,"same_minimal_terminal_earlier_ancestry").body;
 ck("same_parent_e_f_destructed_once",ancestor.includes("eWidth,fWidth,firstMap,secondMap,remaining⟩ := parent.2"));
 ck("same_parent_maps_applied",ancestor.includes("pAdmissible eFlat secondMap")&&ancestor.includes("fGrow firstMap"));
 ck("same_zero_prefix_all_even_only_after_eighteen",ancestor.includes("fAdmissible five minimal zeroPattern eighteen"));
 ck("existing_actual_palindrome_API_exact_clock",ancestor.includes("actual_even_high_head_palindrome\n        (t-2) (W-1) f (by omega) fCanonical allEven high"));
 ck("same_first_hit_bound_consumed",ancestor.includes("first (t-2) (Nat.sub_le _ _) palindrome"));
 ck("all_original_ancestors_reconstructed",ancestor.includes("ePrefix,rows,eWidth,fWidth,firstMap,secondMap,remaining,\n    middle.1,pair.1,pair.2,zeroNine"));
 ck("selected_complete_parent_preserved_in_term",selected.body.includes("refine ⟨parent,?_⟩"));
 ck("selected_caller_final_small_exact",selected.body.includes("have low := profile.profiled.final_low")&&selected.body.includes("simpa only [nextWidth,flatB,if_pos] using low"));
 ck("global_same_terminal_index_substitution",global.body.includes("subst j")&&global.body.includes("physical.2 b c b firstB firstC before core rfl minimal"));
 ck("global_same_late_witness_parent",global.body.includes("(parent.2 W g e incoming grow profile).2 b b core"));
 ck("global_original_first_time_restriction",global.body.includes("Nat.le_trans beforeTime (Nat.sub_le _ _)"));
 ck("global_both_late_and_new_result_retained",global.body.includes("⟨late,same_minimal_terminal_earlier_ancestry (t-3) W b g"));
 ck("conjecture_equivalence_exact_first_hit_supplier",d(S,T.interfaces[2].name).body.includes("exists_first_hit_canonical_of_not_conjecture notConjecture"));
 ck("no_conditional_guard_added_to_global_callers",global.groups.length===7&&!global.groups.some(g=>["b","c","j","minimal","terminal"].includes(g.name)));
 ck("author_suite_not_invoked",I.authorSuiteRun===false);
 return {schema:"p196-minimal-terminal-independent-current-peer-comparisons-v1",reviewer:"/root/audit_existing",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,reached:[...reached],unreached:Object.keys(T.definitions).filter(x=>!reached.has(x))};
}
