function reviewNineHighBoundary(I){
 const T=I.types,R=Function(T.reader.text+";return makeTypeReader();")();
 const nat=Function(T.explicit_nat_binders.text+";return nat;")();
 const aliases=Function(T.zero_argument_alias.text+";return aliases;")();
 const normal=R.normalizer(T.definitions),N=a=>normal(nat(aliases(a)));
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ck(id,pass){checks.push({id,pass:!!pass});if(I.observe)I.observe(checks);}
 function dec(s,n){return R.declaration(s,n);}
 function ands(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...ands(a[3])]:[a];}
 function existsBody(a){while(a[0]==="bind"&&a[1]==="∃")a=a[4];return a;}
 function expected(a,text){return equal(N(a),N(R.parse(text)));}
 function header(raw,name){const s=R.strip(raw),m=new RegExp("^(?:private )?theorem\\s+"+name+"\\b","m").exec(s);if(!m)throw Error(name);return s.slice(m.index,s.indexOf(":=",m.index));}
 const S=I.source,A=I.audit,P=I.parent;
 const ns="Direct196Nongrowth.FirstHitElevenNineHighBoundary",ans=ns+"LiteralAudit";
 ck("source_current_exact_pin",equal(I.fingerprint(S),T.source));
 ck("literal_current_exact_pin",equal(I.fingerprint(A),T.audit));
 ck("one_direct_parent_import",equal(S.match(/^import .*$/gm),["import Actual196FirstHitElevenNineDepartureCore"]));
 ck("literal_import_matches_actual_leaf",A.startsWith("import Actual196FirstHitElevenNineHighBoundaryCore\n"));
 ck("complete_public_inventory",equal((S.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.name)));
 ck("complete_literal_inventory",equal((A.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.literal)));
 const sq=[],aq=[];
 for(const it of T.interfaces){
  const s=dec(S,it.name),a=dec(A,it.literal);
  ck(it.name+".all_original_binders",s.groups.length===it.arity&&a.groups.length===it.arity);
  s.groups.forEach((g,k)=>ck(it.name+".binder."+k,g.name===a.groups[k].name&&equal(N(g.ast),N(a.groups[k].ast))));
  ck(it.name+".complete_literal_result",equal(N(s.resultAst),N(a.resultAst)));
  ck(it.name+".literal_exact_application",a.body==="by\n  exact "+ns+"."+it.name+(s.groups.length?" "+s.groups.map(x=>x.name).join(" "):""));
  sq.push("#check "+ns+"."+it.name,"#print axioms "+ns+"."+it.name);
  aq.push("#check "+ans+"."+it.literal,"#print axioms "+ans+"."+it.literal);
 }
 ck("source_six_ordered_outputs",equal(S.match(/^#(?:check|print axioms) .*$/gm),sq));
 ck("audit_six_ordered_outputs",equal(A.match(/^#(?:check|print axioms) .*$/gm),aq));
 ck("source_and_audit_parent_options_exact",equal(S.match(/^set_option .*$/gm),P.match(/^set_option .*$/gm))&&equal(S.match(/^set_option .*$/gm),A.match(/^set_option .*$/gm)));
 ck("no_trust_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque)\s/m.test(R.strip(S)+"\n"+R.strip(A)));
 ck("no_enumeration_or_orbit_evaluation",!/\bFin\b|^#eval|\b(?:prefixPredecessors|overflowPred|noOverflowPred)\b/m.test(R.strip(S)));
 ck("no_omega_in_full_public_context",T.interfaces.every(it=>!/\bomega\b/.test(dec(S,it.name).body)));
 ck("original_52_templates_byte_logically_exact",Object.keys(I.parentTypes.definitions).every(n=>equal(T.definitions[n],I.parentTypes.definitions[n])));
 ck("complete_58_origins",Object.keys(T.definitions).length===58&&Object.keys(T.definition_origins).length===58);
 ck("55_reached_nominal_exceptions",T.reached_count===55&&equal(T.unused,["NongrowthRun","ProfiledRun","TerminalGuard"]));
 for(const n of T.new_definition_names){
  const d=R.defFrom(S,n);
  ck("exact_new_definition."+n,equal(d.params,T.definitions[n].params)&&equal(nat(d.ast),T.definitions[n].ast));
  ck("exact_new_defining_origin."+n,T.definition_origins[n].pin.git_blob_sha1===T.source.git_blob_sha1&&T.definition_origins[n].raw===d.raw.header+":= "+d.raw.body);
 }
 const old=dec(P,"same_profiled_fourteen_nine_departure"),sel=dec(S,T.interfaces[0].name);
 const oldGlobal=dec(P,"first_hit_full_nine_departure_cases"),global=dec(S,T.interfaces[1].name);
 ck("same_original_selected_nine_inputs",equal(sel.groups.map(x=>[x.name,N(x.ast)]),old.groups.map(x=>[x.name,N(x.ast)])));
 ck("same_original_global_seven_inputs",equal(global.groups.map(x=>[x.name,N(x.ast)]),oldGlobal.groups.map(x=>[x.name,N(x.ast)])));
 ck("complete_selected_parent_first_conjunct",expected(R.defFrom(S,"NineHighBoundaryProfiled").ast[2],"NineDepartureProfiled t L W d e g"));
 ck("complete_global_parent_first_conjunct",expected(R.defFrom(S,"FullNineHighBoundaryCases").ast[2],"FullNineDepartureCases t L d"));
 const oldFields=ands(existsBody(nat(R.defFrom(P,"NineDepartureData").ast)));
 const fields=ands(existsBody(nat(R.defFrom(S,"NineHighBoundaryData").ast)));
 ck("13_original_14_current_same_selected_fields",oldFields.length===13&&fields.length===14);
 oldFields.forEach((x,k)=>ck("retained_same_r_count_field."+k,equal(N(x),N(fields[k]))));
 ck("fourteenth_guard_no_extra_caller",expected(fields[13],"count=1 → FourteenElevenEntry r → ∀ b : Nat, ∀ c : Nat, FirstHigh (columnSum e L) L b → FirstHigh (nextColumns (columnSum e L) L) L c → b<c → (columnSum e L b=10 ∨ columnSum e L b=11 ∨ columnSum e L b=12) → NineHighBoundary (columnSum g W) (columnSum e L) W L b c"));
 const body=sel.body;
 ck("same_r_count_reconstruction",body.includes("⟨r,count,time,entry,heads,edges,selectedWidth,atMostOne,first,\n    oneResult,nineResult,thirdResult,boundaryResult,fourthResult,departureResult,?_⟩"));
 ck("derived_original_selected_departure_room",body.includes("departureResult one fourteen b c firstB firstC before high")&&body.includes("_ports,_zeros,room,_adjacent"));
 ck("same_growing_prefix_reused",body.includes("have prefix : GrowingSmallPrefix Q W b := inlet.2 before high"));
 ck("same_full_actual_map_and_width",body.includes("parent.1.1.1.1.2.2.2.1")&&body.includes("parent.1.1.1.1.2.2.2.2.1"));
 ck("same_last_B_small_guard",body.includes("rcases smallData.2.2.2.1 with zero | one"));
 ck("same_B_C_flatness",body.includes("profile.profiled.run.zero 0 (by decide)")&&body.includes("profile.profiled.run.zero 1 (by decide)"));
 ck("same_next_C_at_b_smallness",body.includes("inlet.1.1 before high")&&body.includes("nextColumns B L b≤4"));
 ck("same_original_B_ne18_projection",body.includes("(profile.profiled.three rfl i inside).2.2.2.2.2"));
 ck("new_sixfold_B12_terminal_tuple",body.includes("⟨qTwo,previous,prior,lastSmall,lowBefore,lowOne,nextZero,highZero⟩"));
 ck("strict_width_from_same_tight_centre",body.includes("strict_after_tight_exclusion W b room")&&body.includes("(centre tight).2.2.2.1"));
 ck("global_original_inputs_only",global.body.includes("intro W g e incoming grow profile")&&global.body.includes("same_profiled_fourteen_nine_high_boundary t L W d e g incoming grow profile"));
 ck("original_counterexample_equivalence",dec(S,T.interfaces[2].name).body.includes("exists_first_hit_canonical_of_not_conjecture notConjecture")&&dec(S,T.interfaces[2].name).body.includes("exact conjecture (t+1) palindrome"));
 const rawRow=dec(S,"growing_row");
 ck("growing_row_original_physical_form",expected(rawRow.resultAst,"nextColumns Q W j=(Q j+carry Q j)%10+(Q (j-1)+carry Q (W-j))%10"));
 ck("growing_row_shift_indices",rawRow.body.includes("j-1+1=j")&&rawRow.body.includes("W-1-(j-1)=W-j"));
 ck("growing_row_original_physical_APIs",rawRow.body.includes("folded_delay_update Q W (j-1)")&&rawRow.body.includes("folded_emission_overflow Q W j inside grow"));
 const scalar=dec(S,"aligned_high_scalar");
 ck("aligned_scalar_exact_ports",expected(scalar.resultAst,"(x=9 ∧ l=0 ∧ y≤1 ∧ v=9+y+h ∧ 1≤y+h ∧ h=a) ∨ (x=18 ∧ v=10 ∧ h=1 ∧ y=1+9*l)"));
 ck("aligned_scalar_correlated_reflection",scalar.header.includes("(_highPrevious : l=(y+h)/10)")&&scalar.header.includes("(_reflection : h=(x+a)/10)"));
 ck("aligned_scalar_exact_growing_row",scalar.header.includes("(_row : v=(x+l)%10+(y+h)%10)"));
 ck("aligned_scalar_no_local_decide_table",scalar.body.includes("bit_cases l lBit")&&scalar.body.includes("bit_cases h hBit")&&scalar.body.includes("bit_cases a aBit")&&!/\bdecide\b/.test(scalar.body));
 const fall=dec(S,"falling_high_scalar");
 ck("falling_scalar_full_quotient",fall.header.includes("(_reflection : (x+a)/10=0)")&&fall.header.includes("(_row : v=(x+1)%10+9)"));
 ck("falling_scalar_exact_low_output",expected(fall.resultAst,"x≤2 ∧ v=x+10"));
 const ports=dec(S,"first_high_ports").body;
 ck("last_prefix_actual_decomposition",ports.includes("have lastDecomposition : Q (b-1)")&&ports.includes("lastReduction.2.1"));
 ck("previous_prefix_same_index",ports.includes("(b-2)+1=b-1")&&ports.includes("b-1-1=b-2"));
 ck("coupled_last_reflected_indices",ports.includes("W-(b-1)=W-b+1")&&ports.includes("W-1-(b-1)=W-b"));
 ck("aligned_exception_original_dispatch",ports.includes("rcases last.2.2.2 with aligned | exception"));
 ck("aligned_mask_bound_uses_last_small",ports.includes("have mask : Q (b-1)-9*carry Q b≤1"));
 ck("same_forward_and_reflected_boundary_rows",ports.includes("(folded_carry_transition Q W b inside admissible.2.2.2.1).2")&&ports.includes("(folded_carry_transition Q W b inside admissible.2.2.2.1).1"));
 ck("high18_retains_previous_B1",ports.includes("have previousOutput : nextColumns Q W (b-1)=1"));
 ck("falling_preprevious_correlation",ports.includes("have priorTen : Q (b-2)=nextColumns Q W (b-1)+10"));
 ck("falling_fixed_original_low_high_carries",ports.includes("have lowOne : carry Q b=1")&&ports.includes("have highZero : carry Q (W-b)=0"));
 ck("falling_output_next_carry_zero",ports.includes("forward.trans (Nat.div_eq_of_lt"));
 const centre=dec(S,"minimal_high_centre").body;
 ck("minimal_same_Q_central_pair",centre.includes("W-1-b=b+1")&&centre.includes("have qSame : Q (b+1)=Q b"));
 ck("minimal_same_central_carry_index",centre.includes("W-(b+1)=b+1"));
 ck("minimal_actual_B_centre_formula",centre.includes("have bRow : B (b+1)=\n      (Q b+carry Q (b+1))%10+(Q b+carry Q (b+1))%10"));
 ck("minimal_first_C_forces_same_c",centre.includes("first_high_reflection_bound C L c")&&centre.includes("have cIndex : c=b+1"));
 ck("minimal_two_regular_ports_excluded",((centre.match(/forbidden \(b\+1\) nextL impossible/g)||[]).length===2));
 ck("minimal_falling_B_twice_Q",centre.includes("have bCentre : B (b+1)=2*Q b"));
 ck("minimal_B_le4",centre.includes("have bSmall : B (b+1)≤4"));
 ck("minimal_C_self_reflection",centre.includes("L-1-(b+1)=b+1")&&centre.includes("have cRow : C (b+1)=2*(B (b+1)+carry B (b+1))"));
 ck("minimal_high_C_forces_B4_Q2",centre.includes("have bFour : B (b+1)=4")&&centre.includes("have qTwo : Q b=2")&&centre.includes("have bTwelve : B b=12"));
 ck("minimal_C10_D0_actual_flat_maps",centre.includes("have cTen : C (b+1)=10")&&centre.includes("have dZero : D (b+1)=0")&&centre.includes("folded_emission_no_overflow C L"));
 ck("minimal_complete_carry_tuple",centre.includes("lowOne,nextZero,qAfter,bLow,bAfter,cLow,cAfter"));
 const copied=dec(S,"first_high_reflection_bound"),oldCopy=dec(P,"first_high_reflection_bound");
 ck("one_exact_original_reflection_helper_zero_credit",copied.header===oldCopy.header&&copied.body===oldCopy.body);
 const retained=R.defFrom(I.growing,"GrowingSmallPrefix");
 ck("whole_original_growing_prefix_definition",equal(nat(retained.ast),T.definitions.GrowingSmallPrefix.ast)&&equal(retained.params,T.definitions.GrowingSmallPrefix.params));
 for(const h of I.apis.headers)ck("exact_called_original_API."+h.name,header(I[h.input],h.name)===h.header);
 const reached=new Set();function walk(a){if(!Array.isArray(a))return;if(a[0]==="id"&&T.definitions[a[1]]&&!reached.has(a[1])){reached.add(a[1]);walk(T.definitions[a[1]].ast);}for(const v of a)if(Array.isArray(v))walk(v);}
 for(const it of T.interfaces){const d=dec(S,it.name);d.groups.forEach(g=>walk(aliases(nat(g.ast))));walk(aliases(nat(d.resultAst)));}
 ck("actual_complete_type_reachability",equal([...reached],T.reached));
 return{schema:"p196-nine-high-boundary-current-author-comparisons-v1",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
