function reviewNineDeparture(I){
 const T=I.types,R=Function(T.reader.text+";return makeTypeReader();")();
 const nat=Function(T.explicit_nat_binders.text+";return nat;")();
 const aliases=Function("return ("+T.zero_argument_alias.text+");")();
 const normal=R.normalizer(T.definitions),N=a=>normal(nat(aliases(a)));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ck(id,pass){const row={id,pass:!!pass};checks.push(row);if(I.observe)I.observe(checks);}
 function dec(s,n){return R.declaration(s,n);}
 function ands(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...ands(a[3])]:[a];}
 function existsBody(a){while(a[0]==="bind"&&a[1]==="∃")a=a[4];return a;}
 function proj(a,path){for(const p of path){if(a[0]!=="op"||a[1]!=="∧")throw Error("projection "+path);a=a[p==="1"?2:3];}return a;}
 function header(raw,name){const s=R.strip(raw),m=new RegExp("^(?:private )?theorem\\s+"+name+"\\b","m").exec(s);if(!m)throw Error(name);return s.slice(m.index,s.indexOf(":=",m.index));}
 const S=I.source,A=I.audit,P=I.parent,ns="Direct196Nongrowth.FirstHitElevenNineDeparture",ans=ns+"LiteralAudit";
 ck("source_exact_pin",eq(I.fingerprint(S),T.source));
 ck("audit_exact_pin",eq(I.fingerprint(A),T.audit));
 ck("sole_direct_parent_import",eq(S.match(/^import .*$/gm),["import Actual196FirstHitElevenFourteenFourthCore"]));
 ck("audit_exact_leaf_import",A.startsWith("import Actual196FirstHitElevenNineDepartureCore\n"));
 ck("source_public_inventory",eq((S.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.name)));
 ck("literal_public_inventory",eq((A.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.literal)));
 const queries=[],auditQueries=[];
 for(const it of T.interfaces){
  const s=dec(S,it.name),a=dec(A,it.literal);
  ck(it.name+".complete_arity",s.groups.length===it.arity&&a.groups.length===it.arity);
  for(let k=0;k<s.groups.length;k++)ck(it.name+".binder."+k,s.groups[k].name===a.groups[k].name&&eq(N(s.groups[k].ast),N(a.groups[k].ast)));
  ck(it.name+".full_literal_result",eq(N(s.resultAst),N(a.resultAst)));
  ck(it.name+".literal_application",a.body==="by\n  exact "+ns+"."+it.name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
  queries.push("#check "+ns+"."+it.name,"#print axioms "+ns+"."+it.name);
  auditQueries.push("#check "+ans+"."+it.literal,"#print axioms "+ans+"."+it.literal);
 }
 ck("six_ordered_source_queries",eq(S.match(/^#(?:check|print axioms) .*$/gm),queries));
 ck("six_ordered_literal_queries",eq(A.match(/^#(?:check|print axioms) .*$/gm),auditQueries));
 ck("parent_options_unchanged",eq(S.match(/^set_option .*$/gm),P.match(/^set_option .*$/gm))&&eq(S.match(/^set_option .*$/gm),A.match(/^set_option .*$/gm)));
 ck("no_proof_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque)\s/m.test(R.strip(S)+"\n"+R.strip(A)));
 ck("no_table_or_orbit_evaluation",!/\bFin\b|\b(?:prefixPredecessors|overflowPred|noOverflowPred)\b|^#eval/m.test(R.strip(S)));
 ck("all_fifty_two_type_origins",Object.keys(T.definitions).length===52&&Object.keys(T.definition_origins).length===52);
 ck("forty_nine_reached_nominal_exceptions",T.reached_count===49&&eq(T.unused,["NongrowthRun","ProfiledRun","TerminalGuard"]));
 for(const n of T.new_definition_names){const d=R.defFrom(S,n);ck("new_complete_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));}
 for(const n of ["FourteenFourthData","FourteenFourthProfiled","FullFourteenFourthCases"]){const d=R.defFrom(P,n);ck("parent_complete_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));}
 const selected=dec(S,T.interfaces[0].name),global=dec(S,T.interfaces[1].name);
 const oldSelected=dec(P,"same_profiled_fourteen_return_fourth"),oldGlobal=dec(P,"first_hit_full_fourteen_fourth_cases");
 ck("original_selected_nine_inputs",eq(selected.groups.map(g=>[g.name,N(g.ast)]),oldSelected.groups.map(g=>[g.name,N(g.ast)])));
 ck("original_global_seven_inputs",eq(global.groups.map(g=>[g.name,N(g.ast)]),oldGlobal.groups.map(g=>[g.name,N(g.ast)])));
 ck("whole_selected_parent_retained",eq(N(R.defFrom(S,"NineDepartureProfiled").ast[2]),N(R.parse("FourteenFourthProfiled t L W d e g"))));
 ck("whole_global_parent_retained",eq(N(R.defFrom(S,"FullNineDepartureCases").ast[2]),N(R.parse("FullFourteenFourthCases t L d"))));
 const oldFields=ands(existsBody(nat(R.defFrom(P,"FourteenFourthData").ast))),newFields=ands(existsBody(nat(R.defFrom(S,"NineDepartureData").ast)));
 ck("same_r_count_twelve_old_thirteen_new_fields",oldFields.length===12&&newFields.length===13);
 for(let k=0;k<oldFields.length;k++)ck("same_witness_field."+k,eq(N(oldFields[k]),N(newFields[k])));
 const extra=R.parse("count=1 → FourteenElevenEntry r → ∀ b : Nat, ∀ c : Nat, FirstHigh (columnSum e L) L b → FirstHigh (nextColumns (columnSum e L) L) L c → b<c → (columnSum e L b=10 ∨ columnSum e L b=11 ∨ columnSum e L b=12) → NineDeparture (columnSum g W) (columnSum e L) W b");
 ck("new_guard_uses_same_count_r_b_c",eq(N(newFields[12]),N(extra)));
 const exactDeparture=R.parse("∃ j : Nat, 4≤j ∧ j<b ∧ j<W ∧ Q j≠9 ∧ (∀ i : Nat, 1≤i → i<j → Q i=9) ∧ (∀ i : Nat, 1≤i → i≤j+1 → carry Q i=1) ∧ carry Q (W-j)=1 ∧ ((Q j=10 ∧ B j=1) ∨ (Q j=11 ∧ B j=2)) ∧ (∀ i : Nat, 2≤i → i<j → B i=0) ∧ 2*b+2≤W ∧ (j+1=b → Q j=10 ∧ B j=1 ∧ Q b=18 ∧ B b=10 ∧ carry Q b=1 ∧ carry Q (b+1)=1 ∧ carry Q (W-b)=1 ∧ 2*b+3≤W)");
 ck("exact_strict_departure_and_adjacent_contract",eq(N(R.defFrom(S,"NineDeparture").ast),N(exactDeparture)));
 const parentType=N(R.parse("FourteenFourthProfiled t L W d e g"));
 ck("parent_width_projection",eq(proj(parentType,"1112221"),N(R.parse("W+1=L"))));
 ck("parent_fullmap_projection",eq(proj(parentType,"11122221"),N(R.parse("∀ i : Nat, i<L → nextColumns (columnSum g W) W i=columnSum e L i"))));
 ck("parent_selected_result_projection",eq(proj(parentType,"2"),N(R.parse("columnSum g W 0=11 → FourteenFourthData t L W d e g"))));
 ck("growing_prefix_inside_projection",eq(proj(N(R.parse("GrowingSmallPrefix Q W b")),"21"),N(R.parse("b<W"))));
 let lowHigh=proj(N(R.parse("LowHighSmallPrefix B L b c")),"2");
 lowHigh=lowHigh[3][3];
 ck("last_small_original_projection",eq(proj(lowHigh,"2221"),N(R.parse("B (b-1)=0 ∨ B (b-1)=1"))));
 const three=R.defFrom(I.nominal.structures.ThreeProfile.raw,"ThreeProfile").ast;
 const tripleBody=three[4][3];
 ck("original_three_profile_last_exclusion",eq(N(proj(nat(tripleBody),"22222")),N(R.parse("columnSum e L i≠18"))));
 const carryProof=dec(S,"carry_through_nines").body;
 ck("forward_carry_induction_original_recurrence",carryProof.includes("induction n with")&&carryProof.includes("change (Q 0+0)/10=1")&&carryProof.includes("change (Q n+carry Q n)/10=1"));
 const row=dec(S,"growing_previous_row").body;
 ck("growing_row_actual_delayed_reflection",row.includes("folded_delay_update Q W (j-1)")&&row.includes("W-1-(j-1)=W-j"));
 ck("growing_row_actual_emission",row.includes("folded_emission_overflow Q W j inside grow")&&row.includes("rw [low,delayed,previous] at row"));
 const exists=dec(S,"nonnine_before_first_high").body;
 ck("departure_existence_no_finite_search",exists.includes("by_contra absent")&&exists.includes("have lastNine")&&!/\bdecide\b/.test(exists.replace("Nat.mod_lt _ (by decide)","")));
 ck("last_nine_reflection_link_same_b",exists.includes("W-1-(b-1)=W-b")&&exists.includes("nine_reflection_predecessor (carry Q (W-b))"));
 ck("last_nine_high_B_contradiction",exists.includes("growing_previous_row Q W b 9")&&exists.includes("have residue : (Q b+1)%10<10"));
 const least=dec(S,"least_nonnine_from_witness");
 ck("least_selector_is_well_founded_actual_index",least.body.includes("Nat.strongRecOn")&&least.body.includes("earlier : ∃ i : Nat, 4≤i ∧ i<k ∧ Q i≠9"));
 ck("least_selector_strict_upper_retained",least.header.includes("4≤k ∧ k<b")&&least.header.includes("4≤j ∧ j<b"));
 const physical=dec(S,"first_nonnine_physical").body;
 ck("first_ports_use_coupled_quotient",physical.includes("have highBalance : (Q j+carry Q (W-1-j))/10=1")&&physical.includes("first_nonnine_port (Q j) (carry Q (W-1-j))"));
 ck("same_forward_carry_through_departure",physical.includes("have lowAfter : carry Q (j+1)=1")&&physical.includes("have lows : ∀ i : Nat, 1≤i → i≤j+1 → carry Q i=1"));
 ck("same_earlier_B_zero_rows",physical.includes("growing_previous_row Q W i 9")&&physical.includes("using rowI"));
 ck("adjacent_uses_original_last_small",physical.includes("rw [lastIndex] at lastSmall")&&physical.includes("have selected : Q j=10 ∧ nextColumns Q W j=1"));
 ck("adjacent_next_high_is_actual_same_b",physical.includes("ten_predecessor_high_port")&&physical.includes("reflectionB rowB high")&&physical.includes("⟨selected.1,selected.2,eighteen,ten,lowB,lowAfterB,highB⟩"));
 const width=dec(S,"later_high_width").body;
 ck("width_from_actual_flat_C_reflection",width.includes("columnSum_symmetric (output B) L i inside")&&width.includes("first_high_reflection_bound (nextColumns B L) L c"));
 const tight=dec(S,"adjacent_reflection_room").body;
 ck("tight_width_forces_Q_central_eighteen_pair",tight.includes("W=2*b+2")&&tight.includes("W-1-b=b+1")&&tight.includes("have nextEighteen : Q (b+1)=18"));
 ck("tight_width_identifies_middle_carry",tight.includes("W-(b+1)=b+1")&&tight.includes("have lowNext : carry Q (b+1)=1"));
 ck("tight_width_contradicts_original_B_eighteen",tight.includes("forbidden (b+1) nextL ((physical (b+1) nextL).symm.trans outputEighteen)"));
 ck("same_witness_reconstruction_retains_twelve_fields",selected.body.includes("⟨r,count,time,entry,heads,edges,selectedWidth,atMostOne,first,\n    oneResult,nineResult,thirdResult,boundaryResult,fourthResult,?_⟩"));
 ck("same_fourth_parent_carry_input",selected.body.includes("(fourthResult one fourteen).2.2.2.2 b c"));
 ck("same_original_low_high_small_prefix",selected.body.includes("have lowHigh := inlet.1.2 before high")&&selected.body.includes("exact (lowHigh.2.1 i prior).1"));
 ck("same_original_three_profile_exclusion",selected.body.includes("(profile.profiled.three rfl i inside).2.2.2.2.2"));
 ck("same_physical_map_at_departure_and_high",selected.body.includes("(physical j jL).symm.trans oneB")&&selected.body.includes("(physical b firstB.1).symm.trans tenB"));
 ck("global_has_no_extra_input",global.body.includes("intro W g e incoming grow profile")&&global.body.includes("same_profiled_fourteen_nine_departure t L W d e g incoming grow profile"));
 ck("original_global_conjecture_equivalence",dec(S,T.interfaces[2].name).body.includes("exists_first_hit_canonical_of_not_conjecture notConjecture"));
 ck("no_omega_in_public_context",T.interfaces.every(it=>!/\bomega\b/.test(dec(S,it.name).body)));
 for(const x of I.apis)ck("exact_original_API."+x.name,header(I[x.input],x.name)===x.header);
 const reached=new Set();function walk(a){if(!Array.isArray(a))return;if(a[0]==="id"&&T.definitions[a[1]]&&!reached.has(a[1])){reached.add(a[1]);walk(T.definitions[a[1]].ast);}for(const v of a)if(Array.isArray(v))walk(v);}
 for(const it of T.interfaces){const d=dec(S,it.name);d.groups.forEach(g=>walk(aliases(nat(g.ast))));walk(aliases(nat(d.resultAst)));}
 ck("actual_reached_type_closure",eq([...reached],T.reached));
 return {schema:"p196-nine-departure-current-author-comparisons-v1",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
