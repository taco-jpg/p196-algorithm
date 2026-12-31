function reviewFourteenFourth(I){
const T=I.types,R=Function(T.reader.text+";return makeTypeReader();")();
const nat=Function(T.explicit_nat_binders.text+";return nat;")();
const alias=Function("return ("+T.zero_argument_alias.text+");")();
const normal=R.normalizer(T.definitions),N=a=>normal(nat(alias(a)));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
function ck(id,pass){checks.push({id,pass:!!pass});}
function dec(s,n){return R.declaration(s,n);}
function ands(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...ands(a[3])]:[a];}
function existsBody(a){while(a[0]==="bind"&&a[1]==="∃")a=a[4];return a;}
function header(raw,name){const s=R.strip(raw),m=new RegExp("^(?:private )?theorem\\s+"+name+"\\b","m").exec(s);if(!m)throw Error(name);return s.slice(m.index,s.indexOf(":=",m.index));}
const S=I.source,A=I.audit,ns="Direct196Nongrowth.FirstHitElevenFourteenFourth",ans=ns+"LiteralAudit";
ck("current_source_pin",eq(I.fingerprint(S),T.source));
ck("current_full_audit_pin",eq(I.fingerprint(A),T.audit));
ck("exact_direct_imports",eq(S.match(/^import .*$/gm),["import Actual196FirstHitFourteenReturnBoundaryCore","import Actual196FourteenEntryFourthColumnScalarCore","import Lean.PrivateName"]));
ck("exact_leaf_audit_import",A.startsWith("import Actual196FirstHitElevenFourteenFourthCore\n"));
ck("exact_public_inventory",eq((S.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.name)));
ck("exact_literal_inventory",eq((A.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.literal)));
const outputs=[],auditOutputs=[];
for(const it of T.interfaces){
 const s=dec(S,it.name),a=dec(A,it.literal);
 ck(it.name+".full_arity",s.groups.length===it.arity&&a.groups.length===it.arity);
 for(let k=0;k<s.groups.length;k++)ck(it.name+".binder."+k,s.groups[k].name===a.groups[k].name&&eq(N(s.groups[k].ast),N(a.groups[k].ast)));
 ck(it.name+".complete_result",eq(N(s.resultAst),N(a.resultAst)));
 ck(it.name+".literal_application",a.body==="by\n  exact "+ns+"."+it.name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
 outputs.push("#check "+ns+"."+it.name,"#print axioms "+ns+"."+it.name);
 auditOutputs.push("#check "+ans+"."+it.literal,"#print axioms "+ans+"."+it.literal);
}
ck("six_source_ordered_outputs",eq(S.match(/^#(?:check|print axioms) .*$/gm),outputs));
ck("six_full_ordered_outputs",eq(A.match(/^#(?:check|print axioms) .*$/gm),auditOutputs));
ck("options_exact_parent_limits",eq(S.match(/^set_option .*$/gm),I.boundary.match(/^set_option .*$/gm))&&eq(S.match(/^set_option .*$/gm),A.match(/^set_option .*$/gm)));
ck("no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque)\s/m.test(R.strip(S)+"\n"+R.strip(A)));
ck("no_finite_inverse_or_orbit_rerun",!/\bFin\b|\b(?:prefixPredecessors|overflowPred|noOverflowPred)\b|^#eval/m.test(R.strip(S)));
ck("map_inventory",Object.keys(T.definitions).length===48&&T.reached_count===45&&eq(T.unused,["NongrowthRun","ProfiledRun","TerminalGuard"]));
for(const n of T.new_definition_names){const d=R.defFrom(S,n);ck("new_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));}
for(const n of ["FourteenSelectedData","FourteenFirstHighData","FourteenProfiledBoundary","FullFourteenProfiledBoundaryCases"]){
 const d=R.defFrom(I.boundary,n);ck("current_parent_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));
}
for(const n of ["FourteenElevenEntry","FourteenReturnThirdData"]){const d=R.defFrom(I.fourteen,n);ck("current_fourteen_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));}
const selected=dec(S,T.interfaces[0].name),global=dec(S,T.interfaces[1].name);
const oldSelected=dec(I.boundary,"same_profiled_fourteen_return_boundary"),oldGlobal=dec(I.boundary,"first_hit_full_fourteen_profiled_boundary_cases");
ck("same_original_selected_nine_inputs",eq(selected.groups.map(g=>[g.name,N(g.ast)]),oldSelected.groups.map(g=>[g.name,N(g.ast)])));
ck("same_original_global_seven_inputs",eq(global.groups.map(g=>[g.name,N(g.ast)]),oldGlobal.groups.map(g=>[g.name,N(g.ast)])));
ck("whole_selected_parent_first_conjunct",eq(N(R.defFrom(S,"FourteenFourthProfiled").ast[2]),N(R.parse("FourteenProfiledBoundary t L W d e g"))));
ck("whole_global_parent_first_conjunct",eq(N(R.defFrom(S,"FullFourteenFourthCases").ast[2]),N(R.parse("FullFourteenProfiledBoundaryCases t L d"))));
const oldFields=ands(existsBody(nat(R.defFrom(I.boundary,"FourteenFirstHighData").ast)));
const newFields=ands(existsBody(nat(R.defFrom(S,"FourteenFourthData").ast)));
ck("same_witness_twelve_fields",oldFields.length===11&&newFields.length===12);
for(let k=0;k<oldFields.length;k++)ck("retained_witness_field."+k,eq(N(oldFields[k]),N(newFields[k])));
const expected=R.parse("count=1 → FourteenElevenEntry r → ActualColumns (r-2) 1=8 ∧ ActualColumns (r-2) 2=18 ∧ ActualColumns r 2=16 ∧ columnSum g W 3≤9 ∧ (∀ b : Nat, ∀ c : Nat, FirstHigh (columnSum e L) L b → FirstHigh (nextColumns (columnSum e L) L) L c → b<c → (columnSum e L b=10 ∨ columnSum e L b=11 ∨ columnSum e L b=12) → columnSum g W 3=9 ∧ 5≤b ∧ columnSum e L 4≤9 ∧ carry (columnSum g W) (W-4)=1)");
ck("new_guarded_consequence_exact",eq(N(newFields[11]),N(expected)));
const actual=dec(S,"actual_fourteen_return_fourth").body;
function lets(text){return [...text.matchAll(/^\s*let\s+(\w+)\s*:=\s*(.*)$/gm)].map(m=>[m[1],m[2].replace(/\s+/g,"")]);}
const scalarLets=lets(R.defFrom(I.scalar,"FourteenFourthLaw").raw.body),actualLets=lets(actual).filter(x=>scalarLets.some(y=>x[0]===y[0]));
ck("all_fifty_five_scalar_lets_exact_order",scalarLets.length===55&&eq(scalarLets,actualLets));
const expectedActualArgs=["ActualColumns s 1","ActualColumns s 2","ActualColumns s 3","carry (ActualColumns s) (ActualWidth s-1-3)","carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-3)","carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-3)","carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-3)","carry (ActualColumns (s+4)) (ActualWidth (s+4)-1-3)"];
ck("all_eight_actual_scalar_inputs",eq(lets(actual).slice(0,8),["x","y","z","a","b","c","d","e"].map((n,k)=>[n,expectedActualArgs[k].replace(/\s+/g,"")])));
ck("scalar_applied_once_only",(actual.match(/\bfourteen_entry_fourth_column_scalar\b/g)||[]).length===1);
ck("all_five_actual_inner_bounds",["s","(s+1)","(s+2)","(s+3)","(s+4)"].every(t=>actual.includes("actual_fourth_inner_bit "+t)));
ck("source_room_is_retained_actual_fourteen",actual.includes("retainedFourteenRoom s headI")&&actual.includes("have roomI : 3<ActualWidth s"));
ck("five_successor_room_transports",["s","(s+1)","(s+2)","(s+3)","(s+4)"].every(t=>actual.includes("actual_width_step_lower "+t)));
ck("old_ancestry_correlation_retained",actual.includes("retainedFourteenEntrySeconds")&&actual.includes("retainedFourteenInitialCorrelation s headI initialSeconds.1"));
ck("same_original_source_seven",actual.includes("same_actual_eleven_return_source_seven r edge")&&actual.includes("sevenData.2")&&actual.includes("sevenData.1.2.2.2"));
ck("same_original_third_support",actual.includes("same_fourteen_entry_eleven_return_third r entry edge")&&actual.includes("using thirdData.1")&&actual.includes("using thirdData.2"));
const stageData=[["I","s","roomI","growI","2.1",["initialColumn"]],["P","s+1","roomP","flatP","2.2",["pZero","pOne","pTwo","pThree"]],["R","s+2","roomR","growR","2.1",["rZero","rOne","rTwo","rThree"]],["S","s+3","roomS","flatS","2.2",["sZero","sOne","sTwo","sThree"]],["V","s+4","roomV","flatV","2.2",["vZero","vOne","vTwo","vThree"]]];
for(const [stage,time,room,gate,proj,rows] of stageData){
 ck("actual_update."+stage,actual.includes("physical_four_updates (ActualColumns ("+time+")) (ActualWidth ("+time+"))")&&actual.includes("have rows"+stage+" := step"+stage+"."+proj+" "+gate));
 ck("exact_predecessor_columns."+stage,actual.includes("rw ["+rows.join(",")+"] at rows"+stage)&&actual.includes("have gate"+stage+" : "));
}
ck("fourteen_guard_application_order",actual.includes("scalar gateI (pZero.symm.trans middleHead) gateP\n    (rZero.symm.trans rHead) gateR (sZero.symm.trans sHead) gateS\n    (vZero.symm.trans vHead) gateV (qZero.symm.trans qHead)\n    (rOne.symm.trans sevenAt) scalarSupport\n    (qOne.symm.trans finalSecond) (qTwo.symm.trans finalThird)"));
ck("initial_clock_derived",actual.includes("have sourceClock : r-2=s := by omega"));
ck("whole_actual_result_transferred",actual.includes("⟨sourceSecond,sourceThird,returnThird,finalFourth,finalRoom⟩"));
const physical=dec(S,"physical_four_updates").body,reflection=dec(S,"four_reflected_prefix").body;
ck("actual_four_reflected_quotients",["3 room","2 two","1 one","0 admissible.1"].every(x=>reflection.includes("folded_carry_transition Q W "+x)));
ck("head_uses_original_overflow_balance",physical.includes("next_column_overflow_outer Q W admissible.1 grow")&&physical.includes("Nat.mod_add_div (Q 0) 10"));
ck("growing_four_rows_from_original_emission",["1 one","2 two","3 room"].every(x=>physical.includes("folded_emission_overflow Q W "+x+" grow")));
ck("growing_three_delays_from_original_symmetry",["0 admissible.1","1 one","2 two"].every(x=>physical.includes("folded_delay_update Q W "+x+" admissible.2.2.2.1")));
ck("flat_four_rows_from_original_emission",["0 admissible.1","1 one","2 two","3 room"].every(x=>physical.includes("folded_emission_no_overflow Q W "+x+" admissible.2.2.2.1 flat")));
ck("original_width_monotonicity",dec(S,"actual_width_step_lower").body.includes("unfold nextWidth\n  split <;> omega"));
const boundary=dec(S,"physical_fourth_boundary").body;
ck("fourth_reflection_uses_actual_transition",boundary.includes("(folded_carry_transition Q W 3 threeRoom admissible.2.2.2.1).2"));
ck("new_nine_from_quotient_and_bit",boundary.includes("small_rise_nine (Q 3) (carry Q (W-4)) upper highBit rise"));
ck("next_column_four_from_exact_delay",boundary.includes("folded_delay_update Q W 3")&&boundary.includes("folded_emission_overflow Q W 4 fourRoom grow,delayed,lowFour"));
ck("b_four_excluded_by_actual_high",boundary.includes("simpa only [equal] using high")&&boundary.includes("rcases alternatives with ten | eleven | twelve <;> omega"));
ck("all_eleven_same_witness_fields_retained_in_term",selected.body.includes("⟨r,count,time,entry,heads,edges,width,atMostOne,first,\n    oneResult,nineResult,thirdResult,boundaryResult,?_⟩"));
ck("same_return_edge_zero",selected.body.includes("edges 0 (one.symm ▸ (by decide : 0<1))"));
ck("same_actual_to_canonical_width_and_columns",selected.body.includes("rw [←widthMatches,clock]")&&selected.body.includes("rw [←columns 3 room,clock]"));
ck("same_existing_boundary_consumed",selected.body.includes("boundaryResult one fourteen b c firstB firstC before high"));
ck("same_small_prefix_internal_b_room",selected.body.includes("(forIndices b c firstB firstC).2 before high")&&selected.body.includes("grow fourBefore smallPrefix.2.1"));
ck("same_full_physical_map_at_b_and_four",selected.body.includes("rw [fullMap b firstB.1]")&&selected.body.includes("rw [←fullMap 4 fourRoom]"));
ck("global_no_extra_caller_hypothesis",global.body.includes("intro W g e incoming grow profile")&&global.body.includes("same_profiled_fourteen_return_fourth t L W d e g incoming grow profile"));
ck("original_conjecture_equivalence_supplier",dec(S,T.interfaces[2].name).body.includes("exists_first_hit_canonical_of_not_conjecture notConjecture"));
ck("public_proofs_no_omega",T.interfaces.every(it=>!/\bomega\b/.test(dec(S,it.name).body)));
ck("no_large_context_omega_after_scalar_lets",!/\bomega\b/.test(actual.slice(actual.indexOf("let x :="))));
for(const api of I.apis)ck("exact_called_API."+api.name,header(I[api.input],api.name)===api.header);
for(const [aliasName,name] of [["retainedActualAdmissible","actual_admissible"],["retainedFourteenRoom","actual_fourteen_room"],["retainedFourteenEntrySeconds","actual_fourteen_entry_seconds"],["retainedFourteenInitialCorrelation","actual_fourteen_correlated_third"]]){
 ck("retained_private_constant."+aliasName,S.includes('local macro "'+aliasName+'" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    \x60Actual196FirstHitElevenFourteenThirdCore\n    \x60Direct196Nongrowth.FirstHitElevenFourteenThird.'+name+'))'));
}
return {schema:"p196-fourteen-fourth-current-author-comparisons-v1",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
