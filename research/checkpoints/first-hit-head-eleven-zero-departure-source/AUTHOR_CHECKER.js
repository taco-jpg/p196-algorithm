function reviewZeroDeparture(I){
const T=I.types,R=Function(T.reader.text+";return makeTypeReader();")();
const nat=Function(T.explicit_nat_binders.text+";return nat;")();
const alias=Function("return ("+T.zero_argument_alias.text+");")();
const normal=R.normalizer(T.definitions),N=a=>normal(nat(alias(a)));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
function ck(id,pass){checks.push({id,pass:!!pass});}
function decl(s,n){return R.declaration(s,n);}
function ands(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...ands(a[3])]:[a];}
function unlet(a){while(a[0]==="let")a=a[3];return a;}
function apiHeader(raw,name){const s=R.strip(raw),m=new RegExp("^(?:private )?theorem\\s+"+name+"\\b","m").exec(s);if(!m)throw Error(name);return s.slice(m.index,s.indexOf(":=",m.index));}
const S=I.source,A=I.audit,ns="P196.Research.OneEightLow111FirstHitHeadElevenZeroDeparture",ans=ns+"LiteralAudit";
ck("source_exact_pin",eq(I.fingerprint(S),T.source));
ck("audit_exact_pin",eq(I.fingerprint(A),T.audit));
ck("sole_direct_import",eq(S.match(/^import .*$/gm),["import OneEightLow111FirstHitHeadElevenZeroRunLateCore"]));
ck("exact_leaf_audit_import",A.startsWith("import OneEightLow111FirstHitHeadElevenZeroDepartureCore\n"));
ck("public_inventory",eq((S.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.name)));
ck("literal_inventory",eq((A.match(/^theorem\s+\w+/gm)||[]).map(x=>x.split(/\s+/)[1]),T.interfaces.map(x=>x.literal)));
let outputs=[],literalOutputs=[];
for(const it of T.interfaces){
 const s=decl(S,it.name),a=decl(A,it.literal);
 ck(it.name+".complete_arity",s.groups.length===it.arity&&a.groups.length===it.arity);
 for(let i=0;i<s.groups.length;i++)ck(it.name+".binder."+i,s.groups[i].name===a.groups[i].name&&eq(N(s.groups[i].ast),N(a.groups[i].ast)));
 ck(it.name+".complete_result",eq(N(s.resultAst),N(a.resultAst)));
 ck(it.name+".exact_application",a.body==="by\n  exact "+ns+"."+it.name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
 outputs.push("#check "+ns+"."+it.name,"#print axioms "+ns+"."+it.name);
 literalOutputs.push("#check "+ans+"."+it.literal,"#print axioms "+ans+"."+it.literal);
}
ck("source_six_ordered_outputs",eq(S.match(/^#(?:check|print axioms) .*$/gm),outputs));
ck("audit_six_ordered_outputs",eq(A.match(/^#(?:check|print axioms) .*$/gm),literalOutputs));
ck("all_options_preserved",eq(S.match(/^set_option .*$/gm),I.parent.match(/^set_option .*$/gm))&&eq(S.match(/^set_option .*$/gm),A.match(/^set_option .*$/gm)));
ck("no_proof_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque)\s/m.test(R.strip(S)+"\n"+R.strip(A)));
ck("no_new_inverse_or_orbit_evaluation",!/\b(?:pred2|noPred2|ovPred2|prefixPredecessors|overflowPred)\b|^#eval/m.test(R.strip(S)));
ck("exact_type_map_count",Object.keys(T.definitions).length===43&&T.reached_count===40&&eq(T.unused,["ProfiledRun","NongrowthRun","TerminalGuard"]));
for(const n of T.new_definition_names){
 const d=R.defFrom(S,n);
 ck("new_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));
}
const selected=decl(S,T.interfaces[0].name),oldSelected=decl(I.parent,"same_profiled_head_eleven_zero_run_ancestry");
ck("complete_original_selected_nine",eq(selected.groups.map(g=>[g.name,N(g.ast)]),oldSelected.groups.map(g=>[g.name,N(g.ast)])));
const global=decl(S,T.interfaces[1].name),oldGlobal=decl(I.late,"first_hit_full_head_eleven_late_zero_run_cases");
ck("complete_original_global_seven",eq(global.groups.map(g=>[g.name,N(g.ast)]),oldGlobal.groups.map(g=>[g.name,N(g.ast)])));
const selectedDef=unlet(R.defFrom(S,"HeadElevenZeroDepartureProfiled").ast),globalDef=R.defFrom(S,"FullHeadElevenZeroDepartureCases").ast;
ck("whole_selected_parent_retained",eq(N(selectedDef[2]),N(R.parse("HeadElevenZeroRunProfiled t L W d e g"))));
ck("whole_global_late_parent_retained",eq(N(globalDef[2]),N(R.parse("FullHeadElevenLateZeroRunCases t L d"))));
const core=ands(R.defFrom(S,"ZeroDepartureCore").ast);
ck("all_eleven_core_fields",core.length===11);
const expectedCore=R.parse("5≤b ∧ 4≤j ∧ j≤b ∧ j<W ∧ Q j≠0 ∧ (∀ i : Nat,3≤i → i<j → Q i=0) ∧ carry Q j=0 ∧ 1≤j-3 ∧ (j-3)+3≤W ∧ wordPrefix Q ((j-3)+3)=ZeroRunWord (j-3) ∧ ZeroDeparturePort Q B W b j");
ck("complete_core_exact",eq(N(R.defFrom(S,"ZeroDepartureCore").ast),N(expectedCore)));
const port=R.defFrom(S,"ZeroDeparturePort").ast;
ck("interior_port_exact",eq(N(port[2]),N(R.parse("j<b → (Q j=1 ∨ Q j=2 ∨ Q j=10 ∨ Q j=11) ∧ B j=Q j-9*carry Q (j+1) ∧ (B j=1 ∨ B j=2) ∧ carry Q (j+1)=carry Q (W-j) ∧ (j+1=b → B j=1 ∧ (Q j=1 ∨ Q j=10))"))));
ck("terminal_port_exact",eq(N(port[3]),N(R.parse("j=b → Q j=9 ∧ B j=10 ∧ carry Q j=0 ∧ carry Q (j+1)=0 ∧ carry Q (W-j)=1 ∧ carry Q (W-1-j)=1 ∧ 2*j+3≤W"))));
ck("same_actual_incoming_clock",selected.body.includes("canonical_admissible (orbit 196 (t-3)) g W incoming"));
ck("same_full_map_transport",selected.body.includes("smallParent.1.2.2.2.2.1")&&selected.body.includes("physical j (Nat.lt_of_le_of_lt jBefore firstB.1)"));
ck("actual_previous_boundary_retained",selected.body.includes("(inlet.1.2 before high).2.2.2.1")&&selected.body.includes("physical (b-1)"));
ck("selected_same_j_ancestry",selected.body.includes("parent.2 (j-3) positiveRun fit pattern")&&selected.body.includes("exact ⟨j,⟨five,jFour,jBefore,jInside,nonzero,zeros,low,"));
ck("global_every_same_core_witness",global.body.includes("intro b j core")&&global.body.includes("parent.2 W g e incoming grow profile (j-3) positiveRun fit pattern"));
ck("global_parent_is_original_first_hit",global.body.includes("first_hit_full_head_eleven_late_zero_run_cases\n    t L d ht canonical first palindrome"));
ck("public_proofs_have_no_omega",T.interfaces.every(it=>!/\bomega\b/.test(decl(S,it.name).body)));
const z=decl(S,"zero_successor_carry").body,r=decl(S,"after_zero_growing_row").body,f=decl(S,"selected_first_high_after_four").body;
ck("zero_carry_from_original_transition",z.includes("folded_carry_transition Q W k inside admissible.2.2.2.1")&&z.includes("Nat.div_eq_of_lt"));
ck("delayed_row_exact_previous_indices",r.includes("(j-1)+1=j")&&r.includes("W-1-(j-1)=W-j")&&r.includes("folded_delay_update Q W (j-1)")&&r.includes("folded_emission_overflow Q W j"));
ck("five_bound_from_actual_third_balance",f.includes("carry Q 3=1")&&f.includes("carry Q 4=0")&&f.includes("nextColumns Q W 3=2+carry Q (W-3)")&&f.includes("simpa only [atFour] using lastSmall"));
const least=decl(S,"least_nonzero_from_witness").body,physical=decl(S,"least_physical_zero_departure").body;
ck("least_index_uses_core_strong_induction",least.includes("induction k using Nat.strongRecOn with")&&!S.includes("strong_induction_on"));
ck("minimality_constructed_in_same_interval",least.includes("4≤i ∧ i<k ∧ Q i≠0")&&least.includes("exact False.elim (earlier ⟨i,iLower,before,zero⟩)"));
ck("nonzero_witness_from_high_or_previous",physical.includes("by_cases atHigh : Q b=0")&&physical.includes("by_cases atPrevious : Q (b-1)=0")&&physical.includes("after_zero_growing_row Q W b"));
ck("zero_interval_includes_initial_third",physical.includes("∀ i : Nat, 3≤i → i<j → Q i=0")&&physical.includes("simpa only [initial] using fourth"));
ck("low_input_derived_from_previous_zero",physical.includes("after_zero_growing_row Q W j admissible grow (by omega) jInside previousZero"));
ck("interior_excludes_exact_last_carry_exception",physical.includes("have lowOne := exception.2.2.1")&&physical.includes("rw [low] at lowOne"));
ck("interior_uses_original_balances",physical.includes("smallPrefix.2.2.2.2.2.2.2.2 j")&&physical.includes("have row := physical.1"));
ck("adjacent_first_high_uses_last_small",physical.includes("have index : j=b-1")&&physical.includes("exact lastSmall")&&physical.includes("Q j=1 ∨ Q j=10"));
ck("terminal_uses_original_reflected_quotient",physical.includes("(folded_carry_transition Q W j jInside admissible.2.2.2.1).2")&&physical.includes("terminal_scalar"));
const room=decl(S,"terminal_reflection_room").body;
ck("reflection_excludes_earlier_prefix",room.includes("by_cases atZero : W-1-j=0")&&room.includes("by_cases atOne : W-1-j=1")&&room.includes("by_cases atTwo : W-1-j=2")&&room.includes("zeros (W-1-j)"));
ck("odd_middle_excluded_by_admissibility",room.includes("admissible.2.2.2.2 j inside centre")&&room.includes("rw [nine] at even"));
ck("adjacent_reflection_uses_opposed_carries",room.includes("W-1-j=j+1")&&room.includes("rw [sameIndex,lowOut] at highIn"));
ck("selected_prefix_uses_actual_list_extensionality",decl(S,"zero_prefix_from_interval").body.includes("apply List.ext_getElem")&&decl(S,"zero_prefix_from_interval").body.includes("Direct196Overflow.ZeroGapBWhole.prefix_value"));
ck("no_second_ancestry_selection",physical.includes("zero_prefix_from_interval Q (j-3)")&&selected.body.includes("parent.2 (j-3)"));
for(const api of I.apis)ck("exact_called_API."+api.name,apiHeader(I[api.input],api.name)===api.header);
for(const [input,names] of [["growing",["GrowingSmallPrefix","GrowingProfiledSmallPrefix"]],["small",["HeadElevenProfiledSmallPrefix"]],["zero_second",["HeadElevenZeroSecondProfiled"]],["parent",["HeadElevenZeroRunProfiled","ActualZeroRunAncestry"]],["late",["FullHeadElevenLateZeroRunCases","ActualLateZeroRunAncestry"]]]){
 for(const n of names)ck("exact_parent_definition."+n,eq(nat(R.defFrom(I[input],n).ast),T.definitions[n].ast));
}
ck("official_list_extensionality_header",I.list.includes(I.list_header));
ck("core_induction_precedent_present",I.first_hit.includes("induction k using Nat.strongRecOn with\n    | ind k ih =>"));
let forward=I.before,back=S;
for(const [i,g] of I.delta.groups.entries()){ck("delta_unique_forward."+i,forward.split(g.before).length===2);forward=forward.replace(g.before,g.after);}
for(const [i,g] of [...I.delta.groups].reverse().entries()){ck("delta_unique_inverse."+i,back.split(g.after).length===2);back=back.replace(g.after,g.before);}
ck("whole_preflight_forward",forward===S);ck("whole_preflight_inverse",back===I.before);
ck("preflight_public_headers_exact",T.interfaces.every(it=>decl(S,it.name).header===decl(I.before,it.name).header));
return{schema:"p196-current-author-comparisons-v1",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
