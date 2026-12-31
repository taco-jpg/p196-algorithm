function reviewZeroTenFourth(I,H,includeTypes=true){
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass,detail=null)=>rows.push({name,pass:!!pass,detail});
 const T=I.types,R=new Function(T.reader.text+";return makeTypeReader();")();
 const nat=new Function(T.explicit_nat_binders.text+";return nat;")();
 const aliases=new Function(T.zero_argument_alias.text+";return aliases;")();
 const N=R.normalizer(Object.fromEntries(Object.entries(T.definitions).map(([n,d])=>[n,{params:d.params,ast:nat(aliases(d.ast))}])));
 const C=a=>N(nat(aliases(a))),full=d=>d.groups.reduceRight((r,g)=>["bind","∀",g.name,g.ast,r],d.resultAst);
 if(includeTypes){
  for(const spec of T.interfaces){
   const s=R.declaration(I.source.raw,spec.name),a=R.declaration(I.audit.raw,spec.literal);
   ck("source_arity:"+spec.name,s.groups.length===spec.arity);
   ck("literal_arity:"+spec.name,a.groups.length===spec.arity);
   ck("ordered_inputs:"+spec.name,same(s.groups.map(g=>g.name),a.groups.map(g=>g.name)));
   s.groups.forEach((g,j)=>ck("complete_input:"+spec.name+":"+g.name,same(C(g.ast),C(a.groups[j].ast))));
   ck("complete_result:"+spec.name,same(C(s.resultAst),C(a.resultAst)));
   ck("whole_dependent_type:"+spec.name,same(C(full(s)),C(full(a))));
   ck("literal_direct_application:"+spec.name,a.body==="by\n  exact P196.Research.OneEightLow111FirstHitHeadElevenZeroTenFourth."+spec.name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
   const names=new Set(a.header.match(/[A-Za-z_][A-Za-z0-9_'.]*/g)||[]);
   ck("literal_no_unexpanded_aliases:"+spec.name,Object.keys(T.definitions).every(n=>!names.has(n))&&!names.has("Decimal196Conjecture"));
  }
 }
 for(const k of ["source","original_source","audit","types_file","original_types_file","delta_file","parent_source","parent_types_file","foundation","nominal_file"]){
  ck("exact_input_pin:"+k,same(H.fingerprint(I[k].raw),I[k].pin),I[k].pin);
 }
 ck("reader_exact",same(H.fingerprint(T.reader.text),T.reader.pin));
 ck("natural_index_helper_exact",same(H.fingerprint(T.explicit_nat_binders.text),T.explicit_nat_binders.pin));
 ck("nullary_alias_helper_exact",same(H.fingerprint(T.zero_argument_alias.text),T.zero_argument_alias.pin));
 const op=I.delta.operation;
 ck("one_unique_private_tactic_span",I.original_source.raw.split(op.before).length===2&&I.source.raw.split(op.after).length===2&&op.before.replace("simpa only","simp only")===op.after);
 ck("whole_source_forward",I.original_source.raw.replace(op.before,op.after)===I.source.raw);
 ck("whole_source_inverse",I.source.raw.replace(op.after,op.before)===I.original_source.raw);
 ck("full_literal_unchanged",same(I.audit.pin,I.delta.unchanged_full_literal));
 let mt=JSON.parse(I.original_types_file.raw);mt.source=I.source.pin;
 for(const n of T.new_definition_names)mt.definition_origins[n].pin=I.source.pin;
 ck("four_metadata_pin_changes_only",JSON.stringify(mt)+"\n"===I.types_file.raw);
 ck("current_type_source_and_audit",same(T.source,I.source.pin)&&same(T.audit,I.audit.pin));
 ck("all_type_templates_preserved",same(T.definitions,I.original_types.definitions));
 ck("retained_37_type_observations",I.retained_types.length===37&&I.retained_types.every(x=>x.pass));
 const names=[...I.source.raw.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 ck("complete_ten_declarations",names.length===10,{count:names.length,names});
 for(const n of names){
  const a=R.declaration(I.source.raw,n),b=R.declaration(I.original_source.raw,n);
  ck("unchanged_declaration_header:"+n,a.header===b.header);
  if(n!=="physical_zero_ten_fourth_port")ck("unchanged_other_body:"+n,a.body===b.body);
 }
 const publicNames=T.interfaces.map(x=>x.name);
 ck("public_inventory",same([...I.source.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]),publicNames));
 ck("literal_inventory",same([...I.audit.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]),T.interfaces.map(x=>x.literal)));
 const sn="P196.Research.OneEightLow111FirstHitHeadElevenZeroTenFourth",an=sn+"LiteralAudit";
 ck("source_six_outputs",same(I.source.raw.match(/^#(?:check|print axioms) .+$/gm),publicNames.flatMap(n=>["#check "+sn+"."+n,"#print axioms "+sn+"."+n])));
 ck("audit_six_outputs",same(I.audit.raw.match(/^#(?:check|print axioms) .+$/gm),T.interfaces.flatMap(x=>["#check "+an+"."+x.literal,"#print axioms "+an+"."+x.literal])));
 ck("sole_admitted_parent_import",same(I.source.raw.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenZeroSecondBoundaryCore"]));
 ck("sole_current_literal_import",same(I.audit.raw.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenZeroTenFourthCore"]));
 const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 8000000"];
 ck("source_existing_options",same(I.source.raw.match(/^set_option .+$/gm),opts));
 ck("audit_existing_options",same(I.audit.raw.match(/^set_option .+$/gm),opts));
 ck("no_unsound_admission_or_private_macro",!/\b(?:sorry|admit|axiom|native_decide|unsafe|PrivateName)\b/.test(R.strip(I.source.raw)+"\n"+R.strip(I.audit.raw)));
 ck("thirty_three_complete_templates",Object.keys(T.definitions).length===33&&T.map_entry_count===33);
 for(const [n,d] of Object.entries(I.parent_types.definitions)){
  ck("exact_inherited_definition:"+n,same(T.definitions[n],{params:d.params,ast:nat(d.ast)}));
 }
 const qualified={NongrowthRun:"Direct196Nongrowth.GlobalFrontier.NongrowthRun",FullProfiledRun:"Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun",ProfiledRun:"Direct196Nongrowth.ProfiledFrontier.ProfiledRun",TerminalGuard:"Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"};
 const nominal=JSON.parse(I.nominal_file.raw);
 for(const [n,q] of Object.entries(qualified)){
  ck("original_nominal_type_identity:"+n,same(T.definitions[n],{params:[],ast:["id",q]})&&!!nominal.structures[n]?.raw&&same(T.definition_origins[n].pin,I.nominal_file.pin));
 }
 for(const n of T.new_definition_names){
  const d=R.defFrom(I.source.raw,n);
  ck("current_full_definition:"+n,same(T.definitions[n],{params:d.params,ast:nat(d.ast)})&&same(T.definition_origins[n].pin,I.source.pin)&&T.definition_origins[n].raw===d.raw.header+":= "+d.raw.body);
 }
 for(const n of ["HeadElevenZeroSecondProfiled","FullHeadElevenZeroSecondCases"]){
  const d=R.defFrom(I.parent_source.raw,n);
  ck("actual_parent_definition_join:"+n,same(T.definitions[n],{params:d.params,ast:nat(d.ast)}));
 }
 const body=n=>R.declaration(I.source.raw,n).body;
 ck("whole_profiled_parent",body("HeadElevenZeroTenFourthProfiled").startsWith("HeadElevenZeroSecondProfiled t L W d e g ∧"));
 ck("whole_global_parent",body("FullHeadElevenZeroTenFourthCases").startsWith("FullHeadElevenZeroSecondCases t L d ∧"));
 ck("all_branch_guards_remain_in_conclusion",["columnSum g W 0=11","FirstHigh (columnSum e L) L b","FirstHigh (nextColumns (columnSum e L) L) L c","b<c","columnSum g W 1=0","columnSum g W 2=10","b=4"].every(s=>body("HeadElevenZeroTenFourthProfiled").includes(s)));
 const physical=body("physical_zero_ten_fourth_port"),publicBody=body("same_profiled_head_eleven_zero_ten_fourth");
 ck("actual_reflected_carry_variables",physical.includes("let a := carry Q (W-4)")&&physical.includes("let z := carry Q (W-5)"));
 ck("three_low_carries_from_same_head",physical.includes("have lowOne : carry Q 1=1")&&physical.includes("have lowTwo : carry Q 2=0")&&physical.includes("have lowThree : carry Q 3=1"));
 ck("same_two_reflected_quotients",physical.includes("carry Q (W-3)=(Q 3+a)/10")&&physical.includes("a=(Q 4+z)/10"));
 ck("third_physical_equation",physical.includes("nextColumns Q W 3=(Q 3+1)%10+(Q 3+a)/10")&&physical.includes("next_column_overflow_interior Q W 3"));
 ck("fourth_physical_equation",physical.includes("(Q 4+(Q 3+1)/10)%10+(Q 3+a)%10")&&physical.includes("folded_delay_update Q W 3"));
 ck("source_room_from_parent",publicBody.includes("have inside := smallPrefix.2.1")&&publicBody.includes("simpa only [atFour] using inside"));
 ck("actual_room_from_same_FirstHigh",publicBody.includes("have actualRoom : 4<L := by simpa only [atFour] using firstB.1"));
 ck("last_small_from_original_small_prefix",publicBody.includes("(inlet.1.2 before high).2.2.2.1")&&publicBody.includes("B (b-1)=0 ∨ B (b-1)=1"));
 ck("whole_original_physical_map",publicBody.includes("smallParent.1.2.2.2.2.1")&&publicBody.includes("physical 3")&&publicBody.includes("physical 4 actualRoom"));
 ck("source_admissibility_from_actual_canonical",publicBody.includes("canonical_admissible (orbit 196 (t-3)) g W incoming"));
 ck("shared_first_high_reused",publicBody.includes("b c firstB firstC")&&publicBody.includes("inlet.2 before high"));
 ck("zero_branch_all_same_carries",physical.includes("Or.inl ⟨zero,qNine,bThree,bFour,cFour,aOne,zOne⟩"));
 ck("nine_branch_all_same_carries",physical.includes("Or.inr ⟨nine,qSmall,bThree,bFour,cFour,aZero⟩"));
 ck("common_three_carries_returned",physical.match(/⟨lowThree,cHighThree,cFive,/g)?.length===2);
 ck("preactivation_warning_exactly_resolved",physical.includes("simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add,aRemainder]")&&!physical.includes(I.finding.exact_before));
 const apiNames=["canonical_admissible","carry_bounded","next_column_overflow_interior","folded_carry_transition","folded_delay_update","folded_emission_overflow"];
 for(const n of apiNames){
  const d=R.declaration(I.foundation.raw,n);ck("existing_Foundation_API:"+n,!!d.header&&I.source.raw.includes(n),{source:I.foundation.pin,name:n,header:d.header});
 }
 ck("existing_first_hit_reduction_API",I.first_hit_source.raw.includes("theorem exists_first_hit_canonical_of_not_conjecture")&&body("not_conjecture_iff_full_head_eleven_zero_ten_fourth_frontier").includes("exists_first_hit_canonical_of_not_conjecture"));
 ck("nominal_source_exact",same(T.nominal_structures,I.nominal_file.pin));
 ck("no_new_earlier_prefix_or_native_search",!/\b(?:pred2|prefixPredecessors|trace|run_tac|IO|native_decide)\b/.test(R.strip(I.source.raw)));
 return{rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length};
}
