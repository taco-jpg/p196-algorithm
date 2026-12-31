function runTerminalChecks(I,H){
 const rows=[];
 function check(name,pass,detail=null){rows.push({name,pass:!!pass,detail});}
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const R=new Function(I.types.reader.text+";return makeTypeReader();")();
 const nat=new Function(I.types.explicit_nat_binders.text+";return nat;")();
 const aliases=new Function(I.types.zero_argument_alias.text+";return aliases;")();
 const transformed=Object.fromEntries(Object.entries(I.types.definitions).map(([n,d])=>[n,{params:d.params,ast:nat(aliases(d.ast))}]));
 const norm=R.normalizer(transformed);
 const canon=a=>norm(nat(aliases(a)));
 const full=d=>d.groups.reduceRight((a,g)=>["bind","∀",g.name,g.ast,a],d.resultAst);
 function rawDecl(raw,name){
  const m=new RegExp("^(?:private )?(theorem|def)\\s+"+name+"\\b","m").exec(raw);
  if(!m)throw Error("missing "+name);
  const tail=raw.slice(m.index),end=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(tail.slice(m[0].length));
  const whole=tail.slice(0,end?m[0].length+end.index:tail.length).trim(),eq=whole.indexOf(":=");
  if(eq<0)throw Error("body "+name);
  return{kind:m[1],header:whole.slice(0,eq).trimEnd(),body:whole.slice(eq+2).trim(),whole};
 }
 for(const k of ["source","audit","draft","types_file","api_file","delta_file","nominal_file"]){
  check("current_exact_pin:"+k,equal(H.fingerprint(I[k].raw),I[k].pin),I[k].pin);
 }
 check("retained_reader_pin",equal(H.fingerprint(I.types.reader.text),I.types.reader.pin),I.types.reader.pin);
 check("retained_renderer_pin",equal(H.fingerprint(I.types.renderer.text),I.types.renderer.pin),I.types.renderer.pin);
 check("explicit_nat_transform_pin",equal(H.fingerprint(I.types.explicit_nat_binders.text),I.types.explicit_nat_binders.pin));
 check("nullary_conjecture_transform_pin",equal(H.fingerprint(I.types.zero_argument_alias.text),I.types.zero_argument_alias.pin));
 check("source_single_import",equal(I.source.raw.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenZeroDepartureCore"]));
 check("audit_single_import",equal(I.audit.raw.match(/^import .+$/gm),["import OneEightLow111FirstHitHeadElevenMinimalTerminalCore"]));
 const expectedOptions=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 8000000"];
 check("source_existing_options",equal(I.source.raw.match(/^set_option .+$/gm),expectedOptions));
 check("audit_existing_options",equal(I.audit.raw.match(/^set_option .+$/gm),expectedOptions));
 check("no_unsafe_source_audit",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(R.strip(I.source.raw)+"\n"+R.strip(I.audit.raw)));
 const declNames=[...I.source.raw.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 check("complete_source_declaration_inventory",declNames.length===22,{count:declNames.length,names:declNames});
 check("public_theorem_inventory",equal([...I.source.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]),I.types.interfaces.map(x=>x.name)));
 check("literal_theorem_inventory",equal([...I.audit.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]),I.types.interfaces.map(x=>x.literal)));
 const completeTypes=[];
 for(const spec of I.types.interfaces){
  const s=R.declaration(I.source.raw,spec.name),a=R.declaration(I.audit.raw,spec.literal);
  check("source_arity:"+spec.name,s.groups.length===spec.arity,{expected:spec.arity,actual:s.groups.length});
  check("literal_arity:"+spec.name,a.groups.length===spec.arity,{expected:spec.arity,actual:a.groups.length});
  check("ordered_input_names:"+spec.name,equal(s.groups.map(x=>x.name),a.groups.map(x=>x.name)));
  for(let j=0;j<s.groups.length;j++){
   check("complete_input_type:"+spec.name+":"+s.groups[j].name,equal(canon(s.groups[j].ast),canon(a.groups[j].ast)));
  }
  check("complete_result_type:"+spec.name,equal(canon(s.resultAst),canon(a.resultAst)));
  const cs=canon(full(s)),ca=canon(full(a));
  check("whole_dependent_type:"+spec.name,equal(cs,ca));
  completeTypes.push({name:spec.name,arity:spec.arity,canonical_type_fingerprint:H.fingerprint(JSON.stringify(cs)+"\n")});
  const expected="by\n  exact P196.Research.OneEightLow111FirstHitHeadElevenMinimalTerminal."+spec.name+(s.groups.length?" "+s.groups.map(x=>x.name).join(" "):"");
  check("literal_direct_ordered_application:"+spec.name,a.body===expected);
  const literalNames=new Set(a.header.match(/[A-Za-z_][A-Za-z0-9_\'.]*/g)||[]);
  const retainedAliases=Object.keys(I.types.definitions).filter(n=>literalNames.has(n));
  if(literalNames.has("Decimal196Conjecture"))retainedAliases.push("Decimal196Conjecture");
  check("literal_no_unexpanded_public_aliases:"+spec.name,retainedAliases.length===0,{remaining_short_aliases:retainedAliases,nominal_structures:"Fully qualified original records remain intentionally nominal."});
  check("public_proof_no_scalar_recomputation:"+spec.name,!/\b(?:omega|simp_all)\b/.test(s.body)&&(!/\bdecide\b/.test(s.body)||(spec.name==="same_profiled_head_eleven_minimal_terminal"&&(s.body.match(/\bdecide\b/g)||[]).length===2&&s.body.includes("profile.profiled.run.zero 0 (by decide)")&&s.body.includes("profile.profiled.run.zero 1 (by decide)"))));
 }
 const ns="P196.Research.OneEightLow111FirstHitHeadElevenMinimalTerminal",an=ns+"LiteralAudit";
 const expectedQ=I.types.interfaces.flatMap(x=>["#check "+ns+"."+x.name,"#print axioms "+ns+"."+x.name]);
 const expectedA=I.types.interfaces.flatMap(x=>["#check "+an+"."+x.literal,"#print axioms "+an+"."+x.literal]);
 check("source_all_six_ordered_queries",equal(I.source.raw.match(/^#(?:check|print axioms) .+$/gm),expectedQ));
 check("audit_all_six_ordered_queries",equal(I.audit.raw.match(/^#(?:check|print axioms) .+$/gm),expectedA));
 check("type_map_entry_count",Object.keys(I.types.definitions).length===47&&I.types.map_entry_count===47);
 for(const [name,d] of Object.entries(I.parent_types.definitions)){
  check("inherited_exact_template:"+name,equal(I.types.definitions[name],d));
 }
 for(const name of I.types.new_definition_names){
  const d=R.defFrom(I.source.raw,name),saved=I.types.definitions[name];
  check("current_template_complete:"+name,equal(d.params,saved.params)&&equal(d.ast,saved.ast)&&saved.authority.pin.git_blob_sha1===I.source.pin.git_blob_sha1);
 }
 check("original_nominal_record_input_exact",equal(I.types.nominal_structures.content,JSON.parse(I.nominal_file.raw)));
 for(const name of ["NongrowthRun","ProfiledRun","FullProfiledRun"]){
  const d=I.types.nominal_structures.content.structures[name];
  const fieldReach=name==="FullProfiledRun"?I.audit.raw.includes("Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun"):name==="ProfiledRun"?I.types.nominal_structures.content.structures.FullProfiledRun.raw.includes("profiled : ProfiledRun t L k d e"):I.types.nominal_structures.content.structures.ProfiledRun.raw.includes("run : NongrowthRun t L k d e");
  check("nominal_original_structure_retained:"+name,d.raw.startsWith("structure "+name+" ")&&/\bProp where\b/.test(d.raw)&&fieldReach);
 }
 for(const copy of I.api.copies){
  const a=R.declaration(I.source.raw,copy.name),b=R.declaration(I.dependencies[copy.source_key].raw,copy.name);
  check("zero_credit_copy:"+copy.name,a.header===b.header&&a.body===b.body&&copy.credit===0);
 }
 for(const api of I.api.rows){
  const d=rawDecl(I.dependencies[api.source_key].raw,api.name);
  check("exact_api_header:"+api.name,d.header===api.header&&equal(I.dependencies[api.source_key].pin,api.pin)&&(api.body===null||d.body===api.body));
 }
 const delta=I.delta;
 let forward=I.draft.raw;
 let unique=true;
 for(const e of delta.edits){unique=unique&&forward.split(e.before).length===2;forward=forward.replace(e.before,e.after);}
 let reverse=I.source.raw;
 for(const e of [...delta.edits].reverse()){unique=unique&&reverse.split(e.after).length===2;reverse=reverse.replace(e.after,e.before);}
 check("prefreeze_three_spans_unique",unique&&delta.edits.length===3);
 check("prefreeze_whole_forward",forward===I.source.raw);
 check("prefreeze_whole_inverse",reverse===I.draft.raw);
 check("prefreeze_all_proof_bodies_unchanged",declNames.every(n=>R.declaration(I.source.raw,n).body===R.declaration(I.draft.raw,n).body));
 check("prefreeze_all_propositions_alpha_equal",declNames.every(n=>equal(canon(full(R.declaration(I.source.raw,n))),canon(full(R.declaration(I.draft.raw,n))))));
 const body=n=>R.declaration(I.source.raw,n).body;
 check("whole_profiled_parent_is_first_conjunct",body("HeadElevenMinimalTerminalProfiled").includes("HeadElevenZeroDepartureProfiled t L W d e g ∧"));
 check("whole_global_parent_is_first_conjunct",body("FullHeadElevenMinimalTerminalCases").startsWith("FullHeadElevenZeroDepartureCases t L d ∧"));
 check("same_terminal_guards_in_conclusion",body("HeadElevenMinimalTerminalProfiled").includes("ZeroDepartureCore Q B W b j → j=b → W=2*b+3 →"));
 check("middle_entire_carry_tuple",body("MinimalTerminalCentre")==="let C := nextColumns B L\n  let D := nextColumns C L\n  c=b+1 ∧ Q (b+1)=16 ∧ B (b+1)=6 ∧ C (b+1)=13 ∧ D (b+1)=7 ∧\n  carry Q (b+1)=0 ∧ carry Q ((b+1)+1)=1 ∧\n  carry B (b+1)=1 ∧ carry B ((b+1)+1)=0 ∧\n  carry C (b+1)=0 ∧ carry C ((b+1)+1)=1");
 function replaceM(a){if(!Array.isArray(a))return a;if(a[0]==="id"&&a[1]==="m")return["op","-",["id","b"],["num","3"]];return a.map(v=>Array.isArray(v)?replaceM(v):v);}
 let oldLate=replaceM(R.parse(R.declaration(I.dependencies.late_source.raw,"LateZeroRunData").body));
 let newLate=R.parse(body("MinimalTerminalLateData"));
 check("same_late_time_room",equal(oldLate[2],newLate[2])&&equal(oldLate[3][2],newLate[3][2]));
 oldLate=oldLate[3][3];newLate=newLate[3][3];
 check("same_two_ancestor_binder_types",oldLate[0]==="bind"&&newLate[0]==="bind"&&equal(oldLate.slice(1,4),newLate.slice(1,4))&&equal(oldLate[4].slice(1,4),newLate[4].slice(1,4)));
 function fields(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...fields(a[3])]:[a];}
 const of=fields(oldLate[4][4]),nf=fields(newLate[4][4]);
 check("every_same_ancestor_field_retained",of.every((x,i)=>equal(x,nf[i]))&&nf.length===of.length+4,{original_fields:of.length,current_fields:nf.length});
 check("same_ancestor_extracted_once",body("same_minimal_terminal_earlier_ancestry").includes("secondMap,remaining⟩ := parent.2")&&body("same_minimal_terminal_earlier_ancestry").match(/:= parent\.2/g)?.length===1);
 check("same_ancestor_both_full_maps_used",body("same_minimal_terminal_earlier_ancestry").includes("pAdmissible eFlat secondMap")&&body("same_minimal_terminal_earlier_ancestry").includes("fGrow firstMap"));
 check("zero_middle_only_excluded_by_actual_first_hit",body("same_minimal_terminal_earlier_ancestry").includes("actual_even_high_head_palindrome")&&body("same_minimal_terminal_earlier_ancestry").includes("first (t-2) (Nat.sub_le _ _) palindrome"));
 check("actual_ancestor_positive_time_guard",body("same_minimal_terminal_earlier_ancestry").includes("(t-2) (W-1) f (by omega) fCanonical allEven high"));
 check("global_clock_restricts_original_first_hit",body("first_hit_full_head_eleven_minimal_terminal_cases").includes("s≤t-3")&&body("first_hit_full_head_eleven_minimal_terminal_cases").includes("Nat.le_trans beforeTime (Nat.sub_le _ _)"));
 check("global_parent_supplies_same_late_ancestry",body("first_hit_full_head_eleven_minimal_terminal_cases").includes("(parent.2 W g e incoming grow profile).2 b b core"));
 check("profile_width_map_from_whole_parent",body("same_profiled_head_eleven_minimal_terminal").includes("physicalParent.2.2.2.1")&&body("same_profiled_head_eleven_minimal_terminal").includes("physicalParent.2.2.2.2.1"));
 check("both_flat_maps_and_final_low_from_original_profile",body("same_profiled_head_eleven_minimal_terminal").includes("profile.profiled.run.zero 0")&&body("same_profiled_head_eleven_minimal_terminal").includes("profile.profiled.run.zero 1")&&body("same_profiled_head_eleven_minimal_terminal").includes("profile.profiled.final_low"));
 check("first_C_index_internal_symmetry",body("minimal_terminal_physical").includes("first_high_le_reflection C L c")&&body("minimal_terminal_physical").includes("have cIndex : c=b+1 := by omega"));
 check("middle_even_from_original_admissibility",body("minimal_terminal_physical").includes("qAdmissible.2.2.2.2 (b+1) qMiddleInside qCentre"));
 check("centre_carry_equations_share_physical_indices",body("minimal_terminal_physical").includes("W-1-b=(b+1)+1")&&body("minimal_terminal_physical").includes("L-1-(b+1)=(b+1)+1"));
 check("five_closed_Lean_scalar_cases_only",body("middle_scalar").includes("x=10 ∨ x=12 ∨ x=14 ∨ x=16 ∨ x=18")&&body("middle_scalar").includes("rcases xCases with rfl | rfl | rfl | rfl | rfl <;> simp_all"));
 check("actual_even_API_full_guards",I.api.rows.find(x=>x.name==="actual_even_high_head_palindrome").header.includes("(ht : 0 < t)")&&I.api.rows.find(x=>x.name==="actual_even_high_head_palindrome").header.includes("(hcan : Canonical (orbit 196 t) d L)")&&I.api.rows.find(x=>x.name==="actual_even_high_head_palindrome").header.includes("PaperEvenProfiles.AllEven"));
 check("no_extra_outer_hypotheses",[9,7,0].every((n,i)=>R.declaration(I.source.raw,I.types.interfaces[i].name).groups.length===n));
 const failures=rows.filter(x=>!x.pass);
 return{schema:"p196-minimal-terminal-current-author-comparisons-v1",source:I.source.pin,audit:I.audit.pin,total:rows.length,passed:rows.length-failures.length,failed:failures.length,rows,complete_types:completeTypes,scope:"Current static source/literal/API and exact preservation comparisons only. No Lean/native, provider, finite inverse, orbit, old author, or historical suite was executed."};
}
