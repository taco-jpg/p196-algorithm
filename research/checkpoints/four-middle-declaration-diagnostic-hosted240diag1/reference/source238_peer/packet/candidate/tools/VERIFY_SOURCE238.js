function verifySource238(files,H) {
 const records=[];
 const check=(id,ok,detail={})=>{records.push({id,pass:!!ok,...detail});};
 const U=new Function(files["tools/TYPE_UTILITIES.js"]+"\nreturn {decls,telescope,leanTypeAST,eraseScopedLiteralLets,balanced};")();
 const source=files["draft/OneEightLow111TwelveMiddleSuccessor.lean"];
 const audit=files["draft/OneEightLow111TwelveMiddleSuccessorAudit.lean"];
 const parent=files["reference/SmallSurvivorSource.lean"],ancestor=files["reference/ActualAncestorPhaseClosure.lean"];
 const matched=files["reference/NineMatchedAncestorPorts.lean"];
 const ds=U.decls(source),pub=ds.filter(d=>d.kind==="theorem"&&!d.private),lits=U.decls(audit).filter(d=>d.kind==="theorem");
 const defNames=["TwelveMiddleLow011Entry","TwelveMiddleNextRows","TwelveMiddleNextPhase","TwelveMiddleMinimum","TwelveMiddleMaximum","TwelveMiddleSupport","SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport","Matched","LowerMismatch","UpperMismatch"];
 const defs=[source,parent,matched,ancestor].flatMap(s=>U.decls(s)).filter(d=>d.kind==="def"&&defNames.includes(d.name));
 const S=new Function(files["tools/STRICT_TYPE_UTILITIES.js"]+"\nreturn makeStrictReview;")()(U,defs);
 const expectedNames=["same_twelve_middle_low011_support","same_small_low110_twelve_middle_reduction"];
 check("sole_project_import",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111SmallSurvivorSuccessor"]));
 check("sole_audit_import",JSON.stringify(audit.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111TwelveMiddleSuccessor"]));
 check("two_public_names",JSON.stringify(pub.map(d=>d.name))===JSON.stringify(expectedNames));
 check("two_literal_names",JSON.stringify(lits.map(d=>d.name))===JSON.stringify(expectedNames.map(n=>"literal_"+n)));
 check("fifteen_definition_templates",defs.length===15&&new Set(defs.map(d=>d.name)).size===15);
 check("source_balanced",U.balanced(source));
 check("audit_balanced",U.balanced(audit));
 for(const [label,raw] of [["source",source],["audit",audit]]) {
  check(label+"_autoImplicit_false",raw.includes("set_option autoImplicit false"));
  check(label+"_async_false",raw.includes("set_option Elab.async false"));
  check(label+"_no_bypass",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b|set_option\s+linter/.test(raw)));
  check(label+"_no_native_command",!/#eval|IO\.FS|run_tac/.test(raw));
 }
 const publicTypes=[];
 for(let i=0;i<pub.length;i++) {
  const a=S.binders(pub[i].header),b=S.binders(lits[i].header);
  check("arity_"+i,a.args.length===[18,17][i]&&b.args.length===a.args.length);
  check("argument_names_"+i,JSON.stringify(a.args)===JSON.stringify(b.args));
  check("binder_group_count_"+i,a.groups.length===14&&b.groups.length===14);
  for(let j=0;j<a.groups.length;j++) {
   check("binder_names_"+i+"_"+j,JSON.stringify(a.groups[j].names)===JSON.stringify(b.groups[j].names));
   const c=S.compare(a.groups[j].type,b.groups[j].type);
   check("complete_binder_type_"+i+"_"+j,c.pass,{source_templates:c.source_expansions,literal_templates:c.literal_expansions});
  }
  const result=S.compare(a.result,b.result);
  check("whole_literal_result_"+i,result.pass,{source_templates:result.source_expansions,literal_templates:result.literal_expansions});
  check("no_conclusion_aliases_in_literal_"+i,!defNames.some(n=>new RegExp("\\b"+n+"\\b").test(b.result)));
  check("exact_literal_application_"+i,lits[i].body.trim()==="by\n  exact "+pub[i].name+" "+a.args.join(" "));
  publicTypes.push({source_name:pub[i].name,literal_name:lits[i].name,arity:a.args.length,source_header:pub[i].header,literal_header:lits[i].header,ordered_arguments:a.args});
 }
 const p=U.decls(parent).find(d=>d.name==="same_small_low110_surviving_next_support");
 const pBind=S.binders(p.header),aBind=S.binders(pub[1].header);
 check("original17_argument_order",JSON.stringify(pBind.args)===JSON.stringify(aBind.args));
 for(let j=0;j<pBind.groups.length;j++) check("whole_original17_input_"+j,S.compare(pBind.groups[j].type,aBind.groups[j].type).pass);
 const resultAst=U.leanTypeAST(aBind.result);
 check("whole_parent_left_conjunct",resultAst.op==="∧"&&JSON.stringify(S.canonical(resultAst.left))===JSON.stringify(S.canonical(U.leanTypeAST(pBind.result))));
 check("parent_called_exactly_once",(pub[1].body.match(/same_small_low110_surviving_next_support/g)||[]).length===1);
 check("same_retained_parent",pub[1].body.includes("have retained := previous")&&pub[1].body.includes("refine ⟨previous,?_⟩"));
 check("same_selected_returnedBase",pub[1].body.includes("obtain ⟨returnedBase,_lower,_upper,nextMatched,emission⟩ := q12 qTwelve")&&pub[1].body.includes("exact ⟨returnedBase,selectedBase,"));
 check("explicit_emission_index_alias",pub[1].body.includes("change U j=base+returnedBase at emission"));
 check("generic_application_all18",pub[1].body.includes("same_twelve_middle_low011_support P U W L j returnedBase\n      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet"));
 check("two_guards_only_in_conclusion",aBind.result.includes("L i=12 →")&&aBind.result.includes("(U (i+1)=5 ∨ U (i+1)=6) →")&&!aBind.groups.some(g=>g.type.includes("U (i+1)=5")));
 const helperRefs={row_bit:"SmallSurvivorSource",row_high:"SmallSurvivorSource",row_low:"SmallSurvivorSource",row_ng:"SmallSurvivorSource",room_after_nonhead:"SmallSevenLowerFour",head_ten_next_low_zero:"MatchedEightSecondSuccessor",reflected_eleven_low01_range:"MatchedEightSecondSuccessor"};
 const reuse=[];
 for(const [name,origin] of Object.entries(helperRefs)) {
  const local=ds.find(d=>d.name===name),provider=U.decls(files["reference/"+origin+".lean"]).find(d=>d.name===name);
  check("exact_reused_helper_"+name,!!provider&&local.block===provider.block);
  reuse.push({name,origin:"reference/"+origin+".lean",declaration:H.fingerprint(local.block),new_math_credit:0});
 }
 const gen=pub[0].body;
 const anchors={
  current_scalar_call:"five_six_low011_scalar (U i) (T i) (R i) (Q i) a b c",
  original_state_retained:"have originalState := state",
  internally_derived_room:"room_after_nonhead P W i hP inside hP0 notHead",
  same_matched_ancestor:"same_matched_ancestor_phase_step P U W i base",
  explicit_phase_alias:"change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase)",
  full_actual_next_rows:"have rows : TwelveMiddleNextRows U L j",
  all_one_obstruction:"have notAllOne : ¬(a=1 ∧ b=1 ∧ c=1)",
  q10_q18_exclusion:"have baseFourRange : base=4 → 11≤Q i ∧ Q i≤17",
  same_lower_ancestor:"same_lower_ancestor_phase_step\n          P U W j hP roomAfter hGrowP hPU lowerAt",
  actual_lower_contradiction:"have followingLarge : 9≤U (j+1)",
  low00_high00_contradiction:"have followingSmall := low00_high00_upper_bound",
  head_derived_room:"head_ten_next_low_zero P U W hP hGrowP hPU hP0",
  minimum_actual_row:"have fourRow : U j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=18",
  maximum_actual_free_R:"have qChoices : Q j=0 ∨ Q j=1",
  upper14_kept:"(base=4 ∧ UpperMismatch P W j ∧ U j=14)",
  actual_U_following_division:"carry U (j+1)=U j/10"
 };
 for(const [name,anchor] of Object.entries(anchors))check("proof_binding_"+name,gen.includes(anchor));
 const queries=raw=>[...raw.matchAll(/^#(check|print axioms) (\S+)$/gm)].map(m=>({command:m[1],name:m[2]}));
 const sq=expectedNames.flatMap(name=>[{command:"check",name},{command:"print axioms",name}]);
 const aq=expectedNames.flatMap(n=>[{command:"check",name:"literal_"+n},{command:"print axioms",name:"literal_"+n}]);
 check("source_four_ordered_commands",JSON.stringify(queries(source))===JSON.stringify(sq));
 check("audit_four_ordered_commands",JSON.stringify(queries(audit))===JSON.stringify(aq));
 const expectedRefs={
  "reference/SmallSurvivorSource.lean":"1a17abdd414655d401c1c4517140ec49e3f2457f",
  "reference/SmallSurvivorAudit.lean":"a7a035a93585db5c063a657a3c6ad6c4631e70c1",
  "reference/ActualAncestorPhaseClosure.lean":"fdceba699779055a93892e2d2d2a0c128eace654",
  "reference/NineMatchedAncestorPorts.lean":"90a72fe8753cfe837dcfd596fe04a62f54ccb7de",
  "reference/SmallSevenLowerFour.lean":"7c1bd11bc41ec5dfd63e5e7e73283edd30d8deae",
  "reference/MatchedEightSecondSuccessor.lean":"8693203476e2f9b2812f24b63c9ad54c61f0a85b",
  "reference/ADMITTED228.json":"90c0e2b005f8568e6dbef48e29d0daeea483b4d5"
 };
 for(const [path,pin] of Object.entries(expectedRefs))check("whole_reference_"+path,H.fingerprint(files[path]).git_blob_sha1===pin);
 return {status:records.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAIL_AUTHOR_DATA",comparisons:records.length,failures:records.filter(x=>!x.pass),records,public_types:publicTypes,reused_helpers:reuse,query_inventory:{source:sq,audit:aq},native_executions:0,old_source_suites:0};
}
