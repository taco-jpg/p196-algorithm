return function current246Structure(input) {
  const U=new Function(input.type_utilities+";return {decls,telescope};")();
  const source=U.decls(input.source),audit=U.decls(input.audit),parent=U.decls(input.source244),lower=U.decls(input.lower_source);
  const observations=[];const add=(id,pass,evidence={})=>observations.push({id,pass,...evidence});
  const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
  const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
  const expectedNames=["same_base_two_lower_one_eighteen_return","same_small_low110_four_six_eleven_base_two_eighteen_refinement"];
  add("source_exact_two_imports",JSON.stringify(imports(input.source))===JSON.stringify(["OneEightLow111FourBaseTwoLowerOne","OneEightLow111LowerReturn"]));
  add("audit_exact_sole_import",JSON.stringify(imports(input.audit))===JSON.stringify(["OneEightLow111FourBaseTwoEighteenReturn"]));
  const expectedCommands=expectedNames.flatMap(n=>["#check "+n,"#print axioms "+n]);
  add("source_four_ordered_commands",JSON.stringify(commands(input.source))===JSON.stringify(expectedCommands),{commands:commands(input.source)});
  add("audit_four_ordered_commands",JSON.stringify(commands(input.audit))===JSON.stringify(expectedNames.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n])),{commands:commands(input.audit)});
  for(const k of ["source","audit"]){
    const raw=input[k].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    add(k+".no_admitted_or_unsafe_proof",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/^#print axioms[^\n]*/gm,"")));
    add(k+".no_executable_commands",!/^#(?:eval|run|exec)\b|(^|\n)\s*run_cmd\b/m.test(raw));
    add(k+".no_linter_disable",!/set_option\s+(?:linter\.\w+|warningAsError)\s+false/.test(raw));
    add(k+".autoImplicit_false",/^set_option autoImplicit false$/m.test(raw));
    add(k+".async_false",/^set_option Elab\.async false$/m.test(raw));
  }
  for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"]){
    const a=source.find(x=>x.name===name),b=parent.find(x=>x.name===name);
    add("zero_credit_exact_helper."+name,!!a&&!!b&&a.block===b.block,{new_credit:0});
  }
  const natHelpers=["eighteen_reflected_bits","inside_extended","inside_of_room","offset_after_start","previous_before_finish","interval_reconstruction","nine_zero_low110_scalar","matched_zero_low110_scalar","matched_four_seven_not_head"];
  for(const name of natHelpers){
    const d=source.find(x=>x.name===name);
    add("new_nat_only_helper."+name,!!d&&d.private&&!/\b(P|U|W|L|carry|Admissible|nextColumns|Matched|LowerMismatch|UpperMismatch)\b/.test(d.header.replace(name,"")));
  }
  const core=source.find(x=>x.name===expectedNames[0]),wrapper=source.find(x=>x.name===expectedNames[1]);
  add("core_one_accepted_lower_return_application",(core.body.match(/\bsame_lower_head_ten_finite_matched_return\b/g)||[]).length===1);
  add("wrapper_one_parent_application",(wrapper.body.match(/\bsame_small_low110_four_six_eleven_base_two_refinement\b/g)||[]).length===1);
  add("wrapper_one_current_core_application",(wrapper.body.match(/\bsame_base_two_lower_one_eighteen_return\b/g)||[]).length===1);
  add("public_proofs_no_omega",![core,wrapper].some(x=>/\bomega\b/.test(x.body)));
  const supplier=lower.find(x=>x.name==="same_lower_head_ten_finite_matched_return");
  add("accepted_lower_supplier_exact_public10",U.telescope(supplier.header).args.length===10);
  add("accepted_lower_call_uses_original_k",core.body.includes("same_lower_head_ten_finite_matched_return P U W k\n      hP hGrowP hPU hP0 inside lower"));
  add("same_later_tuple_reassembled",core.body.includes("exact ⟨finish,base,after,before,baseBound,matched,emission,run,allFrames,allRows,endpoint⟩"));
  add("same_original_tuple_reassembled",wrapper.body.includes("refine ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩"));
  add("entire_original_parent_returned",wrapper.body.includes("refine ⟨previous,?_⟩"));
  add("Q18_conclusion_introduced_after_state_return",core.body.includes("refine ⟨state,?_⟩\n  intro qEighteen"));
  add("original_witness_selected_once",(wrapper.body.match(/previous\.2 qFour uSix qEleven/g)||[]).length===1);
  add("new_source_no_original_finite_exit_reproof",(input.source.match(/\bsame_lower_head_ten_finite_matched_return\b/g)||[]).length===1);
  const admission=JSON.parse(input.lower_admission);
  const accepted=admission.modules.find(x=>x.module==="OneEightLow111LowerReturn");
  add("exact_old_lower_admission_is_three_pass",accepted?.status==="THREE_PASS_COMPONENT"&&accepted.object?.sha256==="12f9c2bcee71ed2fc9c5f72a25a17f229a6d19fec67c5eaee2b3a43b8c320d99");
  add("old_partial_archive_qualifications_retained",admission.modules.find(x=>x.module==="HeadTenTransientPositiveReturn")?.status==="OBJECT_RETAINED_UNACCEPTED");
  return {schema:"p196-source246-current-structure-comparisons-v1",observations,
    passed:observations.filter(x=>x.pass).length,total:observations.length,
    failures:observations.filter(x=>!x.pass),author_and_old_suites:0,native_execution:0};
};