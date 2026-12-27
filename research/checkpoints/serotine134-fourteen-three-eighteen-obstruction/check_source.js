function checkFourteenThreeEighteenSource(input,H,P) {
  const checks=[];
  const check=(name,pass,details=null)=>checks.push({name,pass:!!pass,details});
  const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(text,needle)=>text.split(needle).length-1;
  const balanced=text=>{const stack=[];for(const ch of text){if("([{".includes(ch))stack.push(ch);if(")]}".includes(ch)){if(stack.pop()!=="([{"[")]}".indexOf(ch)])return false;}}return stack.length===0;};
  check("complete_source_pin",samePin(H(input.source),input.source_pin));
  check("complete_audit_pin",samePin(H(input.audit),input.audit_pin));
  for(const key of ["foundation","previous_columns","generic","nine_eighteen","accepted_restoration","generic_acceptance","nine_acceptance"]){
    check("whole_input_pin_"+key,samePin(H(input[key].body),input[key].pin));
    check("immutable_origin_"+key,/^[0-9a-f]{40}$/.test(input[key].origin.commit||input[key].origin.origin_commit));
  }
  check("exact_module",input.module==="P196.Actual196NongrowthAdjacency.FourteenThreeEighteenIncomingObstruction");
  check("exact_endpoint",input.endpoint==="actual196_fourteen_three_eighteen_impossible");
  check("direct_imports",eq([...input.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual"]));
  check("audit_import",input.audit.startsWith("import "+input.module+"\n"));
  for(const [label,body] of [["source",input.source],["audit",input.audit]]){
    check(label+"_strict_preamble",body.includes("set_option autoImplicit false")&&body.includes("set_option Elab.async false")&&body.includes("set_option linter.unusedVariables true"));
    check(label+"_namespace_scope",body.includes("open DecimalDigits FoldedDecimal Lychrel196"));
    check(label+"_exact_axiom_print",count(body,"#print axioms "+input.module+"."+input.endpoint)===1);
    check(label+"_no_placeholder_or_native_decide",!(/\b(sorry|admit|axiom|native_decide)\b/.test(body)));
  }
  const ds=P.declarations(input.source),pub=ds.filter(d=>!d.private),d=pub[0],audit=P.auditExamples(input.audit);
  check("one_public_four_literal_private",pub.length===1&&ds.filter(d=>d.private).length===4);
  check("public_name",d.name===input.endpoint);
  check("public_raw_type_exact",d.raw_type===input.raw_type&&samePin(H(d.raw_type),input.raw_type_pin));
  check("public_seven_callers",eq(P.explicitArguments(d.raw_type),["k","W","d","hcanon","h0","h1","h2"]));
  check("raw_type_balanced",balanced(d.raw_type));
  check("literal_audit_type",audit.length===1&&audit[0].raw_type===d.raw_type);
  check("literal_audit_application",audit[0].body.includes("exact "+input.module+"."+input.endpoint+" k W d hcanon h0 h1 h2"));
  check("no_extra_public_guard",!d.raw_type.includes("0 < k")&&!d.raw_type.includes("≤ W")&&d.raw_type.trim().endsWith(": False"));
  check("exact_14_3_18_inputs",d.raw_type.includes("columnSum d W 0 = 14")&&d.raw_type.includes("columnSum d W 1 = 3")&&d.raw_type.includes("columnSum d W 2 = 18"));
  check("full_assembly_inverse",input.source===input.source_assembly.header+input.source_assembly.donors.map(x=>x.body).join("")+input.source_assembly.new_theorem+input.source_assembly.tail);
  for(const donor of input.source_assembly.donors){
    const source=input[donor.from],decl=P.declarations(source.body).find(x=>x.name===donor.name),copied=ds.find(x=>x.name===donor.name);
    check(donor.name+"_literal_accepted_body",!!decl&&decl.private&&decl.whole===donor.body&&copied.whole===donor.body);
    check(donor.name+"_body_pin",samePin(H(donor.body),donor.pin));
    check(donor.name+"_source_pin",samePin(source.pin,donor.source_pin));
    check(donor.name+"_accepted_source_digest",input.accepted_records[donor.from].source_sha256===source.pin.sha256);
  }
  check("four_private_names_exact",eq(ds.filter(x=>x.private).map(x=>x.name),["NgCell","ng_cell","ng_zero_zero","ng_0_1_eighteen_impossible"]));
  check("same_NgCell_definition",P.declarations(input.generic.body).find(x=>x.name==="NgCell").whole.trim()===P.declarations(input.nine_eighteen.body).find(x=>x.name==="NgCell").whole.trim());
  for(const key of ["generic","nine_eighteen"]){
    const receipt=JSON.parse(input[key==="generic"?"generic_acceptance":"nine_acceptance"].body);
    const rec=receipt.accepted.find(x=>x.source_sha256===input[key].pin.sha256);
    check(key+"_selected_acceptance_exact",!!rec&&eq(rec,input.accepted_records[key]));
    check(key+"_three_accepted_stages",rec&&rec.stage_receipts.length===3&&rec.stage_receipts.every(x=>x.status==="PASS"));
  }
  const restored=JSON.parse(input.accepted_restoration.body);
  for(const key of ["foundation","previous_columns"]){
    const rec=restored.coverage.find(x=>x.module===(key==="foundation"?"P196.Foundations.LychrelDigitSums":"P196.Direct196Overflow.ZeroGapASecondActual"));
    check(key+"_saved_accepted_source",!!rec&&rec.files.some(x=>x.path.endsWith(".lean")&&x.bytes===input[key].pin.bytes&&x.sha256===input[key].pin.sha256));
    check(key+"_accepted_kernel_key",!!rec&&/^[0-9a-f]{64}$/.test(rec.accepted_kernel_key));
  }
  const fds=P.declarations(input.foundation.body);
  for(const dep of input.public_dependencies){
    const decl=(dep.local_name==="previous_columns"?P.declarations(input.previous_columns.body):fds).find(x=>x.name===dep.local_name);
    check(dep.local_name+"_actual_public_type",!!decl&&!decl.private&&decl.raw_type===dep.raw_type&&samePin(H(dep.raw_type),dep.raw_type_pin));
    check(dep.local_name+"_direct_existing_application",input.source.includes(dep.local_name)&&dep.body_reproved===false&&dep.private_copied===false);
  }
  const p=input.source_assembly.new_theorem;
  check("numeric_width_same_current_row",p.includes("numeric196_width_bounds k")&&p.includes("hVW : V = W")&&count(p,"decimalLength_of_canonical")===2);
  check("both_numeric_bounds",p.includes("hloW : k + 11 ≤ 4 * W")&&p.includes("hhiW : 2 * W ≤ k + 7"));
  check("W3_reflection",p.includes("by_cases hw3 : W = 3")&&p.includes("hs02 : columnSum d W 0 = columnSum d W 2"));
  check("W4_reflection",p.includes("by_cases hw4 : W = 4")&&p.includes("hs12 : columnSum d W 1 = columnSum d W 2"));
  check("derived_width_and_clock",p.includes("hW5 : 5 ≤ W")&&p.includes("hk : 0 < k"));
  check("direct_public_previous_columns",count(p,"Direct196Overflow.ZeroGapASecondActual.previous_columns")===1&&p.includes("k W d hk hcanon"));
  check("same_predecessor_fields",p.includes("⟨r, L, hcanR, hwidth, hcolumns⟩")&&p.includes("let p : Nat → Nat := columnSum r L"));
  check("same_previous_canonical_admissibility",p.includes("(orbit 196 (k - 1)) r L hcanR"));
  check("full_width_join_retained",p.includes("hwidthP : nextWidth p L = W := hwidth")&&p.includes("hL : 4 ≤ L"));
  for(let i=0;i<3;i++)check("same_allcolumn_join_"+i,p.includes("(hcolumns "+i+" (by omega)).trans h"+i));
  check("complete_growth_split",p.includes("hcases : carry p L = 0 ∨ carry p L = 1")&&p.includes("rcases hcases with hng | hg"));
  check("NG_first_row_and_cuts",p.includes("p 0 = 7 ∧ carry p 1 = 0 ∧ carry p (L - 1) = 0"));
  check("NG_second_row_and_cuts",p.includes("p 1 = 1 ∧ carry p 2 = 0 ∧ carry p (L - 2) = 1"));
  check("NG_third_same_carry_terms",p.includes("ng_cell p L 2 0 1 18 ha (by omega) hng hn1.2.1 hn1.2.2 he2"));
  check("accepted_terminal_private_application",p.includes("exact ng_0_1_eighteen_impossible"));
  check("G_public_outer_emission",p.includes("folded_emission_overflow p L 0 (by omega) hg")&&p.includes("nextColumns p L 0 = (p 0 + carry p 0) % 10 + 1"));
  check("G_remainder_bound",p.includes("(p 0 + carry p 0) % 10 < 10")&&p.includes("Nat.mod_lt _ (by omega)"));
  check("no_new_scalar_census_or_finite_proof",!(/\b(native_decide|decide|fin_cases|interval_cases)\b/.test(ds.map(x=>x.body).join("\n"))));
  check("fresh_bounded_ownership",input.ownership.current_snapshot.count===257&&input.ownership.historical_snapshot.count===2500&&input.ownership.exact_queries.length===2&&input.ownership.exact_queries.every(x=>x.results.length===0));
  check("three_historical_matches_retained",input.ownership.historical_snapshot.complete_matching_comments.length===3);
  check("actual_reservation_readback",input.ownership.reservation_comment===8114684353&&input.ownership.reservation_readback_exact===true);
  check("shared_root_outline_disclosed",input.ownership.source_author==="R134"&&input.ownership.shared_outline==="Root95");
  check("all_operations_zero",Object.values(input.operations).every(x=>x===0));
  check("native_pending",input.status==="SOURCE_ONLY_UNCOMPILED_NATIVE_PENDING"&&input.api.current_native_acceptance===false);
  return {schema:"p196-fourteen-three-eighteen-author-checks-v1",status:checks.every(x=>x.pass)?"STATIC_SOURCE_API_PROVENANCE_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,operations:input.operations,qualification:"Static UTF8 source/API/accepted-origin checks only. No Lean execution, accepted proof replay, scalar enumeration, original acquisition or binary read. The all-times source remains uncompiled."};
}
