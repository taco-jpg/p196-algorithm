function checkWidthFiveSource(input,H,P) {
  const checks=[];
  const check=(name,pass,details=null)=>checks.push({name,pass:!!pass,details});
  const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  check("complete_source_pin",pin(H(input.source),input.source_pin));
  check("complete_audit_pin",pin(H(input.audit),input.audit_pin));
  check("complete_foundation_pin",pin(H(input.foundation.body),input.foundation.pin));
  check("complete_saved_acceptance_pin",pin(H(input.accepted_restoration.body),input.accepted_restoration.pin));
  check("complete_current_closure_pin",pin(H(input.project_closure.body),input.project_closure.pin));
  check("complete_git_metadata_pin",pin(H(input.original_git_bindings.body),input.original_git_bindings.pin));
  check("exact_module",input.module==="P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction");
  check("exact_endpoint",input.endpoint==="actual196_eighteen_eighteen_four_width_five_impossible");
  check("foundation_only_import",JSON.stringify([...input.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  check("audit_import_exact",input.audit.startsWith("import "+input.module+"\n"));
  check("source_namespace",input.source.includes("namespace "+input.module+"\n")&&input.source.endsWith("end "+input.module+"\n"));
  for(const which of ["source","audit"]){
    check(which+"_autoImplicit_false",input[which].includes("set_option autoImplicit false"));
    check(which+"_strict_unused_variables",input[which].includes("set_option linter.unusedVariables true"));
    check(which+"_namespace_scope",input[which].includes("open DecimalDigits Lychrel196"));
    check(which+"_one_public_axiom_print",input[which].split("#print axioms "+input.module+"."+input.endpoint).length===2);
    check(which+"_no_admit_or_axiom_declaration",!/^\s*(?:axiom|sorry|admit)\b/m.test(input[which])&&!/\b(?:sorry|admit|native_decide)\b/.test(input[which]));
  }
  check("source_async_false",input.source.includes("set_option Elab.async false"));
  check("no_new_decide_or_evaluation",!/#eval|\bdecide\b|\bnoPalindromeFor\b|\bfinite_check_196\b/.test(input.source));
  const decls=P.declarations(input.source);
  check("sole_public_declaration",decls.length===1&&!decls[0].private&&decls[0].kind==="theorem");
  check("public_name_exact",decls[0].name===input.endpoint);
  check("complete_raw_type",decls[0].raw_type===input.raw_type&&pin(H(decls[0].raw_type),input.raw_type_pin));
  check("six_exact_callers",JSON.stringify(P.explicitArguments(decls[0].raw_type))===JSON.stringify(["k","d","hc","h0","h1","h2"]));
  check("fixed_width_five_canonical_caller",input.raw_type.includes("(hc : Canonical (orbit 196 k) d 5)"));
  check("three_exact_column_hypotheses",input.raw_type.includes("(h0 : columnSum d 5 0 = 18)")&&input.raw_type.includes("(h1 : columnSum d 5 1 = 18)")&&input.raw_type.includes("(h2 : columnSum d 5 2 = 4)"));
  check("no_added_clock_or_width_caller",!input.raw_type.includes("(hk")&&!input.raw_type.includes("(hW")&&input.arguments.length===6);
  check("conclusion_false",input.raw_type.trim().endsWith(": False"));
  const audits=P.auditExamples(input.audit);
  check("one_complete_literal_imported_type",audits.length===1&&audits[0].raw_type===input.raw_type);
  check("complete_audit_application",audits[0].body.trim()===input.module+"."+input.endpoint+" "+input.arguments.join(" "));
  const expected=[["numeric196_width_bounds",1],["decimalLength_of_canonical",2],["palindrome_value_iff",1],["no_palindrome_through_100",1]];
  const foundationDecls=P.declarations(input.foundation.body);
  check("four_existing_public_suppliers",input.public_dependencies.length===4);
  for(const [name,count]of expected){
    const d=input.public_dependencies.find(x=>x.name===name),actual=foundationDecls.find(x=>x.name===name);
    check("public_supplier_"+name,!!d&&!!actual&&!actual.private&&d.raw_type===actual.raw_type);
    check("direct_calls_"+name,input.source.split(name).length-1===count&&d.calls.length===count);
    check("no_private_copy_"+name,d.proof_body_copied===false&&!input.source.includes("theorem "+name));
  }
  check("same_width_equation",input.source.includes("have hW : W = 5 :=")&&input.source.includes("(orbit 196 k) e W he).symm.trans")&&input.source.includes("(orbit 196 k) d 5 hc)"));
  check("derived_clock_bound",input.source.includes("have hk9 : k ≤ 9 := by omega"));
  check("explicit_finite_clock_application",input.source.includes("no_palindrome_through_100 k (Nat.le_trans hk9 (by omega))"));
  for(const [i,j,n]of [[0,4,18],[1,3,18],[2,2,4]])
    check("same_column_equation_"+i,input.source.includes("change d "+i+" + d "+j+" = "+n+" at h"+i));
  for(const [i,n]of [[0,9],[1,9],[2,2],[3,9],[4,9]])
    check("forced_digit_"+i,input.source.includes("have hd"+i+" : d "+i+" = "+n+" := by omega"));
  check("all_five_position_cases",input.source.includes("i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4")&&input.source.includes("rcases hi' with rfl | rfl | rfl | rfl | rfl"));
  check("canonical_lead_and_digits_used",input.source.includes("palindrome_value_iff d 5 hc.2.1 (Or.inr hc.2.2.1)"));
  check("same_actual_value_transport",input.source.includes("simpa only [hc.2.2.2] using hpalValue"));
  const accepted=JSON.parse(input.accepted_restoration.body),record=accepted.coverage.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
  check("saved_restoration_is_existing_acceptance",accepted.status==="EXACT_ACCEPTED_DEPENDENCY_RESTORATION_ONLY"&&record?.evidence==="A6 original ledger");
  check("foundation_accepted_source_matches",record.files.some(x=>x.path==="lean/P196/Foundations/LychrelDigitSums.lean"&&x.bytes===input.foundation.pin.bytes&&x.sha256===input.foundation.pin.sha256));
  check("foundation_accepted_object_matches",record.files.some(x=>x.path.endsWith("LychrelDigitSums.olean")&&x.bytes===13922984&&x.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"));
  const closure=JSON.parse(input.project_closure.body).old_modules.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
  check("current_closure_same_source",closure.source_bytes===input.foundation.pin.bytes&&closure.source_sha256===input.foundation.pin.sha256);
  check("current_closure_same_acceptance_key",closure.canonical_replay_key===record.accepted_kernel_key&&record.accepted_kernel_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
  check("current_closure_existing_only",closure.status==="EXISTING_ORIGINAL_ACCEPTED_CONTEXT"&&closure.new_native_calls===0);
  const graft=JSON.parse(input.original_git_bindings.body).grafts.find(x=>x.path==="original-foundation-acceptance.json");
  check("saved_acceptance_git_binding",graft.git_blob===input.accepted_restoration.pin.git_blob&&graft.sha256===input.accepted_restoration.pin.sha256&&graft.origin_commit===input.accepted_restoration.origin.origin_commit);
  check("shared_outline_disclosed",input.ownership.delegating_owner==="Root95"&&input.ownership.source_author==="R134");
  check("issue_reservation_readback",input.ownership.reservation_readback_exact&&input.ownership.reservation_comment===8114305973);
  check("bounded_no_conflict_scope",input.ownership.issue_snapshot_count===256&&input.ownership.relevant_issue_matches.length===0&&input.ownership.exact_queries.every(x=>x.raw.structuredContent.results.length===0));
  check("no_new_orbit_enumeration",input.derivation.new_early_orbit_evaluation===false&&input.derivation.new_finite_checker===false&&input.derivation.new_scalar_census===false);
  check("no_forbidden_operation",Object.values(input.operations).every(x=>x===0));
  check("native_pending",input.status==="SOURCE_ONLY_UNCOMPILED_NATIVE_PENDING"&&input.api.current_native_acceptance===false);
  return {schema:"p196-eighteen-eighteen-four-width-five-author-checks-v1",status:checks.every(x=>x.pass)?"STATIC_SOURCE_API_PROVENANCE_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,operations:input.operations,qualification:"Static source/API/provenance checks only. The new Lean source is uncompiled. Accepted public theorems are applied without replaying their proofs or finite checker; no orbit enumeration or scalar census is executed."};
}
