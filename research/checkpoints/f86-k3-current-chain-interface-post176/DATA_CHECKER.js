function verifyGlobalLeafInterface(inputs, types, map, recipe, fingerprint) {
  const checks=[];
  function check(id,passed,detail){checks.push({id,passed:!!passed,...(detail===undefined?{}:{detail})});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("exact_recipe_input_count",recipe.inputs.length===17);
  check("exact_input_keys",eq(Object.keys(inputs).sort(),recipe.inputs.map(x=>x.id).sort()));
  for(const row of recipe.inputs){
    const actual=fingerprint(inputs[row.id]);
    for(const key of ["bytes","sha256","git_blob_sha1","mode"])
      check("input_"+row.id+"_"+key,actual[key]===row[key]);
  }
  const canonical=JSON.parse(inputs.canonical_obligations);
  const leaf=canonical.cases.find(x=>x.id==="K3_NOT_NINE");
  check("unique_K3_leaf",canonical.cases.filter(x=>x.id==="K3_NOT_NINE").length===1);
  const owner=leaf.owners.reported_full_leaf_mathematics;
  check("historical_owner64",owner.owner===64);
  check("historical_exact_task",owner.task===map.ownership.reported_task);
  check("historical_fence2",owner.reported_fence===2);
  check("historical_live_authority_unverified",owner.current_lease_liveness_verified===false);
  check("historical_full_leaf_open",owner.full_leaf_closed===false);
  check("map_no_current_lease_assertion",map.ownership.current_lease_liveness_verified===false);
  check("map_no_leaf_closure",map.ownership.full_leaf_closed===false);
  check("original_goal_retains_full_tuple",leaf.goal==="Common H plus complete SAME k=3/E1≠9 case ⇒ False, or exhaustive closed refinement.");
  check("profile_clock_guard_is_E1_equals9",inputs.one_nine_clock_profile.includes("three : k = 3 → columnSum e L 1 = 9 → EarlierClock t W g"));
  check("entry_profile_same_tuple",inputs.one_nine_entry_profile.includes("OneNineEntryProfiledRun"));
  const globalInputs={first_hit_exclusion:"first_hit_reduction",first_hit_equivalence:"first_hit_reduction",k3_full_head:"k3_head",k3_full_forward:"k3_forward",accepted_outer_forward:"accepted_outer_forward"};
  for(const [id,input] of Object.entries(globalInputs)){
    check("global_declaration_"+id,inputs[input].includes(types.global[id]+" := by"));
    check("global_no_proof_in_type_"+id,!types.global[id].includes(" := by"));
  }
  check("global_original_first_hit_False_goal",types.global.first_hit_exclusion.endsWith("FinalCases t L d → False"));
  check("full_leaf_terminal_firsthit",types.global.k3_full_forward.includes("(hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))"));
  check("full_leaf_same_selected_profile",types.global.k3_full_forward.includes("(hfull : OneNineClockProfiledRun t L 3 W d e g)"));
  check("full_leaf_notnine",types.global.k3_full_forward.includes("(hnine : columnSum e L 1 ≠ 9)"));
  check("full_leaf_headcases_retained",types.global.k3_full_forward.includes("HeadCases (columnSum g W 0) (columnSum g W 1)"));
  check("full_leaf_forward_is_conditional",types.global.k3_full_forward.includes("(columnSum e L 0 = 2 → columnSum e L 1 = 4 →"));
  check("forward_retains_incoming_two_alternatives",inputs.k3_forward.includes("(columnSum g W 1 = 2 ∨ columnSum g W 1 = 11)"));
  check("historical_25_heads_bound",leaf.owners.reported_finite_native_intake.complete_head_cases===25);
  check("historical_23_complements_bound",leaf.owners.reported_finite_native_intake.explicit_complement_cases===23);
  check("four_current_targets",types.targets.length===4);
  for(const t of types.targets){
    check(t.id+"_full_source_type_in_exact_source",inputs[t.source_input].includes("theorem "+t.endpoint.split(".").pop()+t.source_type+" := by"));
    check(t.id+"_literal_audit_type_in_exact_audit",inputs[t.audit_input].includes(t.literal_audit_type));
    check(t.id+"_exact_current_telescope",t.source_type.startsWith(types.current_public_telescope+" :"));
    check(t.id+"_source_type_initial_LF",t.source_type.startsWith("\n"));
    check(t.id+"_audit_type_initial_LF",t.literal_audit_type.startsWith("\n"));
    check(t.id+"_five_literal_antecedents",t.source_type.includes(types.current_five_conclusion_implications));
    for(const k of ["bytes","sha256","git_blob_sha1"])
      check(t.id+"_source_type_"+k,fingerprint(t.source_type)[k]===t.source_type_identity[k]);
    for(const k of ["bytes","sha256","git_blob_sha1"])
      check(t.id+"_audit_type_"+k,fingerprint(t.literal_audit_type)[k]===t.literal_audit_type_identity[k]);
    check(t.id+"_no_proof_assignment_in_bound_types",!t.source_type.includes(" := by")&&!t.literal_audit_type.includes(" := by"));
  }
  const receipt=JSON.parse(inputs.accepted_three_fifteenth_receipt);
  check("genuine_prior_root_admission",receipt.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION");
  check("admitted_exactly_one_module",receipt.accepted_modules===1);
  check("admitted_exactly_one_endpoint",receipt.accepted_endpoints===1);
  check("admitted_target_unique",receipt.targets.length===1);
  const admitted=receipt.targets[0], first=types.targets[0];
  check("admitted_module_join",admitted.module===first.module);
  check("admitted_full_source_type_join",admitted.complete_source_type===first.source_type);
  check("admitted_full_literal_audit_join",admitted.complete_literal_audit_type===first.literal_audit_type);
  check("admitted_original17_14_five",admitted.original_binders===17&&admitted.original_premises===14&&admitted.conclusion_implications===5);
  check("admitted_extra_premises_exact_empty_list",Array.isArray(admitted.additional_public_premises)&&admitted.additional_public_premises.length===0);
  check("admitted_source_hash",admitted.source_sha256===fingerprint(inputs.accepted_three_fifteenth_source).sha256);
  check("admitted_audit_hash",admitted.audit_sha256===fingerprint(inputs.accepted_three_fifteenth_audit).sha256);
  check("admitted_three_ordered_stages",eq(admitted.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
  check("admitted_three_passes",admitted.stages.every(x=>x.status==="passed"&&x.returncode===0));
  check("first_target_accepted_status_preserved",first.status==="ROOT_NATIVE_ACCEPTED");
  for(const t of types.targets.slice(1))
    check(t.id+"_pending_native_preserved",t.status==="SOURCE_APPROVED_NATIVE_PENDING");
  const imports=JSON.parse(inputs.current_accepted57).imports;
  check("current_accepted_context_exact57",imports.length===57&&new Set(imports.map(x=>x.module)).size===57);
  check("accepted_first_present",imports.some(x=>x.module===first.module&&x.source.sha256===admitted.source_sha256));
  const outer=imports.filter(x=>x.module==="P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix");
  check("accepted_outer_forward_unique",outer.length===1);
  check("accepted_outer_forward_exact_source",outer.length===1&&outer[0].source.sha256===fingerprint(inputs.accepted_outer_forward).sha256);
  for(const name of ["FirstHitReduction","OneNineClockFrontier","K3NotNineHeadRefinement","K3NotNineForwardRefinement"])
    check("local_import_list_omits_"+name,!imports.some(x=>x.module.endsWith("."+name)));
  check("alignment_reuses_existing_map",canonical.existing_interface_map.selected_outer11_row_map.local_start==="u=s−6");
  check("alignment_seven_rows",map.alignment.rows.length===7);
  check("alignment_exact_equations",eq(map.alignment.equations,["u=tau-6","tau=u+6","W=ell","Lambda=ell+1"]));
  check("local_clock_explicit",map.current_contract.clock==="0001000");
  check("original_contract_6data11premises",map.original_global_contract.data_arguments===6&&map.original_global_contract.proof_premises===11);
  check("local_contract_3data14premises",map.current_contract.data_arguments===3&&map.current_contract.proof_premises===14);
  check("local_and_global_total17_retained",map.original_global_contract.binders===17&&map.current_contract.binders===17);
  check("current_new_selectors_are_conditional",eq(map.current_contract.further_conditional_selectors,["U10=14","U14=3","U15=9"]));
  check("six_explicit_caller_obligations",map.missing_original_caller_obligations.length===6);
  check("no_new_acceptance",map.evidence_status.no_new_acceptance===true);
  check("no_new_actions",Object.values(map.data_scope).every(x=>x===0));
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL_INTERFACE_DATA":"PASS_INTERFACE_TEXT_BINDINGS_ONLY",checks,check_count:checks.length,failed_count:failed.length,scope:"Exact text, type, receipt and metadata joins only. These checks do not prove a global caller implication, branch closure or a Lean theorem.",execution:"Cloud JavaScript DATA only",project_execution:0,native_acceptance_added:false};
}
