function inspectNewBridgeSource(input) {
  const checks = [];
  function check(id, pass, evidence) { checks.push({id, pass: !!pass, evidence}); }
  const s = input.source;
  const required = input.endpoints.map(x => x.split(".").pop());
  const prints = [...s.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm)].map(x => x[1]);
  check("S01_exact_print_order", JSON.stringify(prints) === JSON.stringify(required), prints);
  check("S02_two_exact_direct_imports", s.startsWith("import Init.Data.Array.Lemmas\nimport P196.FoldedDFAMonitor.NativeRefinements.NineAliasTupleCandidate0001\n"), "Standard array API plus exact current numeric module");
  check("S03_no_prohibited_proof_bypass", !/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s), "No sorry/admit/native_decide/custom axiom declaration");
  check("S04_three_new_range_certificates", (s.match(/decide \+kernel/g)||[]).length === 3, "Only stored-target range checks are introduced");
  check("S05_three_exact_table_references", [
    "tableTargetsBelow 994 UniformResidueParityData0001.transitions",
    "tableTargetsBelow 493 UniformProfileArithmeticData0001.profileTransitions",
    "tableTargetsBelow 5817 ThirdPreimageMinimization0001.quotientTransitions"
  ].every(x=>s.includes(x)), "No table is regenerated");
  check("S06_original_array_fallback_zero", s.includes("(rows.getD state #[]).getD symbol 0 < bound"), "Out-of-range defaults are empty row and zero");
  check("S07_old_base_bound_premise_present", input.numeric.includes("(hbase : PositiveTrieThirdProfileCandidate0001.step (baseState q) a <"), "Exact old source premise");
  check("S08_new_numeric_bound_no_hbase_parameter", s.includes("theorem numeric_step_bound (q a : Nat) :\n") && s.includes("(positive_trie_step_bound (NineAliasTupleCandidate0001.baseState q) a)"), "New range theorem supplies the old premise");
  check("S09_exact_unclamped_step", s.includes("step q a := ⟨NineAliasTupleCandidate0001.step q.val a, numeric_step_bound q.val a⟩"), "Fin constructor retains exact numeric value");
  check("S10_arbitrary_supplied_labeling", s.includes("def typedDFA (finalSlots : Nat → Nat → Bool)") && s.includes("final q center := finalAt finalSlots q.val center"), "No particular final labeling selected");
  check("S11_same_all_word_run", s.includes("((typedDFA finalSlots).run q xs).val =\n      NineAliasTupleCandidate0001.run q.val xs"), "Same starting state and word");
  check("S12_induction_uses_exact_step", s.includes("exact ih ((typedDFA finalSlots).step q a)"), "No physical edge or search induction");
  check("S13_optional_center_not_consumed", s.includes("(NineAliasTupleCandidate0001.run 0 w.pairs) w.center"), "pairs and center remain separate");
  check("S14_none_some_zero_distinct", s.includes("centerSlot none = 0 ∧ centerSlot (some 0) = 1"), "Exact eleven-slot convention");
  check("S15_legal_even_center_domain", s.includes("| some c => c ≤ 18 ∧ c % 2 = 0"), "LegalCenter is explicit");
  check("S16_finite_acceptance_legal_center_premise", s.includes("(w : Word) (hc : LegalCenter w.center)"), "No acceptance claim outside stored slot domain");
  check("S17_tuple_membership_not_Number_flattening", s.includes("decide ((q, slot) ∈ acceptingSlots)"), "Original tuple representation preserved");
  check("S18_constructor_center_mapping", input.constructor.includes("r.word.center===null?0:r.word.center/2+1"), "Retained constructor matches slot convention");
  check("S19_dfa_canonical_run", input.dfa.includes("xs.foldl M.step a") && input.dfa.includes("M.final (M.run M.start w.pairs) w.center = true"), "Canonical DFA API retained");
  check("S20_array_API_exact", input.arrayAPI.includes("as.all p = true ↔ ∀ (i : Nat) (_ : i < as.size), p as[i]"), "Pinned Lean 4.19 Array.all_eq_true");
  check("S21_decide_API_exact", input.prelude.includes("theorem of_decide_eq_true [inst : Decidable p] : Eq (decide p) true → p") && input.prelude.includes("abbrev Array.getD"), "Pinned extraction and default lookup APIs");
  check("S22_no_Closed_Safe_premise", !/^\s*\([^\n]*(?:Closed|Safe)[^\n]*\)/m.test(s), "The source does not assume closure to prove representation");
  check("S23_no_range_or_proof_execution_claim", input.scope.finite_obligations_evaluated === false && input.scope.compiler_invocations === 0 && input.scope.kernel_invocations === 0, "New Lean obligations remain unexecuted");
  check("S24_no_fake_complete_import_closure", input.prerequisites.complete_import_inventory === null && input.prerequisites.all_required_dependencies_FULL === false, "Uncompiled prerequisites are explicit");
  check("S25_prerequisite_two_identifier_forward", input.trieOriginal.split("child_prefixWord").length - 1 === 2 && input.trieOriginal.replaceAll("child_prefixWord", "child_prefix") === input.trieRepaired, "Two call names only");
  check("S26_prerequisite_two_identifier_inverse", input.trieRepaired.replace(/child_prefix (?=⟨s\.val, hs⟩)/g, "child_prefixWord ") === input.trieOriginal, "All other source bytes retained");
  check("S27_No_observed_prerequisite_failure_claim", input.trieFinding.compiler_observed_error === false, "Static name finding only");
  check("S28_no_acceptance_or_execution", input.scope.full_kernel_acceptance === false && input.scope.actual_compile === null && input.scope.object === null, "Source-only packet");
  return {schema:"p196.n398.bridge.current_static_source_comparisons.v1",status:checks.every(x=>x.pass)?"PASS_CURRENT_SOURCE_TEXT_BINDINGS_ONLY":"SOURCE_TEXT_FINDINGS",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,semantic_proof_execution:false,compiler_invocations:0,old_validator_invocations:0};
}
