function verifyFamilySourceRepair(input, digestText) {
  const checks = [];
  const check = (id, value, detail) => checks.push({id, pass: !!value, detail});
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const lines = (s, re) => s.split("\n").filter(x => re.test(x));
  const count = (s, x) => s.split(x).length - 1;
  const endpoint = "seven_predecessor_nine_step_unbounded_central_family";
  const marker = "/-- An unbounded-width family with the complete SAME seven-plus-nine window.";
  const helpersMarker = "/-! Private proof boundaries keep canonical choice and the concrete history";
  const head = (s, declaration) => {
    const start = s.indexOf(declaration);
    if (start < 0) throw new Error("missing declaration " + declaration);
    const end = s.indexOf(" := by\n", start);
    if (end < 0) throw new Error("missing proof " + declaration);
    return s.slice(start, end);
  };
  const type = (s, declaration) => {
    const h = head(s, declaration);
    return h.slice(h.indexOf(" :\n") + 3);
  };
  const declarations = s => [...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)]
    .map(m => ({private: !!m[1], kind: m[2], name: m[3]}));
  const old = input.original_source, current = input.repaired_source;
  const audit = input.repaired_audit;
  const originalPin = digestText(old), currentPin = digestText(current), auditPin = digestText(audit);
  check("original_source_complete_pin", same(originalPin, input.expected.original_source), originalPin);
  check("repaired_source_complete_pin", same(currentPin, input.expected.repaired_source), currentPin);
  check("original_audit_complete_pin", same(digestText(input.original_audit), input.expected.audit), digestText(input.original_audit));
  check("repaired_audit_complete_pin", same(auditPin, input.expected.audit), auditPin);
  check("audit_byte_identical", audit === input.original_audit, "The complete imported audit is unchanged.");
  check("source_utf8_final_newline", current.endsWith("\n"), "Source has its original final newline.");
  check("exact_two_repair_regions", input.patches.length === 2, input.patches.map(x => x.id));
  let forward = old, inverse = current;
  for (const p of input.patches) {
    check("unique_forward_" + p.id, count(forward, p.before) === 1, "One exact source region.");
    forward = forward.replace(p.before, p.after);
  }
  for (const p of input.patches.slice().reverse()) {
    check("unique_inverse_" + p.id, count(inverse, p.after) === 1, "One exact inverse region.");
    inverse = inverse.replace(p.after, p.before);
  }
  check("full_forward_reconstruction", forward === current, "Both exact substitutions reconstruct all repaired source bytes.");
  check("full_inverse_reconstruction", inverse === old, "Both inverse substitutions reconstruct all original source bytes.");
  check("imports_exact", same(lines(old, /^import /), lines(current, /^import /)), lines(current, /^import /));
  check("all_options_exact", same(lines(old, /^set_option /), lines(current, /^set_option /)), lines(current, /^set_option /));
  check("namespace_and_open_exact", same(lines(old, /^(namespace |open |end )/), lines(current, /^(namespace |open |end )/)), lines(current, /^(namespace |open |end )/));
  const oldDecls = declarations(old), newDecls = declarations(current);
  check("public_declaration_inventory_exact",
    same(oldDecls.filter(x => !x.private), newDecls.filter(x => !x.private)),
    newDecls.filter(x => !x.private));
  const oldPrefix = old.slice(0, old.indexOf(marker));
  const newPrefix = current.slice(0, current.indexOf(helpersMarker));
  check("all_prior_declarations_except_modulo_exact",
    newPrefix.replace(input.patches[0].after, input.patches[0].before) === oldPrefix,
    "All four public definitions and every prior private theorem except the modulo proof stay byte-identical.");
  check("public_head_type_exact",
    head(old, "theorem " + endpoint) === head(current, "theorem " + endpoint),
    "The complete public name, binder, and type are unchanged.");
  check("private_wrapper_full_type_exact",
    type(old, "theorem " + endpoint) === type(current, "private theorem family_seed_window"),
    "The wrapper concludes the exact public type without assumptions.");
  check("audit_full_public_type_exact",
    type(old, "theorem " + endpoint) === type(audit, "example (B : Nat)"),
    "The unchanged audit repeats the complete endpoint type.");
  const oldTail = old.slice(old.indexOf("\n#print axioms "));
  const newTail = current.slice(current.indexOf("\n#print axioms "));
  check("printed_axioms_and_namespace_tail_exact", oldTail === newTail, newTail);
  check("final_public_proof_is_private_application",
    current.includes(head(current, "theorem " + endpoint) + " := by\n  exact family_seed_window B\n"),
    "The public proof is a single application.");
  const expectedHelpers = [
    "initial_canonical_history", "represented_central_history", "width_fits_fixed_spacing",
    "pumping_seed_residues", "window_from_abstract_history", "family_seed_window"
  ];
  const added = newDecls.filter(x => !oldDecls.some(y => y.name === x.name));
  check("exact_six_added_private_theorems",
    same(added, expectedHelpers.map(name => ({private: true, kind: "theorem", name}))),
    added);
  check("no_new_public_definitions", newDecls.filter(x => x.kind === "def").length === 4, "packetOffset, packetFactor, pumpingFactor, pumpingSeed.");
  check("modulo_proof_uses_induction",
    input.patches[0].after.includes("induction a with\n  | zero => rfl\n  | succ a ih =>\n    rewrite [Nat.pow_succ, Nat.mul_mod, ih]\n    rfl"),
    "The base and inductive arithmetic use existing APIs.");
  check("unavailable_pow_mod_removed", !current.includes("Nat.pow_mod"), "No unavailable constant remains.");
  check("pow_succ_and_mul_mod_already_used", old.includes("Nat.pow_succ") && old.includes("Nat.mul_mod"), "Both identifiers already occur in the original private source.");
  check("no_proof_escape_tokens", !/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(current), "Static token check only; kernel acceptance remains pending.");
  check("no_new_evaluation_commands", !/^#(eval|reduce|run|check)\b/m.test(current), "Only the original printed axiom command is present.");
  check("no_linter_suppression", !/set_option[^\n]*linter/.test(current), "No linter option is introduced.");
  const assemblyStart = current.indexOf("private theorem window_from_abstract_history");
  const wrapperStart = current.indexOf("private theorem family_seed_window");
  const assembly = current.slice(assemblyStart, wrapperStart);
  check("assembler_abstracts_concrete_history",
    !/iterPairs|initialColumns|initialDigits|3049191999135602001740806000|pumpingFactor|pumpingSeed|packetFactor/.test(assembly),
    "The assembler operates on abstract B/n/m/F/D/W/Q and explicit evidence.");
  check("assembler_fourteen_conjunct_obligations",
    assembly.includes("refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩"),
    "No output conjunct was omitted.");
  const wrapperBodyStart = current.indexOf(" := by\n", wrapperStart);
  const wrapper = current.slice(wrapperBodyStart, current.indexOf(marker));
  check("wrapper_no_omega_simp_or_choose",
    !/\b(omega|simp|simpa|Classical\.choose)\b/.test(wrapper),
    "The concrete instantiation applies separately proved opaque lemmas.");
  check("canonical_choice_confined_to_private_helper",
    count(current, "Classical.choose (hrepresentation t)") === 1 &&
    current.indexOf("Classical.choose (hrepresentation t)") < current.indexOf("private theorem represented_central_history"),
    "Canonical representative choice occurs only in initial_canonical_history.");
  check("width_arithmetic_is_scalar",
    current.includes("private theorem width_fits_fixed_spacing (w t : Nat)\n    (hw : w ≤ 28 + t) (ht : t ≤ 17) : w < 46 := by\n  omega"),
    "The width bound is proved before instantiating the closed history.");
  check("carry_transport_retains_same_cut_bound",
    current.includes("(W t) (hr t) (W t - j) (Nat.sub_le _ _)"),
    "Carry congruence is applied only through the bounded cut.");
  check("all_low_transfer_uses_column_equality",
    current.includes("rw [hr t i hi]\n    exact hl i hi"),
    "Every low-column comparison is transported through the represented column.");
  check("residues_keep_original_accepted_projections",
    current.includes("residue_zero_ancestor_numeral_realizes_columns.2.2.1") &&
    current.includes("residue_zero_ancestor_numeral_realizes_columns.2.2.2"),
    "Both seed residues remain accepted witness conclusions.");
  check("terminal_and_preterminal_palindromes_preserved",
    assembly.includes("(hpal 17 (by decide)).mpr hfirst") &&
    assembly.includes("hbefore k ((hpal k.val (by have h := k.isLt; omega)).mp hk)"),
    "The same numeric trajectory is preserved by the palindrome equivalence.");
  const acceptance = JSON.parse(input.partial_acceptance);
  check("original_partial_acceptance_identity",
    acceptance.run_id === 51886870145 && acceptance.job_id === 160418982033 &&
    acceptance.status === "FINITE_COPY_FULL1_ACCEPTED_FAMILY_SOURCE_FAILED",
    {run_id: acceptance.run_id, job_id: acceptance.job_id, status: acceptance.status});
  check("original_partial_acceptance_pin",
    same(digestText(input.partial_acceptance), input.expected.partial_acceptance),
    digestText(input.partial_acceptance));
  check("two_actual_failed_source_sites",
    acceptance.failed_family.source_commit === "c1ae8f32fa0267ac864aeda512201131be98fe91" &&
    acceptance.failed_family.errors.length === 2 &&
    input.diagnostic.includes("unknown constant 'Nat.pow_mod'") &&
    input.diagnostic.includes("(kernel) deep recursion detected"),
    acceptance.failed_family.errors);
  check("failed_family_not_accepted",
    acceptance.failed_family.object_produced === false &&
    acceptance.failed_family.accepted_endpoints === 0 &&
    acceptance.failed_family.self_referential_failed_axiom_print_is_not_acceptance === true,
    acceptance.failed_family);
  check("accepted_copy_reexecution_forbidden",
    acceptance.next_native_scope.accepted_copy_reexecution === 0 &&
    acceptance.unchanged_rerun_authorized === false,
    acceptance.next_native_scope);
  check("accepted_copy_source_pin_retained",
    acceptance.accepted_source.commit === "cad713745c725bdb7f5cc025505ba4210a4bb8bf" &&
    acceptance.accepted_source.sha256 === "88d26ef81502ba5441215b5f442b893f4de6285a4226c7486423ce2814748806",
    acceptance.accepted_source);
  check("published_pair_full_readbacks",
    input.pair_readbacks.length === 2 &&
    input.pair_readbacks.every(x => x.full_content_equal && x.reported_git_blob_equal &&
      x.commit === "4de6c89fa4d430bde6b928f5674e8028eb4710b5"),
    input.pair_readbacks);
  const failed = checks.filter(x => !x.pass);
  return {
    schema: "p196-family-two-error-author-source-checks-v1",
    status: failed.length ? "AUTHOR_STATIC_CHECKS_FAILED" : "AUTHOR_STATIC_CHECKS_PASS_NATIVE_PENDING",
    source_commit: "4de6c89fa4d430bde6b928f5674e8028eb4710b5",
    checks, passed: checks.length - failed.length, failed: failed.length,
    independent_review: null, compilation: null, official_same_object_replay: null,
    full_imported_audit_execution: null, measured_recursion_improvement: null,
    original196_status: "UNRESOLVED"
  };
}
