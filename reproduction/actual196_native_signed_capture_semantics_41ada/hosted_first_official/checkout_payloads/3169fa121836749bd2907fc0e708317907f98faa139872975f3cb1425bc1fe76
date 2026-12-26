"use strict";
// Pure text/JSON metadata validation. This function never evaluates Lean.
return function validateSource(D, H) {
  const checks = [];
  function need(ok, name, detail = null) {
    checks.push({ name, pass: !!ok, detail });
  }
  function same(a, b) {
    return JSON.stringify(H.canonical(a)) === JSON.stringify(H.canonical(b));
  }
  function id(raw) { return H.identity(raw); }
  const S = D.source, I = D.inventory, E = D.endpoint_plan, C = D.contract;
  const sourceId = id(S);
  need(same(sourceId, I.source), "source_inventory_identity");
  need(same(sourceId, E.source), "source_endpoint_identity");
  need(same(sourceId, C.source), "source_contract_identity");
  need(sourceId.sha256 === "a8ef2b36534cb3f9dcccf454d4a49dc51536fd586d26ef116c3ba4a11b3855f4",
    "frozen_source_sha256");
  need(sourceId.bytes === 13047, "frozen_source_bytes");
  need(sourceId.git_blob === "1ff04f27cb357748418b12fa3a096edfdea6981f", "frozen_source_git_identity");
  const imports = [...S.matchAll(/^import (.+)$/gm)].map(m => m[1]);
  need(same(imports, I.direct_p196_imports), "exact_two_direct_imports");
  need(imports.length === 2, "two_direct_imports");
  need(!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(S), "no_proof_escape_text");
  need(!/^\s*(?:axiom|unsafe|opaque|partial)\s/m.test(S), "no_extra_axiom_or_unsafe_declaration");
  need(!/^\s*#(?:eval|reduce|check)\b/m.test(S), "no_subject_evaluation_command");
  need(!/^\s*(?:private\s+)?def\s+(?:LiteralHolds|ClauseHolds)\b/m.test(S), "existing_numeric_semantics_reused");
  const publicNames = [...S.matchAll(/^theorem ([A-Za-z_][A-Za-z0-9_]*)/gm)].map(m => m[1]);
  need(same(publicNames, E.endpoints.map(e => e.name)), "exact_three_public_endpoints");
  need(publicNames.length === 3 && E.endpoint_count === 3, "endpoint_count");
  need(same([...S.matchAll(/^#print axioms (.+)$/gm)].map(m => m[1]), publicNames),
    "exact_ordered_axiom_print_requests");
  for (const e of E.endpoints) {
    const start = S.indexOf("theorem " + e.name + " ");
    const end = S.indexOf(" := by", start);
    const statement = S.slice(start, end);
    need(start >= 0 && end > start, "statement_span:" + e.name);
    need(statement === e.statement, "exact_statement:" + e.name);
    need(id(statement + "\n").sha256 === e.statement_sha256, "statement_digest:" + e.name);
    need(e.qualified_name === E.namespace + "." + e.name, "qualified_endpoint:" + e.name);
  }
  const nonzero = E.endpoints[0].statement;
  need(nonzero.includes("(hcheck : checkCapture pool expected observed = true)"),
    "nonzero_uses_only_successful_capture_premise");
  need(!/hpositive|hinjective|CutSupport|0 < pool/.test(nonzero),
    "nonzero_no_global_positive_or_injective_pool_premise");
  need(S.includes("have hg : actualKey = key ∧ 0 < value ∧ value = pool actualKey"),
    "positivity_extracted_from_getter_check");
  need(S.includes("resolve_positive ledger hledger clause result hresolve"),
    "emit_uses_positive_earlier_return_ledger");
  need(S.includes("([] : Std.Sat.CNF Nat) Std.Sat.CNF.sat_nil"),
    "existing_acceptance_endpoint_applied_at_empty_old");
  const append = E.endpoints[2].statement;
  need(append.includes("(old : List (List Int))"), "old_formula_is_signed_clause_list");
  need(append.includes("(hkeys : AcceptanceAgreement pool label rev slot)"),
    "same_pool_and_label_agreement_retained");
  need((append.match(/truthAssignment \(Meaning M rc x\) ∘ label/g) || []).length === 2,
    "same_assignment_in_old_premise_and_new_conclusion");
  need(!/CutSupport|0 < pool|hnonzero|hpositive/.test(append),
    "append_no_extra_cut_support_or_global_positivity_or_old_zero_free_premise");
  need(C.reused_semantics.replacement_semantics_defined === false, "no_parallel_literal_semantics_claim");
  need(C.claims[0].global_positive_pool_assumption === false, "contract_no_global_positive_pool");
  need(C.claims[2].new_assignment === false && C.claims[2].new_label === false &&
    C.claims[2].new_pool === false, "contract_same_assignment_scope");
  need(C.claims[2].old_boolean_CNF_representation_required === false, "no_old_boolean_representation_required");
  need(C.claims[2].old_zero_free_hypothesis_required === false, "no_old_zero_free_required");
  need(C.native_execution_claim === false && C.full_native_cnf_equivalence_claimed === false &&
    C.P196 === "UNRESOLVED", "honest_scope");
  need(I.modules.length === 89 && I.accepted_import_module_count === 89, "accepted_count_89");
  need(I.pending_modules.length === 1 && I.pending_import_module_count === 1, "pending_count_1");
  need(I.all_import_module_count === 90 && I.target_closure_module_count === 91, "prospective_90_91");
  const byModule = new Map(I.modules.map(r => [r.module, r]));
  need(byModule.size === 89, "unique_accepted_names");
  for (const row of I.modules) {
    need(/^[a-f0-9]{64}$/.test(row.source_sha256), "accepted_source_sha:" + row.module);
    need(/^[a-f0-9]{64}$/.test(row.object_sha256), "accepted_object_sha:" + row.module);
    need(Number.isSafeInteger(row.source_bytes) && row.source_bytes > 0 &&
      Number.isSafeInteger(row.object_bytes) && row.object_bytes > 0, "accepted_sizes:" + row.module);
    need(row.acceptance_status === "FULL_ACCEPTED", "accepted_status:" + row.module);
  }
  need(D.numeric_inventory.modules.length === 85, "original_numeric_85_dependency_rows");
  need(Object.keys(D.numeric_primary.accepted_module_pins).length === 85, "actual_numeric_85_pins");
  for (const row of D.numeric_inventory.modules) {
    const actual = D.numeric_primary.accepted_module_pins[row.module], current = byModule.get(row.module);
    need(actual && actual.source === row.source_sha256 && actual.object === row.object_sha256,
      "numeric_actual_pair:" + row.module);
    need(current && current.source_sha256 === row.source_sha256 &&
      current.object_sha256 === row.object_sha256 && current.source_bytes === row.source_bytes &&
      current.object_bytes === row.object_bytes, "numeric_retained_row:" + row.module);
  }
  need(D.numeric_acceptance.status === "PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE" &&
    D.numeric_acceptance.all_checks_pass === true, "genuine_numeric_full_acceptance");
  need(D.numeric_acceptance.primary_sha256 === id(D.reference_raw.numeric_primary).sha256,
    "numeric_full_primary_binding");
  const numericTarget = D.numeric_primary.modules[0], currentTarget = byModule.get(numericTarget.module);
  need(currentTarget && currentTarget.source_sha256 === numericTarget.source_sha256 &&
    currentTarget.object_sha256 === numericTarget.object_sha256 &&
    currentTarget.object_bytes === numericTarget.object_bytes &&
    currentTarget.object_git_blob === numericTarget.object_git_blob, "numeric_target_actual_pair");
  need(D.lookup_inventory.modules.length === 31, "lookup_31_accepted_rows");
  let common = 0, additions = 0;
  for (const row of D.lookup_inventory.modules) {
    const current = byModule.get(row.module);
    need(current && current.source_sha256 === row.source_sha256 &&
      current.object_sha256 === row.object_sha256 && current.source_bytes === row.source_bytes &&
      current.object_bytes === row.object_bytes, "lookup_retained_pair:" + row.module);
    if (D.numeric_inventory.modules.some(r => r.module === row.module)) common++;
    else additions++;
  }
  need(common === 28 && additions === 3, "exact_union_28_common_3_added");
  const pending = I.pending_modules[0];
  need(pending.module === imports[0] && !byModule.has(pending.module), "only_lookup_pending");
  need(pending.source_sha256 === id(D.reference_raw.lookup).sha256 &&
    pending.source_bytes === id(D.reference_raw.lookup).bytes, "pending_lookup_exact_source");
  need(pending.actual_object === null && pending.actual_compile_receipt === null &&
    pending.actual_official_receipt === null && pending.full_acceptance === null, "pending_actual_fields_null");
  need(D.lookup_api.status === "PASS_NATIVE_LOOKUP_CLAUSE_CAPTURE_ELABORATION_REPAIR1_SOURCE_API" &&
    D.lookup_api.target_compiled === false && D.lookup_api.full_kernel_acceptance === false,
    "lookup_source_api_only");
  need(D.lookup_api.source_sha256 === pending.source_sha256 &&
    D.lookup_api.source_bytes === pending.source_bytes, "lookup_api_source_binding");
  const all = new Map([...I.modules, ...I.pending_modules].map(r => [r.module, r]));
  for (const row of all.values()) {
    for (const dependency of row.direct_p196_imports || [])
      need(all.has(dependency), "closed_import:" + row.module + "->" + dependency);
  }
  const visited = new Set(), active = new Set();
  function visit(name) {
    need(!active.has(name), "acyclic:" + name);
    if (visited.has(name)) return;
    const row = all.get(name);
    need(!!row, "reachable_has_row:" + name);
    if (!row) return;
    active.add(name);
    for (const dep of row.direct_p196_imports || []) visit(dep);
    active.delete(name); visited.add(name);
  }
  for (const imp of imports) visit(imp);
  need(visited.size === 90 && visited.size === all.size, "exact_reachable_import_closure");
  need(I.target_compiled === false && I.target_object === null &&
    I.target_compile_receipt === null && I.target_official_receipt === null &&
    I.full_kernel_acceptance === false, "target_uncompiled");
  for (const snippet of D.api_reference.snippets) {
    const raw = D.reference_raw[snippet.reference], start = raw.indexOf(snippet.start_marker);
    const end = snippet.end_marker === "first blank line"
      ? raw.indexOf("\n\n", start + snippet.start_marker.length)
      : raw.indexOf(snippet.end_marker, start + snippet.start_marker.length);
    need(start >= 0 && end > start && raw.slice(start, end) === snippet.text,
      "exact_api_excerpt:" + snippet.reference + ":" + snippet.start_marker);
    need(id(snippet.text + "\n").sha256 === snippet.text_sha256, "api_excerpt_hash:" + snippet.start_marker);
    need(same(id(raw), snippet.source), "api_source_identity:" + snippet.reference);
  }
  need(D.api_reference.snippets.length === 18 && D.api_reference.target_elaboration_performed === false,
    "bounded_api_read_only");
  for (const [name, descriptor] of Object.entries(D.reference_identities))
    need(same(id(D.reference_raw[name]), descriptor), "raw_reference_identity:" + name);
  const failed = checks.filter(c => !c.pass);
  return {schema:"p196-native-signed-capture-semantics-source-metadata-validation-v1",
    status:failed.length ? "FAIL_SOURCE_METADATA" : "PASS_SOURCE_METADATA_ONLY",
    source:sourceId,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,
    checks,subject_calls:0,lean_parser_calls:0,compiler_calls:0,proof_calls:0,
    original_calls:0,decoder_calls:0,fixture_calls:0,source_only:true,
    theorem_acceptance:false};
};
