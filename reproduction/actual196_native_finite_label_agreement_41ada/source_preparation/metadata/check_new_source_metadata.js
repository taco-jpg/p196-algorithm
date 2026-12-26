function validateNewSourceMetadata(input) {
  const records = [];
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (id, actual, expected) => {
    records.push({ id, pass: same(actual, expected), actual, expected });
  };
  const source = input.source;
  const old = input.inherited_inventory;
  const inventory = input.inventory;
  const full = input.pool_full;
  const module = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement";
  const poolModule = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport";
  check("target.module", inventory.module, module);
  check("target.direct_P196_import", inventory.direct_p196_imports, [poolModule]);
  check("target.direct_standard_import", inventory.direct_standard_imports, ["Init.Data.List.OfFn"]);
  check("target.import_text", source.split("\n").filter(line => line.startsWith("import ")),
    ["import Init.Data.List.OfFn", "import " + poolModule]);
  check("target.private_classical_section_absent", /(?:^|\n)(?:noncomputable|axiom|opaque|constant|unsafe)\b/.test(source), false);
  check("target.no_bypass_tactics", /\b(?:sorry|admit|native_decide|run_tac)\b/.test(source), false);
  check("target.no_evaluation_commands", /(?:^|\n)\s*#(?:eval|reduce|check)\b/.test(source), false);
  check("target.public_theorem_names",
    [...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(match => match[1]),
    ["checked_acceptance_label_agreement", "checked_capture_preserves_same_assignment"]);
  check("target.endpoint_count", input.endpoint_plan.endpoint_count, 2);
  for (const endpoint of input.endpoint_plan.endpoints) {
    const start = source.indexOf("theorem " + endpoint.name + " ");
    const end = source.indexOf(" := by", start);
    check("endpoint.exact_statement." + endpoint.name, source.slice(start, end), endpoint.full_statement);
    check("endpoint.not_compiled." + endpoint.name, endpoint.compiled, false);
  }
  check("checker.row_has_no_atom_field",
    source.slice(source.indexOf("structure ObservedBinding"), source.indexOf("abbrev RequiredBinding")),
    "structure ObservedBinding where\n  key : PhysicalKey\n  value : Nat\n  deriving DecidableEq, Repr\n\n");
  check("checker.exact_required_pair", source.includes("abbrev RequiredBinding (N : Nat) := PhysicalKey × Atom N"), true);
  check("checker.enumerates_all_states", source.includes("List.ofFn (fun a : Fin N => a)"), true);
  check("checker.state_key_atom", source.includes("(PhysicalKey.s xs a.val, Atom.s xs a)"), true);
  check("checker.transition_key_atom", source.includes("(PhysicalKey.d a.val q.val b.val, Atom.d a q b)"), true);
  check("checker.terminal_key_atom", source.includes("(PhysicalKey.e a.val slot.val, Atom.e a slot)"), true);
  check("checker.acceptance_key_atom", source.includes("(PhysicalKey.accept (letters rev) (nativeCenter slot),\n        Atom.accept (requestedSample rev slot))"), true);
  check("checker.prefix_empty", source.includes("| [] => stateBindings N []"), true);
  check("checker.prefix_complete_cons", source.includes(
    "prefixBindings N parent ++\n        (stateBindings N (letters (q :: parent)) ++ transitionBindings N q)"), true);
  const coverage = source.slice(source.indexOf("def prefixBindings"), source.indexOf("/-- Validate one actual row"));
  check("checker.coverage_no_cache_filter", /cached|filter|dedup/.test(coverage), false);
  check("checker.exact_four_row_predicates", source.includes(
    "decide (actual.key = expected.1 ∧\n    0 < actual.value ∧\n    actual.value = pool expected.1 ∧\n    label actual.value = expected.2)"), true);
  check("checker.exact_list_shape", source.includes(
    "| [], [] => true\n  | expected :: todo, actual :: rest =>\n      bindingCheck pool label expected actual && checkBindings pool label todo rest\n  | _, _ => false"), true);
  check("checker.complete_coverage_input", source.includes(
    "checkBindings pool label (acceptanceBindings N rev slot) certificate"), true);
  check("proof.label_equality_orientation", source.includes("congrArg label hk.2.2.1.symm"), true);
  check("proof.exact_existing_agreement_conclusion",
    input.endpoint_plan.endpoints[0].full_statement.endsWith("AcceptanceAgreement pool label rev slot"), true);
  check("proof.no_assumed_agreement",
    input.endpoint_plan.endpoints.some(endpoint => /\(h\w*\s*:\s*(?:PrefixAgreement|AcceptanceAgreement)\b/.test(endpoint.full_statement)), false);
  check("proof.full_pool_label_check",
    input.endpoint_plan.endpoints[1].full_statement.includes("(hlabels : checkAcceptanceLabels q label rev slot certificate = true)"), true);
  check("proof.same_assignment_old",
    input.endpoint_plan.endpoints[1].full_statement.includes("(hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old)"), true);
  check("proof.same_assignment_append",
    input.endpoint_plan.endpoints[1].full_statement.includes(
      "Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)\n      (old ++ acceptanceDelta N q cachedPrefixes cachedWords rev slot)"), true);
  check("proof.exact_transport_application", source.includes(
    "exact checked_acceptance_same_assignment_transport M rc x p q label\n    cachedPrefixes cachedWords rev slot observed hcheck hpool\n    (checked_acceptance_label_agreement q label rev slot certificate hlabels)\n    old hold"), true);
  check("stdlib.exact_mem_ofFn_signature", input.stdlib_ofFn.includes(
    "theorem mem_ofFn {n} {f : Fin n → α} {a : α} : a ∈ ofFn f ↔ ∃ i, f i = a"), true);
  check("accepted_api.and_bool", input.lookup_source.includes("Bool.and_eq_true_iff.mp hcheck"), true);
  check("accepted_api.decide", input.lookup_source.includes("of_decide_eq_true hp.1"), true);
  check("accepted_api.transport_keeps_agreement", input.pool_source.includes(
    "(hkeys : AcceptanceAgreement q label rev slot)"), true);
  check("accepted_api.transport_keeps_old_sat", input.pool_source.includes(
    "(hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old)"), true);
  check("accepted_api.transport_module", full.module, poolModule);
  check("accepted_api.full_status", full.status, "PASS_NATIVE_LOOKUP_POOL_TRANSPORT_ORIGINAL_FULL_ACCEPTANCE");
  check("accepted_api.root_full", full.root_full_adoption, true);
  check("accepted_api.imports", full.accepted_imports, 32);
  check("accepted_api.closure", full.total_closure, 33);
  check("inventory.inherited_count", old.modules.length, 32);
  check("inventory.final_count", inventory.modules.length, 33);
  check("inventory.pending", inventory.pending_full_dependency_modules, 0);
  check("inventory.closure", inventory.prospective_total_module_closure, 34);
  for (let i = 0; i < old.modules.length; i++) {
    const oldRow = old.modules[i], row = inventory.modules[i];
    check("inventory.preserve_row." + i, row, oldRow);
    check("inventory.source_pin_shape." + i, /^[a-f0-9]{64}$/.test(row.source_sha256) && Number.isSafeInteger(row.source_bytes) && row.source_bytes > 0, true);
    check("inventory.object_pin_shape." + i, /^[a-f0-9]{64}$/.test(row.object_sha256) && Number.isSafeInteger(row.object_bytes) && row.object_bytes > 0, true);
  }
  const ownRow = inventory.modules[inventory.modules.length - 1];
  check("inventory.added_module", ownRow.module, poolModule);
  check("inventory.added_source", [ownRow.source_git_blob, ownRow.source_sha256, ownRow.source_bytes],
    [full.source.git_blob, full.source.sha256, full.source.bytes]);
  check("inventory.added_object", [ownRow.object_git_blob, ownRow.object_sha256, ownRow.object_bytes],
    [full.object.git_blob, full.object.sha256, full.object.bytes]);
  check("inventory.added_direct_import", ownRow.direct_p196_imports,
    ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture"]);
  check("inventory.added_full_commit", ownRow.actual_full_acceptance.commit,
    "0c7bb82aa4347f47cd9069bcf6cb9be31458eaea");
  check("inventory.new_full_bytes", ownRow.actual_full_acceptance.bytes, 6697);
  check("inventory.new_full_blob", ownRow.actual_full_acceptance.git_blob,
    "aa600a09fb4c39827e1ce523958240b85d071262");
  check("inventory.no_duplicate_modules", new Set(inventory.modules.map(row => row.module)).size, 33);
  const table = new Map(inventory.modules.map(row => [row.module, row]));
  const visited = new Set(), missing = [];
  const visit = name => {
    if (visited.has(name)) return;
    const row = table.get(name);
    if (!row) { missing.push(name); return; }
    visited.add(name);
    for (const dep of row.direct_p196_imports || []) visit(dep);
  };
  visit(poolModule);
  check("inventory.missing_reachable_rows", missing, []);
  check("inventory.exact_reachable_count", visited.size, 33);
  check("inventory.no_unreachable_rows", inventory.modules.map(row => row.module).filter(name => !visited.has(name)), []);
  for (const name of ["NativeAcceptanceCacheTrace", "NativeCanonicalCacheKey", "ProfileFactoredNumericCorrespondence", "ProfileFactoredTransitionDescriptors"]) {
    check("inventory.excluded_pending." + name, inventory.modules.some(row => row.module.endsWith("." + name)), false);
  }
  check("target.actual_source_commit", inventory.actual_source_commit, null);
  check("target.actual_run_id", inventory.actual_run_id, null);
  check("target.actual_job_id", inventory.actual_job_id, null);
  check("target.actual_object", inventory.actual_object, null);
  check("target.actual_compile_receipt", inventory.actual_compile_receipt, null);
  check("target.actual_official_receipt", inventory.actual_official_receipt, null);
  check("target.execution_authorized", inventory.execution_authorized, false);
  check("scope.full_encoder_claim", input.certificate_interface.full_encoder_claim, false);
  check("scope.P196", input.certificate_interface.P196, "UNRESOLVED");
  const failed = records.filter(row => !row.pass);
  return {
    schema: "p196-native-finite-label-agreement-new-source-comparisons-v1",
    kind: "SOURCE_TEXT_AND_DATA_ONLY_NOT_LEAN_EVALUATION",
    total: records.length, passed: records.length - failed.length, failed: failed.length,
    old_validator_replays: 0, compiler_calls: 0, proof_calls: 0, subject_calls: 0,
    records
  };
}
return { validateNewSourceMetadata };
