function inspectNativeSampleUnitSourceMetadata(files, pinText) {
  "use strict";
  const checks = [];
  const add = (id, pass, detail = null) => { checks.push({id, pass: pass === true, detail}); };
  const parse = p => JSON.parse(files[p]);
  const source = files["NativeSampleUnitContinuation.lean.txt"];
  const api = parse("proof_api.json"), inv = parse("import_inventory.json");
  const prior = parse("reference/accepted_union_inventory.json");
  const names = ["checked_sample_call_exact", "checked_sample_preserves_same_assignment",
    "checked_sample_trace_preserves_same_assignment"];
  add("source_identity", JSON.stringify(pinText(source)) === JSON.stringify(api.source));
  add("exact_two_direct_imports", JSON.stringify(source.split("\n").filter(s => s.startsWith("import ")).map(s => s.slice(7))) === JSON.stringify(inv.direct_p196_imports));
  add("public_endpoint_names", JSON.stringify(Array.from(source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm), m => m[1])) === JSON.stringify(names));
  add("no_sorry_admit_or_axiom_declaration", !/\b(sorry|admit)\b|^axiom\s/m.test(source));
  add("no_target_evaluation_commands", !/^#(eval|reduce|check|print)\b/m.test(source));
  add("explicit_single_thread_elaboration_source_option", source.includes("set_option Elab.async false"));
  add("source_heartbeat_4000000", source.includes("set_option maxHeartbeats 4000000"));
  add("source_recursion_10000", source.includes("set_option maxRecDepth 10000"));
  add("cache_and_label_accepted_apis_called", source.includes("checked_acceptance_cache_call N pool cache.numeric") && source.includes("checked_acceptance_label_agreement pool label"));
  add("accepted_semantic_units_called", source.includes("accept_negative M rc x") && source.includes("accept_positive M rc x"));
  add("existing_signed_conversion_reused", source.includes("signedCNF (sampleDelta") && !/^def signed(CNF|Clause|Literal)\b/m.test(source));
  add("finite_facts_membership_checked", source.includes("decide (call.request.sample.word ∈ sampleFacts facts call.positive)"));
  add("outer_duplicate_evidence_empty", source.includes("decide (call.receipt = none ∧ call.labels = [])"));
  add("sample_membership_caches_separate", source.includes("positives : List WordKey") && source.includes("negatives : List WordKey") && source.includes("numeric : NumericCache"));
  add("ordered_delta_then_unit", source.includes("else numericCallDelta N pool cache.numeric call.request call.receipt ++\n    [[(returnedId cache.numeric call.request call.receipt, call.positive)]]"));
  add("trace_updates_cache_in_order", source.includes("sampleTraceDelta N pool (sampleCacheAfter cache call) rest") && source.includes("checkSampleTrace facts pool label (sampleCacheAfter cache call) rest"));
  add("same_assignment_expression", api.endpoints.slice(1).every(e => e.statement.includes("(truthAssignment (Meaning M rc x) ∘ label)")));
  add("FactsSound_preserved", api.endpoints.slice(1).every(e => e.statement.includes("(hfacts : FactsSound M facts)")));
  add("old_satisfaction_preserved", api.endpoints.slice(1).every(e => e.statement.includes("(hold : Std.Sat.CNF.Sat") && e.statement.includes("(old : Std.Sat.CNF Nat)")));
  add("no_abstract_AcceptanceAgreement_premise", api.endpoints.every(e => !e.statement.includes("AcceptanceAgreement")));
  add("no_global_positive_pool_premise", api.endpoints.every(e => !e.statement.includes("∀ key") && !e.statement.includes("∀ k")));
  add("derived_return_id_positive", api.endpoints[0].statement.includes("0 < returnedId cache.numeric call.request call.receipt"));
  add("derived_return_id_same_pool", api.endpoints[0].statement.includes("= acceptanceId pool call.request"));
  for (const e of api.endpoints) {
    add("statement_present:" + e.name, source.includes(e.statement + " := by"));
    add("statement_hash:" + e.name, pinText(e.statement).sha256 === e.statement_sha256);
  }
  const pins = {
    "reference/NativeAcceptanceCacheTrace.lean.txt": ["93dbe7c5239e0651fb818ee9e87e5d7e4648dc53", "aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964",19540],
    "reference/NativeFiniteLabelAgreement.lean.txt": ["032ddde338027fcf11298b26cd98f67d0b8621d0","d4fc9273b4193451e5aa65655e07a505766e4288cfc525ad03a8689fcb548832",9623],
    "reference/PrefixAcceptanceContinuation.lean.txt": ["89afc3fed3b4069ef83cedfa3373f662e96743fd","a21897e7e0d3da0afb4bd96c712fcceaab21c18f3b41ec2c575cbf80085537ba",17533],
    "reference/ClauseSemantics.lean.txt": ["1d4bad7763af388e0aa94ba021fba070d6f39e1c","9fc55bc17dde7d6408b8acb52eae5860233b3ca069acfbdc599126c31b6024da",11068],
    "reference/ClauseRules.lean.txt": ["9084694205a0edde1649dde85fe217e3d5437882","6f44b2758bf4327c47a3905a84ea984732d97b53ff251bfa93819be3fb62baad",9233],
    "reference/ice_sat.py.txt": ["ac2819b6f6b8b66bfb1914e0a38f9c33a9947a76","63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df",11588]
  };
  for (const [path,[git,sha,bytes]] of Object.entries(pins)) {
    const p = pinText(files[path]);
    add("exact_source_pin:" + path, p.git_blob === git && p.sha256 === sha && p.bytes === bytes);
  }
  for (const e of api.imported_exact_API_evidence) {
    add("imported_API_excerpt:" + e.path + ":" + e.excerpt.split("\n")[0], files[e.path].includes(e.excerpt));
    add("imported_API_pin:" + e.path + ":" + e.excerpt.split("\n")[0], JSON.stringify(pinText(files[e.path])) === JSON.stringify(e.source));
  }
  const py = files["reference/ice_sat.py.txt"], map = parse("source_mapping.json");
  add("pinned_positive_order", py.includes("self.positive.add(w); self.clause([self.acceptance(w)]); return True"));
  add("pinned_negative_order", py.includes("self.negative[w]=chain; self.clause([-self.acceptance(w)]); return True"));
  add("positive_duplicate_early_return", py.includes("if w in self.positive:return False"));
  add("negative_duplicate_early_return", py.includes("if w in self.negative:return False"));
  add("method_excerpts_exact", py.includes(map.exact_methods) && py.includes(map.acceptance_method));
  add("negative_chain_boundary_explicit", map.mapping.some(r => r.python.includes("chain validation") && r.boundary.includes("No theorem")));
  add("actual_execution_not_claimed", map.whole_native_CNF_equivalence === false && map.P196 === "UNRESOLVED");
  add("inventory_38", inv.modules.length === 38 && inv.accepted_dependency_modules === 38);
  add("closure_39", inv.prospective_total_module_closure === 39);
  add("unique_modules", new Set(inv.modules.map(r => r.module)).size === 38);
  add("all_union_rows_unchanged", JSON.stringify(inv.modules) === JSON.stringify(prior.modules));
  const byModule = new Map(inv.modules.map(r => [r.module,r]));
  for (const r of inv.modules) {
    add("complete_pair:" + r.module, /^[a-f0-9]{64}$/.test(r.source_sha256) && /^[a-f0-9]{64}$/.test(r.object_sha256) && Number.isInteger(r.source_bytes) && r.source_bytes > 0 && Number.isInteger(r.object_bytes) && r.object_bytes > 0);
    add("closed_direct_imports:" + r.module, r.direct_p196_imports.every(m => byModule.has(m)));
  }
  const parents = [
    ["reference/cache_full_acceptance.json","NativeAcceptanceCacheTrace"],
    ["reference/finite_label_full_acceptance.json","NativeFiniteLabelAgreement"]
  ];
  for (const [p,n] of parents) {
    const v=parse(p), r=inv.modules.find(r=>r.module.endsWith("." + n));
    add("parent_FULL:" + n, v.full_kernel_acceptance === true && v.original_intake_closed === true);
    for (const k of ["source_bytes","source_sha256","source_git_blob","object_bytes","object_sha256","object_git_blob"])
      add("parent_pair:" + n + ":" + k, r[k] === v[k]);
  }
  const c=parse("reference/cache_import_inventory.json"), f=parse("reference/finite_label_import_inventory.json");
  for (const [origin,rows] of [["cache",c.modules],["finite",f.modules]]) for(const r of rows) {
    const t=byModule.get(r.module);
    add("inherited_pair:" + origin + ":" + r.module, ["source_bytes","source_sha256","source_git_blob","object_bytes","object_sha256"].every(k=>r[k]===t[k]));
  }
  add("pending_finite_trace_target_not_imported", !inv.modules.some(r=>r.module.endsWith(".NativeFiniteTraceLabelAgreement")));
  add("new_target_uncompiled", inv.target_compiled === false && inv.actual_object === null && inv.actual_compile_receipt === null && inv.full_kernel_acceptance === false);
  add("zero_import_execution", inv.accepted_import_compiles === 0 && inv.accepted_import_replays === 0);
  add("no_new_target_activation", inv.execution_authorized === false);
  return {schema:"p196-native-sample-unit-new-source-metadata-checks-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL_SOURCE_METADATA_ONLY",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,source_or_proof_executions:0,old_validator_replays:0,scope:"Text, identity, API and dependency comparisons only; no Lean parser, elaborator, compiler, kernel, solver or runtime invocation."};
}
return inspectNativeSampleUnitSourceMetadata;
