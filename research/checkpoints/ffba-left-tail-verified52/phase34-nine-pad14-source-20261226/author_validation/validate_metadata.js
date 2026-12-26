function validatePhase34Pad14(files, expected, H) {
  const checks = [];
  function check(name, pass, detail = null) {
    checks.push({name, pass: Boolean(pass), detail});
    if (!pass) throw new Error("FAILED: " + name);
  }
  const sourcePath = "RootEightPhaseThirtyFourNineDescent.lean";
  const source = files[sourcePath];
  for (const row of expected.files) {
    const text = files[row.path];
    check("file_text:" + row.path, typeof text === "string");
    check("sha256:" + row.path, H.sha256(text) === row.sha256);
    check("git_blob:" + row.path, H.gitBlobOfText(text, H.utf8) === row.git_blob);
    check("bytes:" + row.path, H.utf8(text).length === row.bytes);
  }
  const dep = JSON.parse(files["dependency_bindings.json"]);
  const api = JSON.parse(files["api_contracts.json"]);
  const registry = JSON.parse(files["theorem_registry.json"]);
  const core = JSON.parse(files["context/accepted553_core.json"]);
  const parsed = H.inspectLeanSource(source);
  const old = H.inspectLeanSource(files["history/unexecuted_24d9_induction.lean.txt"]);
  check("subject_sha", H.sha256(source) === expected.subject.sha256);
  check("subject_git", H.gitBlobOfText(source, H.utf8) === expected.subject.git_blob);
  check("subject_bytes", H.utf8(source).length === expected.subject.bytes);
  check("subject_native_pending", dep.status === "SOURCE_ONLY_NATIVE_PENDING");
  check("reference_core_exact", H.sha256(files[dep.reference_core.path]) === dep.reference_core.sha256);
  check("reference_core_count", core.pairs.length === 553);
  const index = new Map(core.pairs.map(row => [row.module, row]));
  for (const row of dep.accepted_support) {
    const text = files[row.path], actual = index.get(row.tuple.module);
    check("accepted_tuple:" + row.path, JSON.stringify(actual) === JSON.stringify(row.tuple));
    check("accepted_source:" + row.path, H.sha256(text) === row.tuple.source_sha256);
    check("accepted_imports:" + row.path,
      JSON.stringify(H.inspectLeanSource(text).imports) === JSON.stringify(row.tuple.imports));
  }
  check("two_project_imports", dep.direct_project_imports.length === 2);
  check("exact_direct_imports", JSON.stringify(parsed.imports) === JSON.stringify([
    "P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenFollowing",
    "P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix",
    "Init.Data.List.Nat.TakeDrop"
  ]));
  for (const row of dep.direct_project_imports) {
    check("direct_accepted:" + row.module, JSON.stringify(index.get(row.module)) === JSON.stringify(row));
  }
  for (const row of dep.reachability) {
    const seen = new Set();
    function visit(module) {
      if (seen.has(module)) return;
      const entry = index.get(module);
      check("reachable_accepted:" + row.module + ":" + module, Boolean(entry));
      seen.add(module);
      for (const imported of entry.imports || []) if (imported.startsWith("P196.")) visit(imported);
    }
    visit(row.module);
    check("exact_closure:" + row.module, JSON.stringify([...seen].sort()) === JSON.stringify(row.closure));
  }
  const inherited = Object.entries(old.declarations);
  check("three_original_endpoints", inherited.length === 3);
  check("four_current_endpoints", Object.keys(parsed.declarations).length === 4);
  check("four_current_audits", parsed.audits.length === 4);
  for (const [name, prior] of inherited) {
    check("unchanged_header:" + name, parsed.declarations[name]?.header === prior.header);
    check("retained_audit:" + name, parsed.audits.includes(name));
  }
  for (const row of registry.endpoints) {
    check("registered_header:" + row.name, parsed.declarations[row.name]?.header === row.header);
    check("registered_audit:" + row.name, row.audit === true && parsed.audits.includes(row.name));
  }
  const options = text => text.split("\n").filter(line => line.startsWith("set_option "));
  check("resource_options_unchanged", JSON.stringify(options(source)) === JSON.stringify(options(files["history/unexecuted_24d9_induction.lean.txt"])));
  const stripComments = text => text.replace(/\/\-[\s\S]*?\-\//g, "").replace(/--[^\n]*/g, "");
  const proofText = stripComments(source);
  check("no_new_induction", !/\binduction\b/.test(proofText));
  check("no_sorry_or_admit", !/\b(?:sorry|admit)\b/.test(proofText));
  check("no_new_axiom", !/^\s*axiom\b/m.test(proofText));
  check("accepted_obstruction_used", source.includes("ShiftedZeroPrefix.source_one_target_zero"));
  check("exact_full_word_identity", source.includes("ShiftedZeroPrefix.word (14::L.reverse) 6=10::10::W.reverse"));
  check("literal_terminal10", source.includes("phase34AfterSecond L 9=W++[10]"));
  check("actual_source_port", source.includes("exitCarry L.reverse 1=1"));
  check("actual_target_high_port", source.includes("exitCarry W.reverse 1=1"));
  check("actual_target_zero_port", source.includes("exitCarry W.reverse 1=0"));
  check("literal_physical_tail", source.includes("exitCarry (Q 35).tail.tail.reverse 1=0"));
  check("original_trace_saved", source.includes("have hkeep := hfollow") && source.includes("exact ⟨h31,hkeep,hactual⟩"));
  check("equal_length_reverse_zip", source.includes("List.reverse_zipWith (f := fun a b : Nat => a+b) hlen"));
  check("sum_commutativity", source.includes("List.zipWith_comm_of_comm Nat.add_comm"));
  check("no_raw_nonempty_premise", !Object.entries(parsed.declarations).filter(([name]) => !name.endsWith("returning_phase33_ten_following_reverse_zero")).some(([,decl]) => decl.header.includes("≠[]")));
  for (const row of api.theorem_headers) {
    check("api_header:" + row.name, H.inspectLeanSource(files[row.file]).declarations[row.name]?.header === row.header);
  }
  for (const row of api.definitions) {
    check("api_definition:" + row.name, files[row.file].includes(row.text));
  }
  for (const row of api.macros) {
    check("api_macro:" + row.name, files[row.file].includes(row.text));
  }
  for (const row of api.standard_headers) {
    check("standard_header:" + row.name, files[row.file].includes(row.header));
  }
  for (const row of dep.standard_source_bindings) {
    check("standard_sha:" + row.path, H.sha256(files[row.path]) === row.sha256);
    check("standard_bytes:" + row.path, H.utf8(files[row.path]).length === row.bytes);
  }
  const result = JSON.parse(files["originals/ten_following/original_result.json"]);
  const receipt = JSON.parse(files["originals/ten_following/receipt.json"]);
  const directFollowing = dep.direct_project_imports.find(row => row.module.endsWith("RootEightPhaseThirtyThreeTenFollowing"));
  check("original_supplier_source", result.source_sha256 === directFollowing.source_sha256);
  check("original_supplier_object", result.object_sha256 === directFollowing.object_sha256);
  check("original_supplier_receipt", H.sha256(files["originals/ten_following/receipt.json"]) === result.receipt_sha256);
  check("original_supplier_snapshot", H.sha256(files["originals/ten_following/source.lean"]) === directFollowing.source_sha256);
  check("original_supplier_pass", receipt.passed === true && receipt.source_unchanged === true && receipt.axiom_audit_passed === true);
  check("original_supplier_compile_replay", receipt.steps.length === 2 && receipt.steps.every(row => row.exit_code === 0));
  check("original_supplier_three_audits", Object.keys(receipt.axioms).length === 3);
  check("original_supplier_axioms", Object.values(receipt.axioms).every(row => row.every(name => ["propext","Classical.choice","Quot.sound"].includes(name))));
  check("original_supplier_compile_log", H.sha256(files["originals/ten_following/compile.log"]) === receipt.steps.find(row => row.name === "compile").log_sha256);
  check("original_supplier_replay_log", H.sha256(files["originals/ten_following/official_kernel_replay.log"]) === receipt.steps.find(row => row.name === "official_kernel_replay").log_sha256);
  check("historical_original_context_546", result.accepted_context.count === 546);
  check("no_new_acceptance", dep.new_acceptance_claimed === false);
  return {
    schema: "p196-phase34-nine-pad14-author-validation/v1",
    status: "PASS_SOURCE_TEXT_HASH_API_AND_PROVENANCE",
    execution_context: "CLOUD_V8_TEXT_AND_HASH_ONLY",
    checks_count: checks.length,
    checks,
    subject_sha256: expected.subject.sha256,
    native_gate_status: "PENDING",
    new_lean_compiler_calls: 0,
    new_checker_calls: 0,
    accepted_proof_replays: 0,
    object_byte_reads: 0,
    archive_reads: 0,
    ref_actions: 0
  };
}
