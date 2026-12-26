return function validateEdgeSource(input, H) {
  "use strict";
  const checks = [];
  function check(name, pass, detail) {
    checks.push({name, pass: pass === true, ...(detail === undefined ? {} : {detail})});
  }
  function eq(a, b) { return JSON.stringify(H.canonical(a)) === JSON.stringify(H.canonical(b)); }
  function identity(name, raw, pin) {
    const got = H.identity(raw);
    for (const k of ["git_blob", "sha256", "bytes"]) check(name + "." + k, got[k] === pin[k]);
    return got;
  }
  const f = input.current.files, old = input.original.files;
  const req = JSON.parse(f.request.raw), manifest = JSON.parse(f.manifest.raw);
  const inv = JSON.parse(f["import_inventory.json"].raw);
  const ep = JSON.parse(f["endpoint_plan.json"].raw);
  const statements = JSON.parse(f["endpoint_statements.json"].raw);
  const semantics = JSON.parse(f["semantic_contract.json"].raw);
  const record = JSON.parse(f["source_record.json"].raw);
  const apis = JSON.parse(f["proof_api_reference.json"].raw);
  const correction = JSON.parse(f["prefix_and_boolean_correction.json"].raw);
  const source = f.source.raw, originalSource = old.source.raw;
  const currentTree = input.current.tree;
  const tree = new Map(currentTree.tree.filter(r => r.type === "blob").map(r => [r.path, r]));
  const sourcePath = req.source_path;
  check("tree.not_truncated", currentTree.truncated === false);
  check("tree.all_current_files", tree.size === Object.keys(manifest.files).length + 2);
  for (const [path, pin] of Object.entries(manifest.files)) {
    const body = f[path];
    check("body.present." + path, typeof body?.raw === "string");
    if (typeof body?.raw !== "string") continue;
    identity("body." + path, body.raw, pin);
    const row = tree.get(path);
    check("tree." + path, !!row && row.mode === "100644" && row.sha === pin.git_blob && row.size === pin.bytes);
  }
  identity("request", f.request.raw, input.current.config.request);
  identity("manifest", f.manifest.raw, req.source_manifest);
  identity("source", source, input.current.config.source);
  check("source.path.body", f[sourcePath].raw === source);
  for (const [name, path] of Object.entries({
      endpoint_plan:"endpoint_plan.json", endpoint_statements:"endpoint_statements.json",
      import_inventory:"import_inventory.json", semantic_contract:"semantic_contract.json",
      method_correspondence:"method_correspondence.json", proof_api_reference:"proof_api_reference.json",
      bounded_dedup:"bounded_dedup.json"})) {
    identity("request_pin." + name, f[path].raw, req[name]);
  }
  for (const [name, value] of Object.entries({request:req.source, manifest:manifest.source,
      endpoints:ep.source, statements:statements.source, record:record.source})) {
    check("current_source." + name, eq(value, input.current.config.source));
  }
  const sourceOp = {
    before:"  rw [Std.Sat.CNF.eval_append, hl, hr]\n",
    after:"  rw [Std.Sat.CNF.eval_append, hl, hr]\n  rfl\n"
  };
  check("repair.nonempty_literals", sourceOp.before.length > 0 && sourceOp.after.length > 0);
  check("repair.old_occurrence", originalSource.split(sourceOp.before).length - 1 === 1);
  check("repair.new_occurrence", source.split(sourceOp.after).length - 1 === 1);
  check("repair.exact_forward", originalSource.replace(sourceOp.before, sourceOp.after) === source);
  check("repair.exact_inverse", source.replace(sourceOp.after, sourceOp.before) === originalSource);
  check("repair.byte_delta_six", H.identity(source).bytes - H.identity(originalSource).bytes === 6);
  check("repair.author_operation", eq(correction.source_operations, [{...sourceOp, occurrences:1}]));
  check("repair.original_pin", eq(correction.original_source, input.original.config.source));
  check("repair.current_pin", eq(correction.repaired_source, input.current.config.source));
  const oldStatements = JSON.parse(old["endpoint_statements.json"].raw);
  check("public.statements_unchanged", eq(statements.statements, oldStatements.statements));
  const shortNames = ep.ordered_endpoints.map(x => x.split(".").pop());
  check("public.count_four", (source.match(/^theorem /gm) || []).length === 4 && shortNames.length === 4);
  check("public.ordered_names", eq((source.match(/^theorem [A-Za-z0-9_]+/gm) || []).map(x => x.slice(8)), shortNames));
  check("public.axiom_print_order", eq((source.match(/^#print axioms \S+/gm) || []).map(x => x.slice(14)), shortNames));
  for (const [name, pin] of Object.entries(statements.statements)) {
    check("statement.source." + name, source.includes(pin.text.trimEnd() + " := by"));
    identity("statement." + name, pin.text, pin);
  }
  for (const path of ["method_correspondence.json", "bounded_dedup.json",
      "reference/ice_sat.py.txt", "reference/Learner.add_edge.py.txt",
      "reference/ClauseRules.lean.txt", "reference/ClauseSemantics.lean.txt",
      "reference/FinitePrefixCertificate.Core.lean.txt", "reference/OriginalPoolAssignment.lean.txt"]) {
    check("unchanged_semantic_reference." + path, f[path].raw === old[path].raw);
  }
  const originalManifest = JSON.parse(old.manifest.raw);
  const originalPaths = {...originalManifest.files,
    "source_manifest.json":old.manifest.id, "review_request.json":old.request.id};
  for (const [path, pin] of Object.entries(originalPaths)) {
    const historical = manifest.files["history/before_prefix_and_boolean_correction_0001/" + path];
    check("original_history." + path, eq(historical, pin));
  }
  const prefixName = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation";
  const expectedImports = [prefixName];
  check("imports.source", eq((source.match(/^import \S+/gm) || []).map(x => x.slice(7)), expectedImports));
  check("imports.inventory", eq(inv.direct_p196_imports, expectedImports));
  check("imports.counts", inv.accepted_dependency_modules === 30 && inv.pending_dependency_modules === 1 &&
    inv.all_dependency_modules === 31 && inv.prospective_total_module_closure === 32);
  check("imports.unique_accepted", inv.modules.length === 30 && new Set(inv.modules.map(r => r.module)).size === 30);
  const prefixInventory = JSON.parse(f["reference/prefix_import_inventory.json"].raw);
  check("imports.accepted_rows_unchanged_original", eq(inv.modules, JSON.parse(old["import_inventory.json"].raw).modules));
  check("imports.accepted_rows_exact_current_prefix", eq(inv.modules, prefixInventory.modules));
  const graph = new Map(inv.modules.map(r => [r.module, r.direct_p196_imports]));
  graph.set(prefixName, prefixInventory.direct_p196_imports);
  const visited = new Set(), active = new Set(); let acyclic = true, complete = true;
  function visit(m) {
    if (active.has(m)) { acyclic = false; return; }
    if (visited.has(m)) return;
    if (!graph.has(m)) { complete = false; return; }
    active.add(m);
    const deps = graph.get(m);
    if (!Array.isArray(deps)) { complete = false; active.delete(m); return; }
    for (const d of deps) visit(d);
    active.delete(m); visited.add(m);
  }
  visit(prefixName);
  check("imports.closed_acyclic_graph", complete && acyclic);
  check("imports.exact_reachable_union", visited.size === 31 && [...graph.keys()].every(x => visited.has(x)));
  check("imports.target_not_imported", !graph.has(req.module));
  const pending = inv.pending_modules[0];
  const prefixRaw = f["reference/PrefixAcceptanceContinuation.lean.txt"].raw;
  const prefixAPI = JSON.parse(f["reference/prefix_source_api_review.json"].raw);
  const prefixRoot = JSON.parse(f["reference/prefix_strict_root_adoption.json"].raw);
  const acceptedStrict = input.prefix_strict_review;
  check("prefix.only_one_pending", inv.pending_modules.length === 1 && pending.module === prefixName);
  identity("prefix.source", prefixRaw, pending.source);
  check("prefix.source_commit", pending.source_commit === "8d98c21d98741b580214e18fac0e1abb861e293c");
  check("prefix.source_api_commit", pending.source_api_review_commit === "75ffeefe27085a9dde0e5f6b67987d2adee1eecd");
  identity("prefix.source_api", f["reference/prefix_source_api_review.json"].raw, pending.source_api_review);
  check("prefix.api_source", prefixAPI.source_sha256 === pending.source.sha256 &&
    prefixAPI.source_bytes === pending.source.bytes && prefixAPI.source_git_blob === pending.source.git_blob);
  check("prefix.api_inventory", prefixAPI.import_inventory_sha256 === f["reference/prefix_import_inventory.json"].id.sha256);
  check("prefix.api_manifest", prefixAPI.source_manifest_sha256 === f["reference/prefix_source_manifest.json"].id.sha256);
  check("prefix.strict_commit", pending.actual_strict_acceptance.commit === "c1a27a8e3bc6937af67341c62af521bcd1f58982");
  identity("prefix.strict_root", f["reference/prefix_strict_root_adoption.json"].raw, pending.actual_strict_acceptance);
  check("prefix.strict_status", prefixRoot.status === "ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING");
  check("prefix.strict_source", prefixRoot.source_sha256 === pending.source.sha256 &&
    prefixRoot.source_bytes === pending.source.bytes && prefixRoot.source_git_blob === pending.source.git_blob);
  check("prefix.object_adopted", pending.actual_object.git_blob === acceptedStrict.object_git_blob &&
    pending.actual_object.sha256 === acceptedStrict.object_sha256 && pending.actual_object.bytes === acceptedStrict.object_bytes);
  check("prefix.receipt_adopted", pending.actual_compile_receipt.sha256 === acceptedStrict.compile_receipt_sha256);
  check("prefix.root_adopts_independent_peer", prefixRoot.peer_git_blob === input.prefix_strict_review_pin.git_blob &&
    prefixRoot.peer_sha256 === input.prefix_strict_review_pin.sha256);
  check("prefix.actual_original_run", prefixRoot.run_id === 51912074988 && prefixRoot.job_id === 160499444891 && prefixRoot.attempt === 1);
  check("prefix.compiled_only", pending.target_compiled === true && pending.full_acceptance_pending === true &&
    pending.actual_official_receipt === null && pending.actual_full_acceptance === null &&
    prefixRoot.official_replays === 0 && prefixRoot.fresh_imported_axiom_audits === 0 && prefixRoot.full_kernel_acceptance === false);
  check("prefix.contract_matches_inventory", eq(semantics.import_status.pending, inv.pending_modules));
  check("prefix.correction_matches_inventory", eq(correction.current_prefix_dependency, pending));
  check("prefix.current_api_status", apis.references[0].status === "ORIGINAL_STRICT_ACCEPTED_FULL_OFFICIAL_PENDING");
  const oldPrefix = old["reference/PrefixAcceptanceContinuation.lean.txt"].raw;
  const prefixBefore = "  rw [Std.Sat.CNF.eval_append, hold, hnew]\n";
  check("prefix.only_previously_reviewed_rfl", oldPrefix.split(prefixBefore).length - 1 === 1 &&
    oldPrefix.replace(prefixBefore, prefixBefore + "  rfl\n") === prefixRaw);
  const python = f["reference/ice_sat.py.txt"].raw, edgePython = f["reference/Learner.add_edge.py.txt"].raw;
  check("python.excerpt_exact", python.includes(edgePython));
  const ordered = ["u,v=canon(u),canon(v)","if (u,v) in self.implications:return False",
    "if successor_fold(u)!=v:raise ValueError('false folded edge')",
    "self.implications.add((u,v))","self.acceptance(u)","self.acceptance(v)","return True"];
  let pos = -1;
  for (const token of ordered) { const next = edgePython.indexOf(token, pos + 1); check("python.order." + token, next > pos); pos = next; }
  check("python.signed_literal_order", edgePython.includes("self.clause([-self.acceptance(u),self.acceptance(v)])"));
  check("python.clause_append", python.includes("self.solver.add_clause(c); self.cnf.append(c)"));
  check("model.target_cache_after_source", source.includes("acceptanceCacheAfter (markEdge cache e) e.source"));
  check("model.target_delta_uses_target_cache", source.includes("callDelta N pool (targetCache cache e) e.target"));
  check("model.final_cache_after_target", source.includes("else acceptanceCacheAfter (targetCache cache e) e.target"));
  check("model.duplicate_delta_empty", source.includes("if e.key ∈ cache.implications then []"));
  check("model.duplicate_cache_unchanged", source.includes("if e.key ∈ cache.implications then cache"));
  check("model.duplicate_check_true", source.includes("if e.key ∈ cache.implications then true"));
  check("model.implication_literal", source.includes("[[(acceptanceId pool e.source, false), (acceptanceId pool e.target, true)]]"));
  check("model.same_assignment", source.includes("truthAssignment (Meaning M rc x) ∘ label"));
  check("model.closed_derives_implication", source.includes("exact ready_step_accepted M hc hparts.1 ha"));
  check("model.same_trace_pool", source.includes("traceDelta N pool (edgeCacheAfter cache e) es"));
  check("model.tail_keys", source.includes("exact hkeys f (List.mem_cons_of_mem e hf)"));
  check("model.same_trace_assignment", source.includes("(old := old ++ edgeDelta N pool cache e) hparts.2 htailkeys hhead"));
  check("source.no_axiom_declaration", !/^\s*axiom\s/m.test(source));
  check("source.no_sorry_or_admit", !/\b(sorry|admit)\b/.test(source));
  check("source.no_unqualified_Word_binder", !/:\s*Word\b/.test(source));
  for (const r of apis.references) identity("api.reference." + r.file, f[r.file].raw, r.pin);
  const core = f["reference/FinitePrefixCertificate.Core.lean.txt"].raw;
  check("api.Ready_decidable", core.includes("instance (w : Word) : Decidable (Ready w)"));
  check("api.ready_step_accepted", core.includes("theorem ready_step_accepted {N : Nat} (M : DFA N) (hc : Closed M)") &&
    core.includes("{w : Word} (hr : Ready w) (ha : M.accepts w)") && core.includes("M.accepts (stepWord w)"));
  check("api.acceptance_fields", prefixRaw.includes("structure AcceptanceAgreement") &&
    prefixRaw.includes("Atom.accept (requestedSample rev slot)"));
  check("api.prefix_exact_coverage", prefixRaw.includes("theorem acceptance_delta_relabel") &&
    prefixRaw.includes("(acceptanceRules N cachedPrefixes cachedWords rev slot).map Rule.clause"));
  check("api.prefix_preservation", prefixRaw.includes("theorem acceptance_delta_preserves_same_assignment") &&
    prefixRaw.includes("(old ++ acceptanceDelta N pool cachedPrefixes cachedWords rev slot)"));
  const stdBasic = input.lean_sources["Lean4.19/Std/Sat/CNF/Basic.lean"].raw;
  const stdRelabel = input.lean_sources["Lean4.19/Std/Sat/CNF/Relabel.lean"].raw;
  const stdList = input.lean_sources["Lean4.19/Init/Data/List/Lemmas.lean"].raw;
  for (const [path, entry] of Object.entries(input.lean_sources)) identity("lean4.19." + path, entry.raw, entry.id);
  for (const sym of ["eval_append","def Sat"]) check("api.basic." + sym, stdBasic.includes(sym));
  for (const sym of ["eval_relabel","relabel_append","def relabel"]) check("api.relabel." + sym, stdRelabel.includes(sym));
  for (const sym of ["mem_cons_self","mem_cons_of_mem","mem_singleton","mem_map"])
    check("api.list." + sym, stdList.includes(sym));
  check("scope.same_fixed_parameters", ["same_dfa","same_rc","same_x","same_pool","same_label","same_old_assignment"].every(k=>semantics.same_assignment[k]===true));
  check("scope.no_rechosen_assignment", semantics.same_assignment.assignment_rechosen === false &&
    semantics.same_assignment.canonical_Reach_substituted === false &&
    semantics.same_assignment.old_numeric_ids_reallocated === false);
  check("scope.target_uncompiled", record.status === "UNCOMPILED_SOURCE_ONLY" && record.actual_object === null &&
    record.actual_compile_receipt === null && record.actual_official_receipt === null && record.actual_axiom_audits === null);
  check("scope.no_execution", record.execution_authorized === false && record.subject_calls === 0 &&
    record.proof_calls === 0 && record.original_intake_calls === 0);
  check("scope.native_and_pool_obligations", semantics.not_discharge.some(x=>x.includes("successor_fold")) &&
    semantics.not_discharge.some(x=>x.includes("allocation")) && semantics.not_discharge.some(x=>x.includes("whole current CNF")));
  const beforeRequest = JSON.parse(input.request_correction.original_request_raw);
  const requestCorrection = JSON.parse(input.request_correction.correction.raw);
  const expectedRequest = JSON.parse(input.request_correction.original_request_raw);
  check("request_delta.exact_nine_fields", requestCorrection.changes.length === 9 &&
    new Set(requestCorrection.changes.map(c=>c.field)).size === 9);
  for (const c of requestCorrection.changes) {
    check("request_delta.before." + c.field, eq(beforeRequest.required_review_fields[c.field], c.before));
    expectedRequest.required_review_fields[c.field] = c.after;
    check("request_delta.after." + c.field, eq(req.required_review_fields[c.field], c.after));
  }
  check("request_delta.no_other_json_changes", eq(expectedRequest, req));
  check("request_delta.original_history_pin", input.request_correction.directory.find(r=>r.name==="original_review_request.json").sha ===
    H.identity(input.request_correction.original_request_raw).git_blob);
  identity("request_delta.correction", input.request_correction.correction.raw, input.request_correction.correction.id);
  check("request_delta.exact_parent", input.current.commit.parents.length === 1 &&
    input.current.commit.parents[0].sha === "2eac7ade557748db13a7940a22f47b9ee5303465");
  const beforeTree = new Map(input.request_correction.original_tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  const treeChanges = [...tree.keys()].filter(path=>tree.get(path).sha !== beforeTree.get(path)?.sha);
  check("request_delta.only_request_path", eq(treeChanges, ["review_request.json"]) && tree.size === beforeTree.size);
  const expectedFields = {
    status:"PASS_NATIVE_EDGE_ACCEPTANCE_CONTINUATION_SOURCE_API", module:req.module,
    source_sha256:req.source.sha256, source_git_blob:req.source.git_blob, source_bytes:req.source.bytes,
    endpoint_plan_sha256:req.endpoint_plan.sha256, endpoint_statements_sha256:req.endpoint_statements.sha256,
    import_inventory_sha256:req.import_inventory.sha256, semantic_contract_sha256:req.semantic_contract.sha256,
    method_correspondence_sha256:req.method_correspondence.sha256, proof_api_reference_sha256:req.proof_api_reference.sha256,
    source_manifest_sha256:req.source_manifest.sha256,
    accepted_import_module_count:30, pending_import_module_count:1, all_import_module_count:31,
    target_closure_module_count:32, endpoint_count:4, endpoints:ep.ordered_endpoints,
    same_dfa:true,same_rc:true,same_x:true,same_pool:true,same_label:true,cache_state_order_preserved:true,
    original_closure_used:true,separate_facts_sound_implication_premise:false,
    actual_python_successor_correspondence_remains_explicit:true,actual_pool_trace_remains_explicit:true,
    pending_prefix_full_acceptance:null,source_only:true,target_compiled:false,execution_authorized:false,
    compiler_calls:0,official_helper_calls:0,original_intake_calls:0
  };
  for (const [key, expected] of Object.entries(expectedFields))
    check("consumer." + key, eq(req.required_review_fields[key], expected));
  check("consumer.reviewed_commit_placeholder", req.required_review_fields.reviewed_commit === "EXACT_IMMUTABLE_PUBLICATION_COMMIT");
  return {
    schema:"p196-edge-independent-source-api-metadata-validation-v1",
    reviewed_commit:input.current.config.commit, reviewed_source:H.identity(source),
    check_count:checks.length, all_checks_pass:checks.every(c=>c.pass),
    failures:checks.filter(c=>!c.pass), checks,
    semantic_body_review_separate:true, source_only:true, subject_calls:0,
    compiler_calls:0, official_helper_calls:0, decoder_calls:0,
    original_log_calls:0, original_artifact_calls:0, proof_calls:0
  };
};