function inspectConstructorPacket(files, originalRows, describe) {
  const checks = [];
  function need(condition, label) {
    checks.push({label, pass: condition === true});
    if (!condition) throw new Error(label);
  }
  const src = files["lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/Seed196Constructor.lean"];
  const inv = JSON.parse(files["import_inventory.json"]);
  const ep = JSON.parse(files["endpoint_plan.json"]);
  const con = JSON.parse(files["semantic_contract.json"]);
  const actual = describe(src);
  need(actual.sha256 === inv.source_sha256, "source inventory hash");
  need(actual.bytes === inv.source_bytes, "source inventory bytes");
  need(actual.sha256 === ep.source_sha256 && actual.bytes === ep.source_bytes, "source endpoint pin");
  const names = [...src.matchAll(/^theorem (\w+)/gm)].map(x => x[1]);
  need(names.length === 4 && ep.endpoints.length === 4, "four public endpoints");
  for (let i = 0; i < names.length; i++) {
    need(ep.endpoints[i] === "Agent104.DFASafety.NativeCNF.Seed196Constructor." + names[i], "endpoint order " + i);
    need(src.includes("#print axioms " + names[i]), "endpoint audit print " + i);
  }
  const bare = src.replace(/\/-[\s\S]*?-\//g, "").replace(/--[^\n]*/g, "");
  need(!/\b(sorry|admit|axiom|unsafe|partial)\b/.test(bare), "no proof holes or new axioms");
  need(!/^#(?:eval|reduce|check)/m.test(bare), "no subject evaluation command");
  need(!/native_decide|implemented_by|extern|run_tac|IO\.|Lean\.Elab/m.test(bare), "no executable proof escape");
  need(src.startsWith("import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules\n"), "one exact direct import");
  need((src.match(/^import /gm) || []).length === 1, "no pending direct import");
  need(inv.modules.length === 30 && inv.accepted_import_module_count === 30 && inv.target_closure_module_count === 31, "accepted closure 30/31");
  const by = new Map(originalRows.map(r => [r.module, r]));
  const selected = new Set(inv.modules.map(r => r.module));
  need(selected.size === 30, "unique module names");
  for (const row of inv.modules) {
    need(JSON.stringify(row) === JSON.stringify(by.get(row.module)), "original row unchanged " + row.module);
    need(typeof row.source_sha256 === "string" && /^[0-9a-f]{64}$/.test(row.source_sha256), "source digest " + row.module);
    need(typeof row.object_sha256 === "string" && /^[0-9a-f]{64}$/.test(row.object_sha256), "object digest " + row.module);
    need(Number.isInteger(row.source_bytes) && row.source_bytes > 0, "source length " + row.module);
    need(Number.isInteger(row.object_bytes) && row.object_bytes > 0, "object length " + row.module);
    for (const imp of row.direct_p196_imports) need(selected.has(imp), "closed import " + row.module + " -> " + imp);
  }
  const reached = new Set();
  function visit(name) {
    if (reached.has(name)) return;
    const row = by.get(name);
    need(!!row, "reachable accepted module " + name);
    reached.add(name);
    for (const imp of row.direct_p196_imports) visit(imp);
  }
  visit("P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules");
  need(reached.size === selected.size && [...reached].every(n => selected.has(n)), "exact transitive closure only");
  need(![...selected].some(n => /ExistingPoolKeyBridge|OriginalPoolAssignment/.test(n)), "no pending source dependency");
  need(inv.pending_import_modules.length === 0, "no pending imported modules");
  const agreement = src.slice(src.indexOf("structure PoolLabelAgreement"), src.indexOf("/-- Ascending"));
  for (const f of ["d", "sEmpty", "sSeed", "eSeed", "accept196"]) need(agreement.includes("\n  " + f + " :"), "finite label field " + f);
  need(!agreement.includes("(xs : List Nat)") && !agreement.includes("(z : Fin 11)"), "no unused prefix/terminal key agreement");
  need(src.includes("label (pool (.accept [7] (some 9))) = Atom.accept seedSample"), "exact accept tuple");
  need(src.includes("label (pool (.e a.val 10)) = Atom.e a seedSample.slot"), "exact terminal slot");
  need(src.includes("def seedSample : Sample := ⟨[7], ⟨10, by decide⟩⟩"), "seed sample coordinates");
  need(src.includes("def seedLetter : Fin 19 := ⟨7, by decide⟩"), "seed input symbol");
  need(src.includes("def initialState {N : Nat} (hN : 0 < N) : Fin N := ⟨0, hN⟩"), "fixed native start");
  const numeric = src.slice(src.indexOf("def constructorCNF"), src.indexOf("/-- The corresponding complete"));
  const rules = src.slice(src.indexOf("def constructorRules"), src.indexOf("def constructorFacts"));
  need(numeric.includes(".d a.val 7 b.val"), "numeric transition coordinate order");
  need(numeric.includes("[[(pool (.accept [7] (some 9)), true)]]"), "final positive unit");
  need(rules.includes("[.acceptForward seedSample a, .acceptBackward seedSample a]"), "acceptance rows interleaved");
  need(numeric.indexOf("(pool (.accept [7] (some 9)), false)") < numeric.indexOf("(pool (.accept [7] (some 9)), true)"), "forward before backward");
  need(!/\.rc|\.x|monitor|closure|and_var|or_var/.test(numeric), "fragment excludes additional families");
  need(!/Rule\.clause|constructorRules/.test(numeric), "numeric shape is independent of rule list");
  need(src.includes("def constructorFacts : Facts :="), "fixed facts definition");
  need(src.includes("required := [([], 0)]") && src.includes("positive := [seedSample.word]"), "only original seed and initial fact");
  const sat = src.slice(src.indexOf("theorem constructor196_same_assignment"), src.indexOf("#print axioms constructor196_facts_sound"));
  for (const forbidden of ["(hs :", "(hc :", "FactsSound", "CutSupport", "DirectRows", "NativeClosureRows", "Reach M", "assignExisting"]) need(!sat.includes(forbidden), "same-assignment endpoint omits " + forbidden);
  need(sat.includes("Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)"), "exact same assignment");
  need(sat.includes("(constructorCNF M.positive pool)"), "exact concrete fragment");
  need(src.includes("Std.Sat.CNF.eval_relabel"), "accepted relabel evaluation API");
  need(src.includes("d_total M rc x") && src.includes("accept_backward M rc x seedSample"), "accepted row theorem reuse");
  need(con.ordered_blocks.length === 7, "seven ordered source blocks");
  need(con.same_dfa && con.same_rc_relation && con.same_input_collector_x && con.same_label && con.same_pool_ids, "same witness fields");
  need(con.rc_replaced_by_reach === false, "no overmarked Rc shortcut");
  need(con.future_gate.actual_native_binding === null && con.future_gate.native_enablement === null, "actual native gate null");
  for (const [key, value] of Object.entries(con.execution)) need(value === 0, "zero subject count " + key);
  for (const [key, value] of Object.entries(con.future_gate)) need(value === null, "unbound future " + key);
  need(ep.strict_compile_receipt === null && ep.object_sha256 === null && ep.full_acceptance === null, "uncompiled endpoint gate");
  need(ep.allowed_axioms.join(",") === "Classical.choice,Quot.sound,propext", "accepted parent axiom allowlist");
  return {status:"PASS_SOURCE_TEXT_AND_METADATA_ONLY",checks:checks.length,records:checks,compiled:false,subject_calls:0};
}
