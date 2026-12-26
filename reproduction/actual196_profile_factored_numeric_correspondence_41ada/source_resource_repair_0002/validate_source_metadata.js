function validateFactoredResourceRepair2(files, H) {
  const checks = [];
  function need(label, pass) {
    checks.push({ label, pass: !!pass });
    if (!pass) throw new Error(label);
  }
  function read(path) { need("input " + path, typeof files[path] === "string"); return files[path]; }
  function obj(path) { return JSON.parse(read(path)); }
  function declaration(text, name) {
    const escaped = name.replaceAll(".", "\\.");
    const m = new RegExp("^(?:private )?(?:inductive|def|theorem)\\s+" + escaped + "(?=\\s|\\{)", "m").exec(text);
    if (!m) throw new Error("declaration " + name);
    const end = text.indexOf("\n\n", m.index);
    return text.slice(m.index, end < 0 ? text.length : end);
  }
  const sourcePath = "lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileFactoredNumericCorrespondence.lean.txt";
  const history = "history/previous_resource_repair_source/";
  const old = read(history + sourcePath), current = read(sourcePath);
  const record = obj("source_record.json"), derivation = obj("source_derivation.json");
  const inventory = obj("dependency_inventory.json"), oldInventory = obj(history + "dependency_inventory.json");
  const endpoint = obj("endpoint_plan.json"), oldEndpoint = obj(history + "endpoint_plan.json");
  const progress = obj("declaration_progress_contract.json"), assessment = obj("resource_assessment.json");
  need("current exact descriptor", JSON.stringify(H.describe(current)) === JSON.stringify(record.source));
  need("old exact descriptor", JSON.stringify(H.describe(old)) === JSON.stringify(record.previous_source));
  let forward = old;
  for (const [i, operation] of derivation.operations.entries()) {
    need("single exact operation " + i, operation.replacements === 1 && operation.offsets_before.length === 1);
    const offset = operation.offsets_before[0];
    need("forward bytes " + i, forward.slice(offset, offset + operation.before.length) === operation.before);
    forward = forward.slice(0, offset) + operation.after + forward.slice(offset + operation.before.length);
  }
  need("complete forward source", forward === current);
  let inverse = current;
  for (const [i, operation] of [...derivation.operations].reverse().entries()) {
    const offset = operation.offsets_before[0];
    need("inverse bytes " + i, inverse.slice(offset, offset + operation.after.length) === operation.after);
    inverse = inverse.slice(0, offset) + operation.before + inverse.slice(offset + operation.after.length);
  }
  need("complete original source inverse", inverse === old);
  need("27 exact operations", derivation.operation_count === 27 && derivation.replacement_count === 27);
  const names = [...old.matchAll(/^(?:private )?(?:inductive|def|theorem)\s+([A-Za-z_][A-Za-z0-9_.]*)/gm)].map(m => m[1]);
  need("22 original declaration names", names.length === 22);
  const unchanged = [];
  for (const name of names) {
    const a = declaration(old, name), b = declaration(current, name);
    if (name === "valid_row_holds") {
      need("row theorem type unchanged", a.split(" := by")[0] === b.split(" := by")[0]);
      need("row helpers explicitly fixed", !/apply |simp/.test(b));
      for (const [helper, expected] of [["implication_clause", 2], ["implication2_clause", 5], ["reverse_clause", 2]])
        need("explicit " + helper, (b.match(new RegExp("exact " + helper + " \\(Meaning M rc z last\\)", "g")) || []).length === expected);
      need("ten row cases", (b.match(/^  \| /gm) || []).length === 10);
      need("singleton membership direct", b.includes("List.Mem.head [], hrows.initial"));
    } else {
      need("unchanged declaration " + name, a === b);
      unchanged.push({ name, ...H.describe(a) });
    }
  }
  const statements = [];
  need("ordered endpoint names unchanged", JSON.stringify(endpoint.endpoints) === JSON.stringify(oldEndpoint.endpoints));
  need("four endpoints", endpoint.endpoints.length === 4 && endpoint.endpoint_count === 4 && endpoint.module_count === 1);
  for (const qualified of endpoint.endpoints) {
    const name = qualified.split(".").pop(), a = declaration(old, name).split(" := by")[0], b = declaration(current, name).split(" := by")[0];
    need("endpoint type " + name, a === b); statements.push({ name, ...H.describe(a) });
  }
  need("all 87 dependency rows unchanged", inventory.modules.length === 87 && JSON.stringify(inventory.modules) === JSON.stringify(oldInventory.modules));
  for (let i = 0; i < inventory.modules.length; i++) {
    need("accepted source row " + i, inventory.modules[i].source_sha256 === oldInventory.modules[i].source_sha256);
    need("accepted object row " + i, inventory.modules[i].object_sha256 === oldInventory.modules[i].object_sha256);
  }
  need("exact source inventory hash/size", inventory.source_sha256 === record.source.sha256 && inventory.source_bytes === record.source.bytes);
  need("exact endpoint hash/size", endpoint.source_sha256 === record.source.sha256 && endpoint.source_bytes === record.source.bytes);
  need("87 imports / 88 closure", inventory.accepted_dependency_modules === 87 && inventory.prospective_total_module_closure === 88 && endpoint.accepted_dependencies === 87 && endpoint.target_closure === 88);
  for (const prefix of ["import ", "#print axioms "])
    need("unchanged " + prefix, JSON.stringify(old.split("\n").filter(x => x.startsWith(prefix))) === JSON.stringify(current.split("\n").filter(x => x.startsWith(prefix))));
  need("original resource options retained", JSON.stringify(old.split("\n").filter(x => x.startsWith("set_option "))) === JSON.stringify(current.split("\n").filter(x => x.startsWith("set_option ") && x !== "set_option stderrAsMessages false")));
  need("single diagnostic capture option", current.split("set_option stderrAsMessages false").length === 2);
  const opaqueNames = ["IncomingProfile.Table.rep", "IncomingProfile.Quotient.Table.sourceGroups", "IncomingProfile.Quotient.Table.applications", "IncomingProfile.Quotient.Table.targetInputPairs", "IncomingProfile.Quotient.Table.targetApplications"];
  const attr = current.indexOf("attribute [local irreducible]"), first = current.indexOf("inductive Key");
  need("early single opacity block", attr >= 0 && attr < first && current.split("attribute [local irreducible]").length === 2);
  for (const name of opaqueNames) need("local symbolic name " + name, current.slice(attr, first).includes("\n  " + name + "\n"));
  need("quotient alias left reducible", !current.slice(attr, first).includes("\n  IncomingProfile.Quotient.Table.rep\n"));
  const table = read("reference/IncomingProfileQuotientTable.lean.txt");
  need("accepted quotient alias", table.includes("abbrev rep := Agent104.DFASafety.NativeVendor.IncomingProfile.Table.rep"));
  const io = read("reference/lean_4_19/Init_System_IO.lean.txt"), evaluator = read("reference/lean_4_19/Lean_Elab_BuiltinEvalCommand.lean.txt");
  need("core existing stream API", io.includes("opaque getStderr : BaseIO FS.Stream") && io.includes("flush   : IO Unit") && io.includes("def Stream.putStrLn (strm : FS.Stream) (s : String) : IO Unit"));
  need("original #eval stream isolation", evaluator.includes("let (output, exOrRes) ← IO.FS.withIsolatedStreams do"));
  const core = read("reference/lean_4_19/Lean_CoreM.lean.txt"), commands = read("reference/lean_4_19/Lean_Elab_Command.lean.txt"), frontend = read("reference/lean_4_19/Lean_Language_Lean.lean.txt");
  need("registered diagnostic option", core.includes("register_builtin_option stderrAsMessages : Bool"));
  need("command capture follows option", commands.includes("isolateStderr := Core.stderrAsMessages.get (← getOptions)"));
  need("frontend capture follows option", frontend.includes("isolateStderr := Core.stderrAsMessages.get scope.opts"));
  need("existing stream only", current.includes("let stream ← IO.getStderr") && !current.includes("IO.FS.Handle.mk") && !/^#eval/m.test(current));
  need("immediate existing-stream flush source", current.includes('stream.putStrLn ("P196_FACTORED_DECL " ++ label.getString)\n    stream.flush'));
  need("no hidden progress callers", (current.match(/^factored_decl_progress "/gm) || []).length === 24 && progress.markers.length === 24);
  let diagnosticBytes = 0;
  for (const [i, marker] of progress.markers.entries()) {
    need("ordered diagnostic label " + i, marker.ordinal === i && current.split('factored_decl_progress "' + marker.label + '"').length === 2);
    diagnosticBytes += H.bytes("P196_FACTORED_DECL " + marker.label + "\n");
  }
  need("exact fixed diagnostic budget", diagnosticBytes === 1062 && progress.maximum_raw_marker_bytes === 1062 && progress.maximum_calls === 24);
  need("diagnostics unobserved", progress.actual_emission_observed === false && progress.compiler_calls === 0);
  const receipt = obj("reference/current_compile_receipt.json");
  need("retained failure source", receipt.source_sha256 === record.previous_source.sha256);
  need("retained timeout no object", receipt.status === "TIMEOUT" && receipt.returncode === null && receipt.object_sha256 === undefined);
  need("retained exact failure log", H.sha256(read("reference/current_compiler.log")) === receipt.compiler_log_sha256);
  need("2369 original protections unchanged", Object.keys(receipt.protected_inputs_before).length === 2369 && JSON.stringify(receipt.protected_inputs_before) === JSON.stringify(receipt.protected_inputs_after));
  need("60s / 8GiB unchanged", receipt.timeout_seconds === 60 && receipt.virtual_memory_limit_bytes === 8589934592 && assessment.limits.wall_seconds === 60 && assessment.limits.address_space_bytes === 8589934592 && assessment.limits.limits_increased === false);
  need("hotspot remains hypothesis", assessment.hotspot_located === false && assessment.resource_behavior === "UNOBSERVED");
  for (const field of ["actual_source_review", "actual_compile_receipt", "actual_object", "actual_official_acceptance", "native_enablement"])
    need("future field null " + field, record[field] === null);
  need("all target / old-operation counters zero", ["target_compiler_calls", "old_source_reruns", "old_proof_replays", "old_controls_repeated", "solver_calls", "original_provider_log_or_artifact_calls", "AST_calls"].every(k => record[k] === 0));
  return { status: "PASS_SOURCE_METADATA_ONLY", checks: checks.length, all_checks_pass: true, rows: checks, unchanged_declarations: unchanged, endpoint_statements: statements, subject_calls: 0, AST_calls: 0, compiler_calls: 0, original_intake_calls: 0 };
}
