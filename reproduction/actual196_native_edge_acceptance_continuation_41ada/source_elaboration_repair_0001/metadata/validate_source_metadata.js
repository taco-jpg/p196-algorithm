// Source and JSON metadata inspection only. This file never evaluates Lean or any subject program.
function validateEdgeElaborationRepair(input, describe) {
  const checks = [];
  function check(name, pass) { checks.push({name, pass: !!pass}); }
  const oldSource = input.old_source, source = input.source;
  const oldPin = describe(oldSource), newPin = describe(source);
  check("original source exact", JSON.stringify(oldPin) === JSON.stringify(input.original_source));
  check("repaired source exact", JSON.stringify(newPin) === JSON.stringify(input.repaired_source));
  let forward = oldSource;
  for (const edit of input.edits) {
    check("single forward occurrence: " + edit.id, forward.split(edit.before).length - 1 === 1);
    forward = forward.replace(edit.before, edit.after);
  }
  check("two operations only", input.edits.length === 2);
  check("forward reconstructs entire source", forward === source);
  let inverse = source;
  for (const edit of [...input.edits].reverse()) {
    check("single inverse occurrence: " + edit.id, inverse.split(edit.after).length - 1 === 1);
    inverse = inverse.replace(edit.after, edit.before);
  }
  check("inverse reconstructs entire original", inverse === oldSource);
  function header(src, name) {
    const start = src.indexOf("theorem " + name + " ");
    const end = src.indexOf(" := by", start);
    if (start < 0 || end < start) throw Error("missing public statement: " + name);
    return src.slice(start, end) + "\n";
  }
  check("four endpoint statements", Object.keys(input.statements.statements).length === 4);
  for (const [name, row] of Object.entries(input.statements.statements)) {
    check("old statement bytes: " + name, header(oldSource, name) === row.text);
    check("new statement bytes: " + name, header(source, name) === row.text);
    const pin = describe(row.text);
    check("statement identity: " + name, pin.sha256 === row.sha256 && pin.bytes === row.bytes && pin.git_blob === row.git_blob);
  }
  function definitions(src) {
    const starts = [...src.matchAll(/^(?:(?:private|noncomputable)\s+)*(def|structure|inductive|abbrev|theorem)\s+([A-Za-z0-9_'.]+)/gm)];
    return starts.filter(x => x[1] !== "theorem").map(x => {
      const at = starts.indexOf(x);
      return {name:x[2], kind:x[1], text:src.slice(x.index, at+1<starts.length?starts[at+1].index:src.length)};
    });
  }
  const oldDefs = definitions(oldSource), newDefs = definitions(source);
  check("definition count unchanged", oldDefs.length === newDefs.length);
  for (let i=0;i<oldDefs.length;i++) check("definition bytes: " + oldDefs[i].name, JSON.stringify(oldDefs[i]) === JSON.stringify(newDefs[i]));
  check("import declaration unchanged", source.split("\n")[0] === oldSource.split("\n")[0]);
  check("no prohibited proof placeholder", !/\b(?:sorry|admit|native_decide)\b/.test(source));
  check("no new custom axiom", !/^\s*(?:axiom|constant)\s/m.test(source));
  check("strict linter not disabled", !/set_option\s+linter\./.test(source));
  check("explicit exact relabel API", source.includes("Std.Sat.CNF.relabel label\n      ([[ (acceptanceId pool e.source, false),"));
  check("official label-first API", input.relabel_api.includes("def relabel (r : α → β) (f : CNF α) : CNF β := f.map (Clause.relabel r)"));
  check("actual linter diagnostic", input.compiler_log.includes(":134:6: error: try 'simp' instead of 'simpa'"));
  check("actual field diagnostic", input.compiler_log.includes(":158:4: error: invalid field 'relabel'"));
  check("induced sorry diagnostic retained", input.compiler_log.includes("⊢ sorry ="));
  check("failure source matches original", input.failure.source_sha256 === oldPin.sha256 && input.failure.source_bytes === oldPin.bytes);
  check("original one compiler failure", input.failure.compiler_invocations === 1 && input.failure.compiler_returncode === 1);
  check("closed original intake", input.failure.original_intake_closed === true && input.failure.original_log_requests === 1 && input.failure.decoder_invocations === 1);
  check("no original artifact read", input.failure.original_artifact_reads === 0);
  check("no accepted object or endpoint", input.failure.actual_object === null && input.failure.compiled_only_report === null && input.failure.accepted_target_endpoints === 0);
  check("failure compiler log exact", describe(input.compiler_log).sha256 === input.failure.compiler_log_sha256);
  check("failure receipt exact", describe(input.compile_receipt_text).sha256 === input.failure.compiler_receipt_sha256);
  const receipt=JSON.parse(input.compile_receipt_text);
  check("original strict timeout", receipt.timeout_seconds === 60);
  check("original strict memory cap", receipt.virtual_memory_limit_bytes === 8589934592);
  check("original receipt source", receipt.source_sha256 === oldPin.sha256);
  check("original receipt failure", receipt.returncode === 1 && receipt.status === "COMPILER_ERROR");
  const before=receipt.protected_inputs_before, after=receipt.protected_inputs_after;
  check("76 original protections", Object.keys(before).length === 76 && Object.keys(after).length === 76);
  for (const [path,value] of Object.entries(before)) check("unchanged original protection: " + path, JSON.stringify(after[path]) === JSON.stringify(value));
  check("31 inherited module rows", input.inventory.modules.length === 31 && input.previous_inventory.modules.length === 31);
  for (let i=0;i<input.inventory.modules.length;i++) check("unchanged dependency row: " + input.inventory.modules[i].module, JSON.stringify(input.inventory.modules[i]) === JSON.stringify(input.previous_inventory.modules[i]));
  check("same ordered direct imports", JSON.stringify(input.inventory.direct_p196_imports) === JSON.stringify(input.previous_inventory.direct_p196_imports));
  const names = new Set(input.inventory.modules.map(x=>x.module));
  for (const row of input.inventory.modules) for (const dep of row.direct_p196_imports||[]) check("closed import pair: " + row.module + " -> " + dep, names.has(dep));
  check("current 31/32 closure", input.inventory.accepted_dependency_modules === 31 && input.inventory.prospective_total_module_closure === 32 && input.inventory.pending_full_dependency_modules === 0);
  check("inventory new source hash and size", input.inventory.source_sha256 === newPin.sha256 && input.inventory.source_bytes === newPin.bytes && input.inventory.source_git_blob === newPin.git_blob);
  check("genuine Prefix FULL", input.prefix_full.status === "PASS_NATIVE_PREFIX_ACCEPTANCE_CONTINUATION_ORIGINAL_FULL_ACCEPTANCE" && input.prefix_full.full_kernel_acceptance === true);
  check("Prefix FULL unchanged hash", describe(input.prefix_full_text).sha256 === input.inventory.current_prefix_full_acceptance.sha256);
  check("future actual fields remain null", input.record.actual_compile_receipt === null && input.record.actual_object === null && input.record.actual_official_receipt === null && input.record.actual_axiom_audits === null && input.record.independent_repair_review === null);
  check("target remains uncompiled", input.record.target_compiled === false && input.record.source_only === true && input.record.execution_authorized === false);
  check("all author execution counters zero", ["compiler_calls","official_helper_calls","original_intake_calls","ref_mutations","workflow_activation_calls"].every(k=>input.record[k]===0));
  return {schema:"p196-native-edge-elaboration-repair1-author-source-metadata-validation-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL_SOURCE_METADATA_ONLY",checks:checks.length,failed_checks:checks.filter(x=>!x.pass).length,all_checks_pass:checks.every(x=>x.pass),definition_count:oldDefs.length,endpoint_count:4,source_calls:0,compiler_calls:0,proof_calls:0,original_intake_calls:0,results:checks};
}
