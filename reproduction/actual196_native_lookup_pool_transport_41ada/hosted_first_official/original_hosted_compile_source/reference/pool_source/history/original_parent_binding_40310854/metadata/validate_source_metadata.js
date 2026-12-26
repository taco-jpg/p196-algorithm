function validatePoolTransportMetadata(input, hash) {
  const records = [];
  const check = (name, value) => records.push({name, pass: value === true});
  const source = input.source;
  const identity = hash.identity(source);
  check("exact new source identity", JSON.stringify(identity) === JSON.stringify(input.source_identity));
  check("frozen Lookup source identity", hash.identity(input.lookup_source).sha256 === "2a979c57d94c2463bb9991a340207e2ad6ce2e4b30016b59396ca74a81fdd6a5" && hash.identity(input.lookup_source).bytes === 22032);
  check("direct import is only Lookup", JSON.stringify((source.match(/^import .+$/gm) || [])) === JSON.stringify(["import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture"]));
  check("four public theorems", (source.match(/^theorem /gm) || []).length === 4);
  check("one private structural congruence helper", (source.match(/^private theorem /gm) || []).length === 1 && source.includes("induction expected generalizing observed ledger"));
  check("observed getter agreement definition", source.includes("∀ row ∈ getterReturns observed, p row.1 = q row.1"));
  check("same recorded ledger extension", source.includes("ih rest ((actualKey, value) :: ledger) hrest"));
  check("confirmed head and tail constructors", source.includes("List.Mem.head _") && source.includes("List.Mem.tail _ hmem"));
  check("exact Boolean checker equality", source.includes("checkCapture p expected observed = checkCapture q expected observed"));
  check("prefix transport uses q", source.includes("exact checked_prefix_capture N q cached rev observed"));
  check("acceptance transport uses q", source.includes("exact checked_acceptance_capture N q cachedPrefixes cachedWords rev slot observed"));
  check("same assignment theorem uses q", source.includes("exact checked_acceptance_same_assignment M rc x q label"));
  check("full pool label agreement retained", source.includes("(hkeys : AcceptanceAgreement q label rev slot)"));
  check("old assignment premise retained", source.includes("(hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old)"));
  check("same q delta appended", source.includes("(old ++ acceptanceDelta N q cachedPrefixes cachedWords rev slot)"));
  check("no proof bypass tokens", !/\b(sorry|admit|native_decide|unsafe)\b/.test(source) && !/^\s*axiom\s/m.test(source));
  check("no concrete state enumeration", !source.includes("List.finRange") && !source.includes("native_decide"));
  const prints = Array.from(source.matchAll(/^#print axioms (\w+)$/gm), m => m[1]);
  check("exact four ordered audit names", JSON.stringify(prints) === JSON.stringify(input.short_endpoints));
  check("accepted rows unchanged", JSON.stringify(input.inventory.modules) === JSON.stringify(input.parent_inventory.modules));
  check("31 accepted rows", input.inventory.accepted_import_module_count === 31 && input.inventory.modules.length === 31);
  check("one pending Lookup row", input.inventory.pending_import_module_count === 1 && input.inventory.pending_modules.length === 1 && input.inventory.pending_modules[0].module.endsWith(".NativeLookupClauseCapture"));
  check("32 imports and 33 total closure", input.inventory.all_import_module_count === 32 && input.inventory.target_closure_module_count === 33);
  check("pending full receipt and object remain null", input.inventory.pending_modules[0].full_acceptance === null && input.inventory.pending_modules[0].object_sha256 === null && input.inventory.pending_modules[0].compile_receipt === null && input.inventory.pending_modules[0].official_receipt === null);
  check("target uncompiled", input.inventory.target_compiled === false && input.inventory.actual_object === null && input.inventory.actual_compile_receipt === null && input.inventory.actual_official_receipt === null);
  const names = new Set(input.inventory.modules.map(row => row.module));
  check("accepted module names unique", names.size === 31);
  for (const row of input.inventory.modules) {
    const old = input.parent_inventory.modules.find(x => x.module === row.module);
    check("exact accepted pair " + row.module, !!old && row.source_sha256 === old.source_sha256 && row.object_sha256 === old.object_sha256);
    check("closed accepted import graph " + row.module, (row.direct_p196_imports || []).every(name => names.has(name)));
  }
  for (const row of input.statements) check("exact endpoint statement " + row.name, source.includes(row.statement + " := by"));
  return {schema: "p196-native-lookup-pool-transport-source-metadata-checks-v1", status: records.every(x => x.pass) ? "PASS_SOURCE_TEXT_METADATA_ONLY" : "FAIL_SOURCE_TEXT_METADATA_ONLY", checks: records.length, failed: records.filter(x => !x.pass).length, records, subject_calls: 0, source_evaluations: 0, compiler_calls: 0, proof_calls: 0, original_calls: 0};
}
return validatePoolTransportMetadata;
