function validatePhase10TwoFour(input, sha256, utf8) {
  const out = [];
  const check = (id, pass) => { out.push({id, pass: !!pass}); if (!pass) throw new Error(id); };
  const f = input.files;
  const manifest = JSON.parse(f["manifest.json"]);
  const registry = JSON.parse(f["registry.json"]);
  const bindings = JSON.parse(f["dependency_bindings.json"]);
  const statements = JSON.parse(f["endpoint_statements.json"]);
  const source = f["RootEightPhaseTenTwoFourPrefix.lean"];
  check("twelve_original_tree_files", Object.keys(f).length === 12);
  for (const row of input.readbacks) {
    check("original_blob_bytes:" + row.path, utf8(f[row.path]).length === row.utf8_bytes);
    check("original_blob_sha256:" + row.path, sha256(f[row.path]) === row.sha256);
  }
  check("one_module_two_endpoints", manifest.module_count === 1 && manifest.endpoint_count === 2);
  const m = manifest.modules[0];
  check("selected_source_hash", sha256(source) === m.source_sha256 && m.source_sha256 === input.expected_source_sha256);
  check("selected_source_bytes", utf8(source).length === m.source_utf8_bytes && m.source_utf8_bytes === 16812);
  const imports = [...source.matchAll(/^import (.+)$/gm)].map(x => x[1]);
  check("exact_import_list", JSON.stringify(imports) === JSON.stringify(m.imports));
  check("exact_registry_endpoints", JSON.stringify(registry.endpoints) === JSON.stringify(m.endpoints));
  check("exact_registry_modules", JSON.stringify(registry.modules) === JSON.stringify([m.module]));
  check("exact_print_audits", [...source.matchAll(/^#print axioms (.+)$/gm)].length === 2);
  for (const name of m.endpoints) {
    const shortName = name.split(".").pop();
    const start = source.indexOf("theorem " + shortName + "\n");
    const end = source.indexOf(" := by", start);
    check("public_header:" + name, start >= 0 && end > start && source.slice(start, end + 3) === statements[name]);
    check("audit:" + name, source.includes("#print axioms " + shortName + "\n"));
    check("endpoint_module:" + name, registry.endpoint_modules[name] === m.module);
  }
  for (const b of bindings.bindings) {
    check("pending_source:" + b.path, sha256(f[b.path]) === b.sha256 && utf8(f[b.path]).length === b.utf8_bytes);
  }
  for (const b of bindings.accepted_support) {
    const p = input.accepted_pairs.find(x => x.module === b.module);
    check("accepted_tuple:" + b.module, !!p && p.source_sha256 === b.source_sha256 &&
      p.object_sha256 === b.object_sha256 && JSON.stringify(p.imports) === JSON.stringify(b.imports));
    const a = input.accepted_sources.find(x => x.sha256 === b.source_sha256);
    check("accepted_API_text:" + b.module, !!a && sha256(a.text) === b.source_sha256);
  }
  check("core426_hash", sha256(input.core_text) === manifest.accepted_context.core_sha256);
  check("core426_count", input.accepted_pairs.length === 426);
  check("Root_dependency_review_hash", sha256(input.root_review_text) === input.root_review_sha256);
  const rr = JSON.parse(input.root_review_text);
  check("Root_review_matches_pending_pair", rr.modules.every(x => manifest.pending_source_bindings.some(y => y.sha256 === x.source_sha256)));
  const tr = JSON.parse(f["adopted_review/head_two_third_review_44abbe8b.json"]);
  check("Tail_dependency_review_hash", sha256(f["adopted_review/head_two_third_review_44abbe8b.json"]) === input.tail_review_sha256);
  check("Tail_review_matches_pending_pair", tr.modules.every(x => manifest.pending_source_bindings.some(y => y.sha256 === x.source_sha256)));
  check("no_holes_or_native_decide", !/\b(sorry|admit|native_decide)\b/.test(source));
  check("no_new_axiom_or_unsafe", !/^\s*(axiom|unsafe|#eval|#reduce)\b/m.test(source));
  check("explicit_accounting_namespace", source.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("limits_preserved", source.includes("set_option maxHeartbeats 4000000") && source.includes("set_option autoImplicit false") && source.includes("set_option Elab.async false"));
  check("raw_nil_boundary_retained", source.includes("(T=[] → V.tail.tail.headD 0=6)"));
  check("physical_nil_boundary_uses_exact_six", source.includes("have hx6 : (Q 13).tail.tail.headD 0=6"));
  check("full_phase11_row", source.includes("Q 11=(9::11::T)++[10]"));
  check("full_phase12_row", source.includes("Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2]"));
  return {schema:"p196-source-independent-data-validation/v1", status:"PASS_CLOUD_TEXT_AND_BINDING_CHECKS",
    execution_context:"FUNCTIONS_V8_NATIVE_OFFLINE", checks:out, count:out.length,
    proof_or_numeric_execution:false, native_AST_or_Lean_execution:false};
}