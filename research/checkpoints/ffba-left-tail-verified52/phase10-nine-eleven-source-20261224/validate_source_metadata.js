function validateSourcePacket(files, hash, inspect, core) {
  const manifest = JSON.parse(files["manifest.json"]);
  const registry = JSON.parse(files["registry.json"]);
  const checks = [];
  function check(name, condition) {
    checks.push({name, passed: !!condition});
    if (!condition) throw new Error(name);
  }
  check("two_selected_modules", manifest.modules.length === 2);
  check("two_audit_endpoints", manifest.modules.flatMap(x => x.endpoints).length === 2);
  check("outside_completion30", manifest.outside_completion30 === true);
  const sources = manifest.modules.map(row => {
    const text = files[row.source_path], parsed = inspect(text);
    check(row.module + "_source_sha256", hash.sha256(text) === row.source_sha256);
    check(row.module + "_source_bytes", hash.utf8(text).length === row.source_utf8_bytes);
    check(row.module + "_imports", JSON.stringify(parsed.imports) === JSON.stringify(row.imports));
    check(row.module + "_audits", JSON.stringify(parsed.audits) === JSON.stringify(row.endpoints));
    check(row.module + "_declared_endpoints", row.endpoints.every(x => parsed.declarations[x]));
    return {module: row.module, imports: parsed.imports, endpoints: parsed.audits,
      declarations: parsed.declarations};
  });
  check("registry_endpoint_identity", JSON.stringify(registry.endpoints) ===
    JSON.stringify(manifest.modules.flatMap(x => x.endpoints)));
  for (const row of manifest.pending_direct_dependencies) {
    check(row.module + "_not_accepted", !core.pairs.some(x => x.module === row.module));
  }
  const bindings = JSON.parse(files["dependency_bindings.json"]);
  for (const row of bindings.accepted_support) {
    const exact = core.pairs.find(x => x.module === row.module);
    check(row.module + "_accepted_tuple_identity", JSON.stringify(exact) === JSON.stringify(row));
  }
  for (const key of ["compiler_calls","checker_calls","numeric_queries","intake_calls",
    "accepted_proof_reruns"]) check(key + "_zero", manifest[key] === 0);
  return {schema:"p196-source-text-metadata-validation/v1",
    status:"PASS_TEXT_METADATA_ONLY_NOT_LEAN_EXECUTION", checks,
    sources, proof_execution:false, numerical_enumeration:false};
}
