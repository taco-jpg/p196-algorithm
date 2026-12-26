function validateCopy225Data(files, H) {
  const core = JSON.parse(files["core607.json"]);
  const required = JSON.parse(files["required_accepted_pairs.json"]);
  const index = JSON.parse(files["accepted514_source_object_index.json"]);
  const spec = JSON.parse(files["copy225_spec.json"]);
  const authority = new Map(core.pairs.map(p => [p.module, p]));
  const indexed = new Map(index.pairs.map(p => [p.module, p]));
  const emitted = new Set(), checks = [];
  function check(name, passed) {
    checks.push({name, passed: Boolean(passed)});
    if (!passed) throw new Error(name);
  }
  check("core607", core.accepted_count === 607 && authority.size === 607);
  check("required244", required.pairs.length === 244);
  check("exact225", spec.pairs.length === 225 &&
    JSON.stringify(spec.pairs) === JSON.stringify(required.pairs.filter(p =>
      p.accepted_append_order <= 514)));
  for (const p of spec.pairs) {
    check(p.module + "/identity", authority.has(p.module) &&
      indexed.has(p.module) && !emitted.has(p.module));
    for (const key of ["source_sha256", "object_sha256", "imports"])
      check(p.module + "/" + key,
        JSON.stringify(p[key]) === JSON.stringify(authority.get(p.module)[key]));
    for (const dependency of p.imports)
      if (dependency.startsWith("P196."))
        check(p.module + "/dep/" + dependency, emitted.has(dependency));
    emitted.add(p.module);
    for (const kind of ["source", "object"]) {
      const old = indexed.get(p.module)[kind];
      check(p.module + "/" + kind + "/member",
        old.member === "new_proof_gate/lean/" + p[kind + "_relative"]);
      check(p.module + "/" + kind + "/hash",
        old.sha256 === p[kind + "_sha256"]);
      check(p.module + "/" + kind + "/size",
        old.bytes >= 0 && old.bytes <= 64 * 1024 ** 2);
    }
  }
  check("index_git", H.gitBlobOfText(
    files["accepted514_source_object_index.json"], H.utf8) ===
    "3a6644e0b6c7d991874235c5a0c39c3f16dae5ca");
  return {
    schema: "p196-copy225-metadata-validation/v1",
    status: "PASS_METADATA_ONLY",
    checks: checks.length, failed_checks: [],
    source_bytes: spec.pairs.reduce((n, p) => n + indexed.get(p.module).source.bytes, 0),
    object_bytes: spec.pairs.reduce((n, p) => n + indexed.get(p.module).object.bytes, 0),
    original_archive_bytes_read: 0, native_calls: 0,
    python_ast_executed: false, acceptance_assessment_executed: false,
    source_author_review: "Author preparation only; independent Tail review is separate."
  };
}
