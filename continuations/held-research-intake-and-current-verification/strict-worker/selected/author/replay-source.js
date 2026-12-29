return function(source, externalRawByGitBlob, H) {
  const records = new Map(source.records.map(record => [record.path, record]));
  for (const record of source.required_complete_external_records) {
    if (records.has(record.path)) throw Error("Duplicate SOURCE record: " + record.path);
    const raw = externalRawByGitBlob[record.identity.git_blob];
    if (typeof raw !== "string") throw Error("Missing complete external record: " + record.path);
    records.set(record.path, {...record, complete_utf8: raw});
  }
  function body(path) {
    const record = records.get(path);
    if (!record || typeof record.complete_utf8 !== "string") throw Error("Missing complete body: " + path);
    const actual = H.pin(record.complete_utf8), expected = record.identity;
    if (actual.bytes !== expected.bytes || actual.sha256 !== expected.sha256 || actual.git_blob !== expected.git_blob)
      throw Error("Whole identity differs: " + path);
    return {raw: record.complete_utf8, identity: actual};
  }
  for (const path of records.keys()) body(path);
  const current = {};
  for (const path of records.keys()) if (path.startsWith("worker/") || path.startsWith("outer/")) current[path] = body(path);
  const correspondenceIndex = JSON.parse(body("evidence/correspondence-index.json").raw);
  const correspondence_parts = correspondenceIndex.parts.map(part => body(part.path));
  const predecessor = {...current};
  for (const part of correspondence_parts) for (const pair of JSON.parse(part.raw).pairs) {
    const path = pair.path.startsWith("outer/") ? pair.path : "worker/" + pair.path;
    predecessor[path] = {raw: pair.before_complete_utf8, identity: pair.before};
  }
  const codeInput = {
    pairs: JSON.parse(body("evidence/code-correspondence.json").raw).pairs,
    owner_rows: body("evidence/actual-owner-rows.json"),
    C45: body("inputs/C45-component.json"),
    canonical_reader: body("canonical/physical_migration.py"),
    checkpoint_tests: body("worker/test_checkpoint_output_accounting.py"),
    payloads: ["original/workflow-before.yml", "original/workflow-current.yml", "original/helper-current.py"].map(body)
  };
  const codeChecks = new Function(body("author/check-code.js").raw)()(codeInput, H);
  const completeChecks = new Function(body("author/check-current-source.js").raw)()({
    current, predecessor, correspondence_parts,
    sidecar_context: body("inputs/sidecar-context-prerequisites.json"),
    canonical_mutations: 0
  }, H);
  return {status: "PASS", complete_record_count: records.size,
          code_checks: codeChecks.check_count, current_checks: completeChecks.check_count,
          total_static_checks: codeChecks.check_count + completeChecks.check_count,
          actual_Python: null, actual_worker: null,
          qualification: "Static SOURCE replay only; no Python, Git, process, network, native or canonical mutation."};
};