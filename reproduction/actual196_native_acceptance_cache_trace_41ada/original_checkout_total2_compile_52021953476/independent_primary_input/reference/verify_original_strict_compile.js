function verifyNativeAcceptanceCacheTraceCheckoutTotal2OriginalStrictCompile(input, expectedActualInputPin, helpers) {
  "use strict";
  const checks = [];
  const requireValue = (id, value) => {
    const row = {id, pass: value === true};
    checks.push(row);
    if (!row.pass) {
      const error = new Error(id);
      error.checks = checks.slice();
      throw error;
    }
  };
  const object = value => value !== null && typeof value === "object" && !Array.isArray(value);
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const integer = value => Number.isSafeInteger(value) && value >= 0;
  const sha256 = value => typeof value === "string" && /^[0-9a-f]{64}$/.test(value);
  const git = value => typeof value === "string" && /^[0-9a-f]{40}$/.test(value);
  const canonical = value => {
    if (Array.isArray(value)) return "[" + value.map(canonical).join(",") + "]";
    if (object(value)) return "{" + Object.keys(value).sort().map(key => JSON.stringify(key) + ":" + canonical(value[key])).join(",") + "}";
    return JSON.stringify(value);
  };
  const equal = (left, right) => canonical(left) === canonical(right);
  const equalBytes = (left, right) => left.length === right.length && left.every((value, i) => value === right[i]);
  requireValue("explicit current input object", object(input));
  requireValue("explicit pinned SHA256 primitive", object(helpers) && typeof helpers.sha256Bytes === "function");

  function utf8Bytes(text, maximum, label) {
    requireValue(label + "/bounded text", typeof text === "string" && text.length <= maximum);
    const bytes = [];
    let validScalars = true, withinLimit = true;
    for (const point of text) {
      const n = point.codePointAt(0);
      if (n >= 0xD800 && n <= 0xDFFF) { validScalars = false; break; }
      if (n <= 0x7F) bytes.push(n);
      else if (n <= 0x7FF) bytes.push(0xC0 | (n >>> 6), 0x80 | (n & 63));
      else if (n <= 0xFFFF) bytes.push(0xE0 | (n >>> 12), 0x80 | ((n >>> 6) & 63), 0x80 | (n & 63));
      else bytes.push(0xF0 | (n >>> 18), 0x80 | ((n >>> 12) & 63), 0x80 | ((n >>> 6) & 63), 0x80 | (n & 63));
      if (bytes.length > maximum) { withinLimit = false; break; }
    }
    requireValue(label + "/paired Unicode scalars", validScalars);
    requireValue(label + "/UTF8 size cap", withinLimit);
    return bytes;
  }
  function bytesPin(bytes, label) {
    const value = helpers.sha256Bytes(bytes);
    requireValue(label + "/SHA256 primitive result", object(value) && sha256(value.sha256) && value.bytes === bytes.length);
    return {sha256: value.sha256, bytes: value.bytes};
  }
  function textPin(text, maximum, label) {
    return bytesPin(utf8Bytes(text, maximum, label), label);
  }
  function pinnedJSON(raw, pin, maximum, label) {
    requireValue(label + "/explicit immutable pin", object(pin) && sha256(pin.sha256) && integer(pin.bytes) && pin.bytes <= maximum);
    requireValue(label + "/exact raw identity", equal(textPin(raw, maximum, label), {sha256: pin.sha256, bytes: pin.bytes}));
    const value = JSON.parse(raw);
    requireValue(label + "/JSON object", object(value));
    return value;
  }

  const fixed = pinnedJSON(input.fixed_inputs_raw, {
    sha256: "efcdfefb44438acc7e8c87dbcce8a97d76f87d38ee1578c6ecf34fb534fc069c", bytes: 10850
  }, 1 << 20, "frozen current expectations");
  requireValue("frozen Cache repair1 identity", fixed.schema === "p196-cache-trace-repair1-primary-fixed-inputs-v1" &&
    fixed.reviewed_operations_source_commit === "027331c837f615ae0e3639a816982193b4d8230d" &&
    fixed.source.sha256 === "aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964" &&
    fixed.source.bytes === 19540 && fixed.accepted_imports === 34 && fixed.target_closure === 35 &&
    fixed.prior_protected_paths === 90 && fixed.compile_protected_paths === 91 && fixed.endpoints.length === 4);
  const actual = pinnedJSON(input.actual_input_raw, expectedActualInputPin, 8 << 20, "independently bound current actual input");
  requireValue("genuine bound input scope", actual.schema === "p196-cache-trace-repair1-primary-actual-input-v1" &&
    actual.status === "BOUND_CURRENT_ORIGINAL_RAW_INPUTS_FOR_ROOT_PRIMARY" &&
    actual.reviewed_operations_source_commit === fixed.reviewed_operations_source_commit &&
    actual.fixed_inputs_sha256 === "efcdfefb44438acc7e8c87dbcce8a97d76f87d38ee1578c6ecf34fb534fc069c" &&
    actual.original_intake_owner === "Root" && actual.primary_owner === "Root" && actual.readback_exact === true);
  requireValue("genuine distinct actual tuple", git(actual.source_commit) && git(actual.source_tree) &&
    integer(actual.run_id) && actual.run_id > 0 && integer(actual.job_id) && actual.job_id > 0 && actual.attempt === 1 &&
    actual.source_commit !== fixed.reviewed_operations_source_commit &&
    actual.source_commit !== fixed.forbidden_prior_tuple.source_commit &&
    actual.run_id !== fixed.forbidden_prior_tuple.run_id && actual.job_id !== fixed.forbidden_prior_tuple.job_id);
  requireValue("closed single current original intake", actual.original_log_requests === 1 && actual.decoder_invocations === 1 &&
    actual.original_artifact_reads === 0 && actual.original_intake_closed === true && actual.primary_invocations_before === 0);
  requireValue("current reviewed decoder source binding", equal(actual.decoder_source, fixed.decoder_source) &&
    actual.decoder_function === fixed.decoder_function && equal(actual.sha256_helper, fixed.sha256_helper));
  requireValue("bound original raw log header", object(actual.original_log) && sha256(actual.original_log.sha256) &&
    integer(actual.original_log.bytes) && actual.original_log.bytes > 0 && actual.original_log.bytes <= fixed.maximum_original_log_utf8_bytes);
  requireValue("explicit four current provider raw pins", object(actual.provider_pins) &&
    equal(Object.keys(actual.provider_pins).sort(), ["commit", "run", "jobs", "source_runs"].sort()));

  const provider = {};
  for (const name of ["commit", "run", "jobs", "source_runs"]) {
    provider[name] = pinnedJSON(input[name + "_raw"], actual.provider_pins[name], fixed.maximum_provider_json_utf8_bytes, "current provider " + name);
  }
  requireValue("actual activation commit and sole reviewed parent", provider.commit.sha === actual.source_commit &&
    provider.commit.tree.sha === actual.source_tree && Array.isArray(provider.commit.parents) &&
    equal(provider.commit.parents.map(row => row.sha), [fixed.reviewed_operations_source_commit]));
  requireValue("current successful original run", provider.run.id === actual.run_id && provider.run.run_attempt === 1 &&
    provider.run.head_sha === actual.source_commit && provider.run.head_branch === fixed.branch &&
    provider.run.path === fixed.workflow_path && provider.run.event === fixed.event &&
    provider.run.status === "completed" && provider.run.conclusion === "success" &&
    provider.run.repository.full_name === fixed.repository);
  requireValue("complete current job metadata", Array.isArray(provider.jobs.jobs) &&
    provider.jobs.total_count === provider.jobs.jobs.length && provider.jobs.jobs.length < 100);
  const jobs = provider.jobs.jobs.filter(row => row.id === actual.job_id);
  requireValue("one exact successful original job", jobs.length === 1 && jobs[0].run_id === actual.run_id &&
    jobs[0].name === fixed.job_name && jobs[0].status === "completed" && jobs[0].conclusion === "success");
  requireValue("complete source-run metadata", Array.isArray(provider.source_runs.workflow_runs) &&
    provider.source_runs.total_count === provider.source_runs.workflow_runs.length && provider.source_runs.total_count < 100);
  const runs = provider.source_runs.workflow_runs.filter(row => row.head_sha === actual.source_commit && row.path === fixed.workflow_path);
  requireValue("only this first original for this exact source and workflow", runs.length === 1 && runs[0].id === actual.run_id && runs[0].run_attempt === 1);

  const plan = pinnedJSON(input.plan_raw, fixed.plan, 1 << 20, "unchanged reviewed compile plan");
  const inventory = pinnedJSON(input.import_inventory_raw, fixed.import_inventory, 1 << 20, "same accepted import inventory");
  const execution = pinnedJSON(input.execution_inputs_raw, fixed.execution_inputs, 1 << 20, "same prior protected inputs");
  requireValue("current source raw", equal(textPin(input.source_raw, fixed.maximum_file_bytes, "current Lean source"),
    {sha256: fixed.source.sha256, bytes: fixed.source.bytes}));
  requireValue("frozen plan limits and current source", plan.module === fixed.module && plan.source_sha256 === fixed.source.sha256 &&
    plan.source_bytes === 19540 && plan.accepted_dependencies === 34 && plan.target_closure === 35 &&
    plan.protected_paths === 90 && plan.prospective_compile_protection_entries === 91 && equal(plan.endpoints, fixed.endpoints) &&
    plan.first_timeout_seconds === 60 && plan.address_space_limit_bytes === 8589934592 && plan.lean_threads === 1 &&
    plan.stack_kib === 262144 && plan.warnings_fatal === true && plan.hosted_target_compile_limit === 1);
  requireValue("same 34 accepted rows and 90 prior protections", Array.isArray(inventory.modules) && inventory.modules.length === 34 &&
    inventory.accepted_dependency_modules === 34 && inventory.prospective_total_module_closure === 35 &&
    Array.isArray(execution.protected_files) && execution.protected_files.length === 90);
  const prior = Object.create(null);
  for (const row of execution.protected_files) {
    requireValue("unique prior path " + row.path, typeof row.path === "string" && row.path.startsWith(fixed.root + "/") &&
      sha256(row.sha256) && integer(row.bytes) && !own(prior, row.path));
    prior[row.path] = row.sha256;
  }
  requireValue("target is new relative to prior protection map", !own(prior, fixed.source_path) && Object.keys(prior).length === 90);
  const protectedBefore = Object.assign(Object.create(null), prior, {[fixed.source_path]: fixed.source.sha256});

  const decoded = pinnedJSON(input.decoded_raw, actual.decoded, fixed.maximum_decoded_json_utf8_bytes, "exact current decoder output");
  requireValue("exact current decoded protocol and non-proof boundary", decoded.schema === fixed.decoded_schema &&
    decoded.status === "PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY" && decoded.original_proof_stage_status === "NOT_INFERRED" &&
    decoded.proof_acceptance === false && decoded.artifact_downloads === 0 && decoded.archive_scans === 0 &&
    decoded.compiler_calls === 0 && decoded.checker_calls === 0 && decoded.proof_calls === 0);
  requireValue("23 current raw headers and 20 exact exports", Array.isArray(decoded.records) && decoded.records.length === 23 &&
    object(decoded.files) && Object.keys(decoded.files).length === 20 && equal(decoded.records, actual.raw_headers));
  requireValue("matching current diagnostic header", decoded.diagnostic_begin.schema === fixed.protocol &&
    decoded.diagnostic_begin.files_planned === 23 && decoded.diagnostic_begin.maximum_file_bytes === fixed.maximum_file_bytes &&
    decoded.diagnostic_begin.maximum_total_bytes === fixed.maximum_total_bytes);

  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function base64Bytes(text, expected, label) {
    requireValue(label + "/bounded encoded raw", typeof text === "string" && integer(expected) && expected <= fixed.maximum_file_bytes &&
      text.length === 4 * Math.ceil(expected / 3) && /^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text));
    const bytes = [];
    for (let i = 0; i < text.length; i += 4) {
      const a = alphabet.indexOf(text[i]), b = alphabet.indexOf(text[i + 1]);
      const c = text[i + 2] === "=" ? 0 : alphabet.indexOf(text[i + 2]);
      const d = text[i + 3] === "=" ? 0 : alphabet.indexOf(text[i + 3]);
      bytes.push((a << 2) | (b >>> 4));
      if (text[i + 2] !== "=") bytes.push(((b & 15) << 4) | (c >>> 2));
      if (text[i + 3] !== "=") bytes.push(((c & 3) << 6) | d);
      if (text[i + 2] === "=") requireValue(label + "/canonical final two padding bytes", (b & 15) === 0);
      else if (text[i + 3] === "=") requireValue(label + "/canonical final padding byte", (c & 3) === 0);
    }
    requireValue(label + "/decoded raw length", bytes.length === expected);
    return bytes;
  }
  const rawBytes = Object.create(null);
  let exportedBytes = 0;
  for (let i = 0; i < fixed.fixed_roles.length; i++) {
    const expected = fixed.fixed_roles[i], header = decoded.records[i];
    requireValue("ordered fixed role " + i, object(header) && header.role === expected.role && header.path === expected.path);
    if (fixed.required_absent_roles.includes(expected.role)) {
      requireValue("required absent failure role " + expected.role, header.status === "ABSENT_FROM_THIS_EXECUTION" && !own(decoded.files, expected.role));
      continue;
    }
    const file = decoded.files[expected.role];
    requireValue("exact raw file header " + expected.role, header.status === "EXACT_RAW_BYTES" && object(file) &&
      file.path === expected.path && integer(file.bytes) && file.bytes <= fixed.maximum_file_bytes && sha256(file.sha256) &&
      file.bytes === header.bytes && file.sha256 === header.sha256);
    rawBytes[expected.role] = base64Bytes(file.base64, file.bytes, expected.role);
    requireValue("genuine raw bytes " + expected.role, equal(bytesPin(rawBytes[expected.role], expected.role),
      {sha256: file.sha256, bytes: file.bytes}));
    if (file.utf8 !== null) requireValue("exact UTF8 view " + expected.role,
      equalBytes(utf8Bytes(file.utf8, fixed.maximum_file_bytes, expected.role), rawBytes[expected.role]));
    exportedBytes += file.bytes;
    requireValue("bounded cumulative raw bytes " + expected.role, exportedBytes <= fixed.maximum_total_bytes);
  }
  requireValue("current exact terminal inventory", decoded.diagnostic_end.files_exported === 20 &&
    decoded.diagnostic_end.raw_bytes_exported === exportedBytes && equal(decoded.diagnostic_end.file_records, decoded.records) &&
    decoded.diagnostic_end.proof_status_not_inferred === true);
  function roleJSON(role) {
    const file = decoded.files[role];
    requireValue("raw JSON role " + role, object(file) && typeof file.utf8 === "string");
    const value = JSON.parse(file.utf8);
    requireValue("object JSON role " + role, object(value));
    return value;
  }
  const receipt = roleJSON("compiler_stage_receipt"), started = roleJSON("compiler_stage_started");
  const report = roleJSON("compiled_only_report"), invocation = roleJSON("compile_invocation");
  const restored = roleJSON("restored_inputs"), installation = roleJSON("installation_receipt"), mirrors = roleJSON("compiler_stage_mirrors");
  const files = decoded.files;
  requireValue("exact bound original receipt and object headers",
    equal(actual.compile_receipt, {sha256: files.compiler_stage_receipt.sha256, bytes: files.compiler_stage_receipt.bytes}) &&
    equal(actual.compiler_log, {sha256: files.compiler_stage_log.sha256, bytes: files.compiler_stage_log.bytes}) &&
    equal(actual.object, {sha256: files.compiler_stage_object.sha256, bytes: files.compiler_stage_object.bytes}));
  requireValue("genuine current strict compiler success", receipt.status === "COMPILER_SUCCESS" && receipt.returncode === 0 &&
    receipt.module === fixed.module && receipt.source_sha256 === fixed.source.sha256 && receipt.harness_sha256 === fixed.harness_sha256 &&
    receipt.compiler_sha256 === fixed.compiler_sha256 && receipt.old_import_build === false && receipt.official_replay === false);
  requireValue("unchanged strict resources", receipt.timeout_seconds === 60 && receipt.virtual_memory_limit_bytes === 8589934592 &&
    typeof receipt.wall_seconds === "number" && Number.isFinite(receipt.wall_seconds) && receipt.wall_seconds >= 0 && receipt.wall_seconds < 60);
  requireValue("one-thread fixed-stack fatal-warning compiler command", equal(receipt.command,
    [fixed.compiler_path, "-j1", "-s262144", "-DwarningAsError=true", "-o", fixed.stage_path + "/module.olean", fixed.source_path]));
  requireValue("exact isolated compiler environment", receipt.LEAN_SYSROOT === fixed.lean_sysroot && receipt.LEAN_PATH === fixed.lean_root &&
    receipt.stage_path === fixed.stage_path && receipt.workspace_attempt === fixed.workspace_attempt);
  requireValue("original started record", started.status === "RUNNING" && started.module === fixed.module &&
    started.source_sha256 === fixed.source.sha256 && equal(started.command, receipt.command) && equal(started.protected_inputs_before, receipt.protected_inputs_before));
  requireValue("exact 91 protection entries before and after", Object.keys(protectedBefore).length === 91 &&
    equal(receipt.protected_inputs_before, protectedBefore) && receipt.protected_inputs_unchanged === true &&
    equal(receipt.protected_inputs_after, protectedBefore));
  requireValue("exact current source snapshot", files.compiler_stage_source_snapshot.utf8 === input.source_raw &&
    files.compiler_stage_source_snapshot.sha256 === fixed.source.sha256 && files.compiler_stage_source_snapshot.bytes === 19540);
  requireValue("exact original receipt and log mirrors", typeof files.compiler_stage_log.utf8 === "string" &&
    typeof files.compiler_workspace_log.utf8 === "string" &&
    files.compiler_stage_receipt.utf8 === files.compiler_workspace_receipt.utf8 &&
    files.compiler_stage_log.utf8 === files.compiler_workspace_log.utf8 && receipt.compiler_log_sha256 === files.compiler_stage_log.sha256);
  requireValue("genuine current olean object", integer(receipt.object_bytes) && receipt.object_bytes >= 64 &&
    receipt.object_bytes === files.compiler_stage_object.bytes && receipt.object_sha256 === files.compiler_stage_object.sha256 &&
    equal(rawBytes.compiler_stage_object.slice(0, 5), [111, 108, 101, 97, 110]));
  requireValue("original mirror completion", mirrors.receipt_sha256 === files.compiler_stage_receipt.sha256 && object(mirrors.mirrors) &&
    equal(Object.keys(mirrors.mirrors).sort(), ["source.lean.snapshot", "compiler.log", "receipt.json", "attempt_object", "installed_object"].sort()) &&
    Object.values(mirrors.mirrors).every(row => row.status === "MATCH"));

  const closure = Object.create(null);
  for (const row of inventory.modules) {
    requireValue("same unique protected import pair " + row.module, typeof row.module === "string" && !own(closure, row.module) &&
      prior[fixed.root + "/" + row.source] === row.source_sha256 && prior[fixed.root + "/" + row.object] === row.object_sha256);
    closure[row.module] = {source: row.source_sha256, object: row.object_sha256};
  }
  requireValue("same 34 imports exclude new target", Object.keys(closure).length === 34 && !own(closure, fixed.module));
  closure[fixed.module] = {source: fixed.source.sha256, object: receipt.object_sha256};
  requireValue("exact new 35-module closure", equal(report.complete_closure, closure) && Object.keys(closure).length === 35);
  requireValue("compiled-only report boundary", report.schema === "p196-native-acceptance-cache-trace-hosted-compiled-only-v1" &&
    report.status === "COMPILED_ONLY_OFFICIAL_PENDING" && report.full_kernel_acceptance === false && report.P196 === "UNRESOLVED");
  requireValue("current actual run and source binding", report.source_commit === actual.source_commit && report.run_id === actual.run_id &&
    report.run_attempt === 1 && invocation.source_commit === actual.source_commit && report.module === fixed.module &&
    report.source_sha256 === fixed.source.sha256 && invocation.source_sha256 === fixed.source.sha256);
  requireValue("same genuine report object", report.object_sha256 === receipt.object_sha256 && report.object_bytes === receipt.object_bytes);
  requireValue("exact report raw receipt links", report.compile_receipt_sha256 === files.compiler_stage_receipt.sha256 &&
    report.compile_started_sha256 === files.compiler_stage_started.sha256 && report.compiler_log_sha256 === files.compiler_stage_log.sha256 &&
    report.source_snapshot_sha256 === fixed.source.sha256 && report.hosted_plan_sha256 === fixed.plan.sha256 &&
    report.harness_sha256 === fixed.harness_sha256 && invocation.harness_sha256 === fixed.harness_sha256);
  requireValue("one new compiler and no old proof action", report.compile_helper_invocations === 1 && report.new_target_compilations === 1 &&
    invocation.compile_helper_invocations === 1 && report.old_import_compiles === 0 && report.old_proof_replays === 0 &&
    report.official_replays === 0 && report.fresh_imported_axiom_audits === 0 && invocation.old_import_compiles === 0 &&
    invocation.old_proof_replays === 0 && invocation.official_replays === 0);
  requireValue("exact 90 prior and 91 compile protections", report.accepted_dependencies === 34 && report.original_protected_paths === 90 &&
    report.actual_compile_protection_entries === 91 && report.old_inputs_unchanged === true && equal(restored.restored_files, prior) &&
    equal(invocation.prior_protected_files, prior));
  requireValue("genuine restoration and first helper invocation", restored.status === "EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED" &&
    restored.requirements_sha256 === plan.requirements_sha256 && restored.p196_compilations === 0 && restored.p196_replays === 0 &&
    invocation.status === "NEW_COMPILER_HELPER_STARTING" && equal(invocation.command, plan.compiler_command));
  requireValue("exact installation and no precompile proof call", installation.status === "EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL" &&
    installation.compiler_calls === 0 && installation.checker_calls === 0 && installation.old_protected_inputs_unchanged === true &&
    installation.old_protected_rows === 90 && installation.source_sha256 === fixed.source.sha256 &&
    installation.harness_sha256 === fixed.harness_sha256 && installation.compile_contract_sha256 === plan.compile_contract_sha256 &&
    invocation.installation_receipt_sha256 === files.installation_receipt.sha256);
  requireValue("same four ordered planned endpoints", equal(report.planned_official_endpoints, fixed.endpoints));
  const pattern = /'([^']+)' depends on axioms: \[([\s\S]*?)\]\n/g;
  const printed = [...files.compiler_stage_log.utf8.matchAll(pattern)];
  requireValue("four ordered original axiom print names", printed.length === 4 && equal(printed.map(row => row[1]), fixed.endpoints));
  requireValue("no unexplained original compiler output", files.compiler_stage_log.utf8.replace(pattern, "").trim() === "");
  const axioms = printed.map(row => row[2].trim() === "" ? [] : row[2].split(",").map(value => value.trim()));
  for (let i = 0; i < axioms.length; i++) requireValue("allowed original axioms " + i,
    new Set(axioms[i]).size === axioms[i].length && axioms[i].every(value => fixed.allowed_axioms.includes(value)));

  const result = {
    schema: "p196-cache-trace-elaboration-repair1-original-strict-compile-primary-v1",
    status: "PASS_ORIGINAL_STRICT_COMPILE_METADATA_PENDING_INDEPENDENT_REVIEW",
    all_checks_pass: true, checks: checks.length, module: fixed.module,
    reviewed_operations_source_commit: fixed.reviewed_operations_source_commit,
    source_commit: actual.source_commit, run_id: actual.run_id, job_id: actual.job_id, attempt: 1,
    source_sha256: fixed.source.sha256, source_bytes: 19540,
    object_sha256: receipt.object_sha256, object_bytes: receipt.object_bytes,
    compile_receipt_sha256: files.compiler_stage_receipt.sha256, compiler_log_sha256: files.compiler_stage_log.sha256,
    original_log_sha256: actual.original_log.sha256, original_log_bytes: actual.original_log.bytes,
    current_actual_input_sha256: expectedActualInputPin.sha256,
    compile_returncode: 0, compile_seconds: receipt.wall_seconds, max_rss_kib: receipt.max_rss_kib,
    accepted_imports: 34, total_closure: 35, original_protections: 90, protected_inputs: 91,
    all_protected_inputs_unchanged: true, endpoints: fixed.endpoints, ordered_axioms: axioms,
    new_target_compilations: 1, old_import_compiles: 0, old_proof_replays: 0,
    official_replays: 0, fresh_imported_axiom_audits: 0, full_kernel_acceptance: false,
    original_log_requests: 1, decoder_invocations: 1, original_artifact_reads: 0, original_intake_closed: true,
    primary_invocations_for_this_original: 1,
    scope: "Current repaired CacheTrace strict compile metadata only; same-object official replay and four fresh endpoint audits remain separate.",
    P196: "UNRESOLVED"
  };
  return {checks, result};
}
