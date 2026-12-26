function validateCheckedNumericStage1Data(input, sha256Text) {
  let checks = 0;
  const need = (value, label) => { checks++; if (!value) throw new Error(label); };
  const canonical = value => JSON.stringify(value && typeof value === "object" && !Array.isArray(value)
    ? Object.fromEntries(Object.keys(value).sort().map(key => [key, JSON.parse(canonical(value[key]))]))
    : Array.isArray(value) ? value.map(item => JSON.parse(canonical(item))) : value);
  const equal = (a, b, label) => need(canonical(a) === canonical(b), label);
  const files = input.files, rows = input.rows, J = name => JSON.parse(files[name]);
  const bounded = (items, maximum, label) => { need(items.length <= maximum, label); return items; };
  need(Object.keys(rows).length <= 1000 && Object.keys(files).length <= 500, "Bounded source packet");
  for (const [path, raw] of Object.entries(files)) {
    need(Object.hasOwn(rows, path), "Raw file has an exact descriptor " + path);
    const observed = sha256Text(raw);
    need(observed.sha256 === rows[path].sha256 && observed.bytes === rows[path].bytes, "Exact retained raw identity " + path);
  }
  const binding = J("dependency_binding.json"), contracts = J("acceptance_contracts.json");
  const inventory = J("compile_source/harness/import_inventory.json"), inputs = J("compile_source/harness/execution_inputs.json");
  const requirements = J("requirements.json"), base = J("reference/accepted_stage0_requirements.json");
  const baseInventory = J("reference/accepted_stage0_inventory.json"), sourceReview = J("history/independent_source_api_review.json");
  const endpoint = J("compile_source/harness/endpoint_plan.json"), originalEndpoint = J("reference/target_endpoint_plan.json");
  const compileContract = J("compile_source/first_compile_contract.json"), plan = input.plan;
  const root = "/workspace/scratch/41adaf5a294f", owned = root + "/profile_checked_numeric_characterization/first_compile";
  const module = "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCheckedNumericCharacterization";
  const normalize = path => {
    need(typeof path === "string" && path.length > 0 && !path.includes("\\") && !path.split("/").includes(".."), "Canonical protection path");
    const absolute = path.startsWith("/") ? path : root + "/" + path;
    need(absolute.startsWith(root + "/") && !absolute.includes("//") && !absolute.split("/").includes("."), "Owned normalized protection path");
    return absolute;
  };
  const protectedMap = {};
  const add = (path, hash) => {
    const key = normalize(path);
    need(/^[0-9a-f]{64}$/.test(hash), "Protection SHA256");
    need(!Object.hasOwn(protectedMap, key) || protectedMap[key] === hash, "Consistent protection alias");
    protectedMap[key] = hash;
  };
  const expectedRoles = ["primary","full_acceptance","peer_review","official","invocation","compile","compiler_log","kernel_log","audit_log","audit_query","custody_manifest"];
  equal(Object.keys(binding.stage0).sort(), expectedRoles.slice().sort(), "Eleven original evidence roles");
  const raw = {}, records = {};
  for (const role of expectedRoles) {
    const descriptor = binding.stage0[role];
    equal(Object.keys(descriptor).sort(), ["bytes","path","sha256"], "Strict role descriptor");
    need(Object.hasOwn(files, descriptor.path), "Retained role body " + role);
    raw[role] = files[descriptor.path];
    const observed = sha256Text(raw[role]);
    need(observed.sha256 === descriptor.sha256 && observed.bytes === descriptor.bytes, "Original role hash and byte count " + role);
    if (!["compiler_log","kernel_log","audit_log","audit_query"].includes(role)) records[role] = JSON.parse(raw[role]);
  }
  const {primary,full_acceptance:full,peer_review:peer,official,invocation,compile:compiled} = records;
  need(primary.schema === "p196-certificate-stage0-original-primary-verification-v1" &&
    primary.status === "PASS_FIRST_SAME_OBJECT_OFFICIAL_EVIDENCE_PENDING_INDEPENDENT_REVIEW", "Retained specialized original primary");
  need(full.schema === "p196-numeric-certificate-stage0-root-full-acceptance-v1" &&
    full.status === "PASS_NUMERIC_CERTIFICATE_STAGE0_ORIGINAL_FULL_ACCEPTANCE" &&
    full.full_kernel_acceptance === true && full.stage1_acceptance === false, "Actual Root stage0 FULL only");
  need(peer.schema === "p196-numeric-certificate-stage0-independent-original-full-review-v1" &&
    peer.status === "PASS_NUMERIC_CERTIFICATE_STAGE0_ORIGINAL_FULL_VERIFICATION" &&
    peer.full_kernel_acceptance === true && peer.all_checks_pass === true, "Independent actual stage0 verification");
  equal(full.incomplete_modules, [], "Original empty-list incomplete schema preserved");
  equal(full.complete_modules, ["ProfileCompactCertificateCompleteness"], "Only accepted stage0 module");
  for (const key of ["module","source_commit","run_id","job_id","attempt","source_git_blob","source_sha256","source_bytes","object_git_blob","object_sha256","object_bytes","endpoints","ordered_axiom_audit","kernel_replay","axiom_audit","accepted_dependency_modules","closure_modules","protected_raw_entries","protected_normalized_paths","original_strict_acceptance_commit","original_strict_acceptance_sha256"])
    equal(primary[key], full[key], "Root adopts exact original " + key);
  need(primary.source_commit === "88a3f731276c8836b8b375290a96bef7b840695c" &&
    primary.run_id === 51882710531 && primary.job_id === 160405600075 && primary.attempt === 1, "Original accepted run identity");
  need(peer.original_run_id === primary.run_id && peer.original_job_id === primary.job_id && peer.original_attempt === 1, "Peer original run identity");
  const contract = contracts.stage0;
  for (const key of ["source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob"])
    equal(full[key], contract[key], "Current contract binds original " + key);
  need(full.primary_sha256 === sha256Text(raw.primary).sha256 && full.independent_review_sha256 === sha256Text(raw.peer_review).sha256 &&
    full.custody_manifest_sha256 === sha256Text(raw.custody_manifest).sha256 &&
    contract.full_acceptance_sha256 === sha256Text(raw.full_acceptance).sha256, "Actual acceptance and raw custody linkage");
  need(official.status === "PASS" && invocation.status === "PASS" && official.module === contract.module &&
    invocation.module === contract.module && official.source_recompile === false && invocation.source_recompile === false, "Original official successful unchanged object");
  equal(official.before, official.after, "Original official before/after");
  equal(official.before, invocation.expected_closure, "Original invocation closure");
  equal(invocation.protected_before, invocation.protected_after, "All original protection keys unchanged");
  need(Object.keys(official.before).length === 87 && Object.keys(invocation.protected_before).length === 2920, "Actual closure and raw map counts");
  need(invocation.official_replays === 1 && invocation.fresh_endpoint_audits === 3 && invocation.accepted_import_replays === 0, "One original replay and three original audits");
  need(official.compiler_sha256 === contract.compiler_sha256 && official.checker_sha256 === contract.checker_sha256 &&
    invocation.helper_sha256 === contract.helper_sha256 && invocation.plan_sha256 === contract.actual_plan_sha256 &&
    invocation.wrapper_sha256 === contract.actual_wrapper_sha256 && invocation.official_receipt_sha256 === sha256Text(raw.official).sha256, "Exact original tools and same-object binding");
  equal(official.endpoints, contract.endpoints, "Three ordered original endpoints");
  equal(full.endpoints, peer.qualified_endpoints, "Final accepted endpoint order");
  const parseAudit = (text, endpoints) => {
    const pattern = /\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*/gy;
    let offset = 0, result = {};
    while (offset < text.length) {
      pattern.lastIndex = offset;
      const match = pattern.exec(text);
      need(match !== null && match.index === offset, "Exact original audit grammar");
      const values = match[2] === undefined ? [] : match[2].split(",").map(x => x.trim()).filter(Boolean);
      need(!Object.hasOwn(result, match[1]) && new Set(values).size === values.length &&
        values.every(x => ["propext","Classical.choice","Quot.sound"].includes(x)), "Allowed unique original axioms");
      result[match[1]] = values; offset = pattern.lastIndex;
    }
    equal(Object.keys(result), endpoints, "Original ordered audit names");
    return result;
  };
  const audited = parseAudit(raw.audit_log, contract.endpoints);
  equal(audited, full.ordered_axiom_audit, "Final original audit record");
  equal(audited, invocation.ordered_axiom_audit, "Invocation original audit record");
  equal(parseAudit(raw.compiler_log, contract.endpoints), audited, "Original compiler axiom records");
  need(raw.audit_query === "import " + contract.module + "\n" + contract.endpoints.map(x => "#print axioms " + x + "\n").join(""), "Exact original imported query bytes");
  need(raw.kernel_log === "replaying " + contract.module + "\n", "Exact original kernel log");
  equal(official.steps, [full.kernel_replay, full.axiom_audit], "Actual ordered successful processes");
  need(official.steps.every(x => x.returncode === 0) &&
    official.steps[0].log_sha256 === sha256Text(raw.kernel_log).sha256 &&
    official.steps[1].log_sha256 === sha256Text(raw.audit_log).sha256, "Original process logs and success");
  need(compiled.status === "COMPILER_SUCCESS" && compiled.returncode === 0 &&
    compiled.source_sha256 === contract.source_sha256 && compiled.object_sha256 === contract.object_sha256 &&
    compiled.object_bytes === 128520 && compiled.compiler_sha256 === contract.compiler_sha256 &&
    compiled.official_replay === false && compiled.old_import_build === false &&
    compiled.timeout_seconds === 60 && compiled.virtual_memory_limit_bytes === 8589934592, "Original strict source/object and limits");
  equal(compiled.protected_inputs_before, compiled.protected_inputs_after, "Original strict before/after");
  need(compiled.protected_inputs_unchanged === true && Object.keys(compiled.protected_inputs_before).length === 2513 &&
    compiled.compiler_log_sha256 === sha256Text(raw.compiler_log).sha256, "Original strict protection and log pins");
  for (const [path, hash] of Object.entries(invocation.protected_before)) add(path, hash);
  need(Object.keys(protectedMap).length === 2748, "Exact normalized original protection union");
  for (const [path, hash] of Object.entries(compiled.protected_inputs_before)) need(protectedMap[normalize(path)] === hash, "Retained original compile protection");
  const byName = Object.fromEntries(inventory.modules.map(row => [row.module, row]));
  need(inventory.modules.length === 87 && Object.keys(byName).length === 87 &&
    inventory.accepted_dependency_modules === 87 && inventory.prospective_total_module_closure === 88 &&
    inventory.module === module, "Current target has exactly 87 accepted imports");
  equal(inventory.direct_p196_imports, [contract.module], "Single actual accepted direct import");
  equal(inventory.direct_imports, inventory.direct_p196_imports, "Direct import aliases");
  need(baseInventory.modules.length === 86, "Original 86-import metadata");
  for (const row of baseInventory.modules) equal(byName[row.module], row, "Unchanged accepted old import row " + row.module);
  const pairs = {};
  for (const row of inventory.modules) {
    need(protectedMap[normalize(row.source)] === row.source_sha256 &&
      protectedMap[normalize(row.object)] === row.object_sha256, "Every accepted pair is protected " + row.module);
    pairs[row.module] = {source:row.source_sha256,object:row.object_sha256};
  }
  equal(pairs, official.before, "All 87 pairs are the actual accepted parent closure");
  const reached = new Set(), pending = [...inventory.direct_p196_imports];
  while (pending.length) {
    const name = pending.pop(); if (reached.has(name)) continue;
    need(Object.hasOwn(byName, name) && name !== module, "Accepted graph node");
    reached.add(name); pending.push(...byName[name].direct_p196_imports);
    need(reached.size <= 87 && pending.length <= 1000, "Bounded import graph");
  }
  equal([...reached].sort(), Object.keys(byName).sort(), "No omitted or invented import");
  need(base.required_paths === 2535 && base.destinations.length === 2535 && base.distinct_payloads === 1519 &&
    Object.keys(base.contents).length === 1519, "Original restoration base");
  const destinations = Object.fromEntries(requirements.destinations.map(row => [row.path,row]));
  for (const row of base.destinations) {
    equal(destinations[row.path], row, "Original destination unchanged");
    need(protectedMap[row.path] === row.sha256, "Original destination belongs to accepted map");
  }
  for (const [key, value] of Object.entries(base.contents)) equal(requirements.contents[key], value, "Original content locator unchanged");
  equal(requirements.artifacts, base.artifacts, "Original artifact descriptors unchanged");
  equal(requirements.runtime, base.runtime, "Original runtime descriptors unchanged");
  for (const descriptor of Object.values(binding.stage0)) add(owned + "/" + descriptor.path, descriptor.sha256);
  add(owned + "/source_api_review.json", contracts.target.source_api_sha256);
  need(Object.keys(protectedMap).length === 2760, "Twelve new evidence aliases only");
  const inputMap = {};
  for (const row of bounded(inputs.protected_files, 3000, "Bounded input map")) {
    need(!Object.hasOwn(inputMap, row.path), "Unique compile input path");
    inputMap[row.path] = row.sha256;
    need(destinations[row.path].bytes === row.bytes && destinations[row.path].sha256 === row.sha256, "Input and restoration descriptor");
  }
  equal(inputMap, protectedMap, "Complete new input map");
  need(requirements.destinations.length === requirements.required_paths && requirements.required_paths === 2760 &&
    Object.keys(destinations).length === 2760 && Object.keys(requirements.contents).length === requirements.distinct_payloads &&
    requirements.distinct_payloads === 1564, "Exact current restoration counts");
  for (const row of requirements.destinations) {
    const content = requirements.contents[row.content_key];
    need(row.content_key === row.sha256 && content.sha256 === row.sha256 &&
      Number.isInteger(row.bytes) && row.bytes >= 0 && content.bytes === row.bytes, "Restoration content identity");
  }
  need(requirements.required_bytes === requirements.destinations.reduce((n,x)=>n+x.bytes,0) &&
    requirements.unique_bytes === Object.values(requirements.contents).reduce((n,x)=>n+x.bytes,0), "Exact byte totals");
  const targetBase = root + "/anchored_successor_normalization/native/lean/" + module.replaceAll(".", "/");
  need(!Object.hasOwn(inputMap, targetBase+".lean") && !Object.hasOwn(inputMap, targetBase+".olean"), "New target source and object absent");
  need(requirements.new_runtime_destination === owned + "/hosted_runtime" &&
    !Object.keys(inputMap).some(x=>x.startsWith(owned+"/hosted_runtime/")), "Fresh runtime READY destination disjoint");
  const targetRaw = files["compile_source/ProfileCheckedNumericCharacterization.lean.txt"];
  const targetPin = sha256Text(targetRaw);
  need(targetPin.sha256 === "d14839a1c529d46013be4b88906168817ccdeca73291a308c0f990feab91ced2" &&
    targetPin.bytes === 3644 && sourceReview.source_sha256 === targetPin.sha256 &&
    sourceReview.source_bytes === 3644 && sourceReview.status === "PASS_CHECKED_NUMERIC_CHARACTERIZATION_SOURCE_API", "Exact unchanged target and source/API peer");
  const oldSource = files["history/accepted_target_source/reference/ProfileCompactCertificateCompleteness.lean"];
  const currentSource = files["reference/accepted_stage0_source.lean"];
  const binder = "(candidate_onehot : candidate.OneHot)";
  need(oldSource.split(binder).length === 2 && oldSource.replace(binder,"(_candidate_onehot : candidate.OneHot)") === currentSource, "Exact accepted unused-binder repair");
  need(sha256Text(oldSource).sha256 === sourceReview.direct_import_source_sha256 &&
    sha256Text(currentSource).sha256 === contract.source_sha256, "Historical and current dependency API bodies are distinct and pinned");
  need(sourceReview.numeric_source_sha256 === byName["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause"].source_sha256, "Numeric source is unchanged from API review");
  equal(endpoint.endpoints, originalEndpoint.endpoints, "Recorded target endpoint types unchanged");
  need(endpoint.accepted_dependency_count === 87 && endpoint.pending_dependency_modules.length === 0 &&
    endpoint.prospective_import_count === 87 && endpoint.prospective_closure === 88, "Actual endpoint dependency adoption only");
  need(compileContract.source_bytes === 3644 && compileContract.module_count === 1 && compileContract.endpoint_count === 1 &&
    compileContract.dependency_count === 87 && compileContract.complete_closure_count === 88 &&
    compileContract.protected_paths === 2760 && compileContract.first_timeout_seconds === 60 &&
    compileContract.address_space_limit_bytes === 8589934592 && compileContract.lean_threads === 1 &&
    compileContract.stack_kib === 262144, "Strict first-compile scope and unchanged limits");
  for (const [field,path] of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",
    execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",
    endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",source_review_sha256:"compile_source/independent_source_API_review.json"}))
    need(compileContract[field] === rows[path].sha256, "Named compile contract digest " + field);
  need(inputs.import_inventory_sha256 === rows["compile_source/harness/import_inventory.json"].sha256 &&
    inputs.requirements_sha256 === rows["requirements.json"].sha256 &&
    binding.contracts_sha256 === rows["acceptance_contracts.json"].sha256, "All data digest links");
  need(sourceReview.actual_object === null && compileContract.actual_object === null &&
    compileContract.actual_compile_receipt === null && compileContract.actual_official_receipt === null &&
    compileContract.target_compiled === false && compileContract.formal_acceptance === false, "No new actual target evidence invented");
  const futureKeys = ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id",
    "actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"];
  need(futureKeys.every(key=>plan[key]===null), "All future actual process fields remain null");
  need(plan.hosted_target_compile_limit === 1 && plan.official_replays === 0 && plan.old_import_compiles === 0 &&
    plan.stage0_source_recompiles === 0 && plan.stage0_official_replays === 0 &&
    plan.stage0_original_intake_calls === 0 && plan.consumed_original_batch_reused === false, "Only one prospective new strict compile");
  const fixtures = {binding,contracts,contract,target:contracts.target,source_peer:contracts.target,inventory,inputs,requirements,
    base_inventory:baseInventory,base,source_review:sourceReview,primary,full,peer,official,invocation,compiled,
    adoption:contracts.historical_source_api_adoption,parent:byName[contract.module],steps:official.steps,plan};
  const guard = files["require_actual_dependencies.py"], selectorRows = [];
  const selector = /\b([a-z_][a-z_0-9]*)(\[(?:'[^'\r\n]+'|\d+)\](?:\[(?:'[^'\r\n]+'|\d+)\])*)/g;
  let match;
  while ((match=selector.exec(guard))) {
    if (!Object.hasOwn(fixtures, match[1])) continue;
    const path = [...match[2].matchAll(/\[(?:'([^']+)'|(\d+))\]/g)].map(x=>x[1]===undefined?Number(x[2]):x[1]);
    let value=fixtures[match[1]];
    for (const key of path) { need(value!==null && typeof value==="object" && Object.hasOwn(value,key), "Every named JSON consumer exists "+match[0]); value=value[key]; }
    selectorRows.push({offset:match.index,root:match[1],path,type:value===null?"null":Array.isArray(value)?"array":typeof value});
  }
  need(selectorRows.length===262, "All named literal guard selectors audited");
  return {schema:"p196-checked-numeric-characterization-source-data-validation-v1",
    status:"PASS_ACTUAL_DEPENDENCY_DATA_BOUNDARY_ONLY",checks_passed:checks,
    accepted_dependencies:87,target_closure:88,protected_paths:2760,distinct_payloads:1564,
    original_raw_protections:2920,original_normalized_paths:2748,new_evidence_aliases:12,
    named_literal_selectors:selectorRows.length,selector_audit:selectorRows,
    target_source_sha256:targetPin.sha256,target_source_bytes:3644,source_review_sha256:contracts.target.source_api_sha256,
    accepted_stage0_full_sha256:contract.full_acceptance_sha256,
    subject_evaluations:0,AST_calls:0,compiler_calls:0,checker_calls:0,original_log_reads:0,archive_reads:0,
    proof_calls:0,restoration_calls:0,activation_calls:0,operations_review_granted:false};
}
