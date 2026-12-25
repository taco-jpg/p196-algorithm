function validateRestorationCollision(input, hash) {
  const checks = [];
  function need(ok, label) { if (!ok) throw new Error(label); checks.push(label); }
  const req = JSON.parse(input.requirements);
  const oldReady = JSON.parse(input.originalReady);
  const newReady = JSON.parse(input.currentReady);
  const layout = JSON.parse(input.runtimeLayout);
  const failure = JSON.parse(input.originalFailure);
  const execution = JSON.parse(input.recoveryExecution);
  const directory = JSON.parse(input.directory);
  const base = '/workspace/scratch/41adaf5a294f';
  const target = base + '/profile_strengthened_witness/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json';
  need(hash(input.requirements).sha256 === 'f7a6358f274230459316047c13b9ba29bde23dae5547605f48ba7430c131b334', 'Original immutable requirements');
  need(hash(input.restorer).sha256 === '37fec1a45759e82690c9ff761b814b1d8e13a8d0356621b76e7cfdc5f974ae97', 'Original immutable restorer');
  need(hash(input.originalReady).sha256 === 'ddf131936defe6a04b33b31d75374bdfe70ad998cb42fe2a6a8ad505ea725871', 'Original compile runtime receipt');
  need(hash(input.currentReady).sha256 === 'b611fba1705d86f8f30788c5c55f2e2371eb9d58f3d42df84242051a7221fd03', 'Actual failed-operation runtime receipt');
  need(req.destinations.length === 1556 && Object.keys(req.contents).length === 848, 'All original restoration requirements retained');
  const index = req.destinations.findIndex(row => row.path === target);
  need(index === 1203, 'Exact ordered colliding destination');
  need(req.destinations[index].sha256 === hash(input.originalReady).sha256 && req.destinations[index].bytes === 3983, 'Old receipt remains the protected input');
  need(req.contents[req.destinations[index].content_key].blob === '621872a70a01358afc5c49533f62d9909c88204b', 'Original raw Git locator');
  need(input.restorer.includes("destination = ROOT / 'profile_strengthened_witness/first_compile/hosted_runtime'"), 'Fresh runtime used the old receipt directory');
  need(input.restorer.includes("ready_path = destination / 'NATIVE_RUNTIME_READY.json'"), 'Fresh runtime receipt path collision');
  need(input.restorer.indexOf('restorer.restore_runtime()') < input.restorer.indexOf('restorer.restore_inputs()'), 'Runtime receipt exists before old inputs are restored');
  need(input.restorer.includes("if target.exists():\n                checked(target, row['sha256'], row['bytes'])"), 'Existing inputs require their exact original hash');
  need(input.restorer.includes("need(digest(path) == pin, 'Pinned file digest')"), 'Concrete rejecting digest guard');
  need(input.restorer.includes("raise RuntimeError('Restoration incomplete; retained receipts identify the completed boundary') from None"), 'Original exception text was suppressed');
  need(layout.status === 'EXACT_CANONICAL_RUNTIME_HARDLINKS' && layout.original_ready_sha256 === hash(input.currentReady).sha256, 'Actual runtime-layout receipt binds the new receipt');
  need(oldReady.status === 'READY_PINNED_TOOLS_ONLY' && newReady.status === 'READY_PINNED_TOOLS_ONLY', 'Both actual runtime-only reports passed their own checks');
  need(oldReady.lean_sha256 === newReady.lean_sha256 && oldReady.checker_sha256 === newReady.checker_sha256, 'Compiler and checker identities are unchanged');
  const differences = [];
  function walk(a, b, path) {
    if (JSON.stringify(a) === JSON.stringify(b)) return;
    if (a && b && typeof a === 'object' && typeof b === 'object') {
      need(Array.isArray(a) === Array.isArray(b), 'Equal structure at ' + path);
      need(JSON.stringify(Object.keys(a)) === JSON.stringify(Object.keys(b)), 'Equal fields at ' + path);
      for (const key of Object.keys(a)) walk(a[key], b[key], path ? path + '.' + key : key);
    } else differences.push({path, original: a, current: b});
  }
  walk(oldReady, newReady, '');
  need(differences.length === 2 && differences.every((d, i) => d.path === 'dynamic_link_evidence.' + i + '.output'), 'Only two ldd outputs differ');
  need(differences.every(d => d.original.replace(/0x[0-9a-f]+/g, '<address>') === d.current.replace(/0x[0-9a-f]+/g, '<address>')), 'Only recorded dynamic-library addresses differ');
  const names = new Set(directory.files.map(row => row.path));
  need(directory.files.length === 301, 'Complete original archive directory');
  need(names.has(req.destinations[1202].path.slice(1)), 'Immediate preceding ordered destination is present');
  need(!names.has(req.destinations[1204].path.slice(1)), 'Immediate following destination is absent');
  need(req.destinations[1201].content_key === req.destinations[1203].content_key, 'Old receipt payload was already required two rows earlier');
  need(failure.phase === 'EXACT_ACCEPTED_AND_COMPILED_BYTE_RESTORATION' && failure.metadata_freezer_invocations === 0 && failure.official_wrapper_invocations === 0 && failure.target_source_compilations === 0, 'Actual original stage counters show no proof dispatch');
  need(execution.status === 'PASS_SAVED_ORIGINAL_MISSING_MEMBER_BYTE_EXPORT_ONLY' && execution.saved_git_zip_reads === 1 && execution.necessary_central_directory_reads === 1 && execution.actions_artifact_downloads === 0 && execution.already_extracted_member_rereads === 0, 'One authorized saved-Git recovery only');
  return {schema:'p196-joint-runtime-receipt-collision-diagnosis-v1',
    status:'PASS_SOURCE_AND_ORIGINAL_DATA_COLLISION_DIAGNOSIS',
    checks:checks.length, check_labels:checks,
    evidence_type:'ORIGINAL_RAW_RECEIPTS_PLUS_DETERMINISTIC_SOURCE_CORRESPONDENCE',
    exception_message_observed:'Restoration incomplete; retained receipts identify the completed boundary',
    underlying_guard_identified_from_source:'Pinned file digest',
    colliding_destination:target, ordered_destination_index:index,
    original_protected_sha256:hash(input.originalReady).sha256,
    new_runtime_sha256:hash(input.currentReady).sha256,
    differing_fields:differences.map(d=>d.path),
    original_all_1556_requirements_unchanged:true,
    original_metadata_freezer_invocations:0, original_official_wrapper_invocations:0,
    original_target_source_compilations:0,
    current_review_proof_calls:0, current_review_archive_reads:0,
    prospective_repair:'Use a separate fresh runtime destination; restore the exact original receipt at its unchanged protected path',
    P196:'UNRESOLVED'};
}
