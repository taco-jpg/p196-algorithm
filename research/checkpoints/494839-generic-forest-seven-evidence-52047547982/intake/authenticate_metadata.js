function authenticateForest7OriginalMetadataV1(H, input) {
  const checks = [];
  function stable(x) {
    if (Array.isArray(x)) return "[" + x.map(stable).join(",") + "]";
    if (x && typeof x === "object") return "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + stable(x[k])).join(",") + "}";
    return JSON.stringify(x);
  }
  function check(name, condition, details) {
    checks.push({name, pass: !!condition, details});
    if (!condition) throw Error(name);
  }
  function same(a, b) { return stable(a) === stable(b); }
  const r = input.result.value, m = input.manifest.value, cfg = input.inputs.value;
  check("original final result bytes", same(H.pin(input.result.raw), input.result.pin));
  check("frozen manifest bytes", same(H.pin(input.manifest.raw), input.manifest.pin));
  check("exact active inputs bytes", same(H.pin(input.inputs.raw), input.inputs.pin));
  check("original success schema", r.schema === "p196-generic-forest-seven-source-verification-result-v1" &&
        r.status === "GENERIC_FOREST_SEVEN_OFFICIAL_VERIFICATION_PASS");
  check("exact original seven invocations", r.official_subjects === 7 && r.native_invocations === 7 && r.subjects.length === 7);
  check("exact activation", r.activation.commit === input.head && r.activation.parent === input.candidate &&
        r.activation.stage === cfg.source_stage_commit && r.activation.stage_tree === cfg.source_stage_tree &&
        r.activation.run_id === String(input.run_id) && r.activation.run_attempt === 1 &&
        r.activation.ready_only_inverse === true && r.activation.workflow_hash_only_inverse === true);
  check("no replay or promotion", r.old_source_compiles === 0 && r.old_proof_replays === 0 &&
        r.old_kernel_object_keys_recomputed === 0 && r.canonical_acceptance === false && r.ledger_changed === false);
  check("one-log no-artifact intake", input.original_log_requests === 1 && input.original_artifact_requests === 0 &&
        r.original_actions_artifact_downloads === 0 && input.artifact_only.length === 0);
  check("fixed original restoration", r.restored_original_count === 26 && r.restored_prior_official_success_count === 0 &&
        same(r.foundation.selected, m.foundation_bundle.selected) && r.foundation.selected.length === 23);
  check("foundation original qualification", r.foundation.old_source_compiles === 0 &&
        r.foundation.old_proof_replays === 0 && r.foundation.old_kernel_object_keys_recomputed === 0 &&
        r.foundation.old_acceptance_reclassified === false && r.foundation.original_actions_artifact_downloads === 0);
  const originals = m.foundation_bundle.selected.concat(m.original_objects).map(x => x.module);
  const subjects = m.subjects.map(x => x.module);
  check("disjoint exact import sets", originals.length === 26 && new Set(originals).size === 26 &&
        subjects.length === 7 && new Set(subjects).size === 7 && !subjects.some(x => originals.includes(x)));
  check("original shared root counts", r.shared_import_root.original_imports === 26 &&
        r.shared_import_root.new_subject_destinations === 7 && r.shared_import_root.links.length === 33 &&
        r.shared_import_root.old_source_compiles === 0 && r.shared_import_root.old_proof_replays === 0 &&
        r.shared_import_root.original_payloads_modified === 0);
  check("shared root original names", same(r.shared_import_root.links.filter(x => x.kind === "retained-original").map(x => x.module).sort(), originals.slice().sort()));
  check("shared root new names", same(r.shared_import_root.links.filter(x => x.kind !== "retained-original").map(x => x.module).sort(), subjects.slice().sort()));
  check("historical four authentication", r.authenticated_prior_official_originals.status === "EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED" &&
        r.authenticated_prior_official_originals.objects.length === 4 && r.reused_official_originals.objects.length === 0 &&
        r.reused_official_originals.selected_modules.length === 0);
  const forward = r.qualified_forward_original, expectedForward = m.original_objects.find(x => x.module === "P196.W20ScalarT240.ActualPrefixForward");
  check("qualified Forward remains separate", forward.original_status === "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY" &&
        forward.official_acceptance === false && forward.canonical_acceptance === false && forward.ledger_adoption === false &&
        forward.raw_decode_and_identity_verification === "EXACT_BEFORE_INSTALL" &&
        same(forward.basis_record, expectedForward) && same(forward.source, expectedForward.source) &&
        same(forward.object, expectedForward.object));
  check("official toolchain receipt", r.toolchain.asset_id === 250981932 && r.toolchain.bytes === 343842845 &&
        r.toolchain.observed_archive_sha256 === "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" &&
        r.toolchain.version === "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n" &&
        r.toolchain.version_process.returncode === 0 && r.toolchain.decompression.returncode === 0 &&
        r.toolchain.historical_research_dependencies_reauthenticated_as_compiled === false);
  check("toolchain version stdout pin", same(H.pin(r.toolchain.version), r.toolchain.version_process.stdout));
  check("all original subjects pass in exact order", same(r.subjects.map(x => x.module), subjects) &&
        same(r.successful_subjects, subjects.slice().sort()) && same(r.verified_original_cohort, subjects.slice().sort()));
  const done = new Set(), objects = [];
  for (let i = 0; i < r.subjects.length; i++) {
    const row = r.subjects[i], s = m.subjects[i], module = row.module, texts = input.texts[module];
    const source = input.sources[module], stdout = texts.stdout, stderr = texts.stderr, encoded = texts.original_object_envelope;
    check(module + " source bytes and status", same(H.pin(source.raw), s.source) && same(row.source, s.source) &&
          row.source_git_blob === s.source.git_blob && row.status === "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" &&
          row.prior_status === s.prior_status && row.prior_status === "NOT_INVOKED" && row.source_changed === false);
    const proc = row.execution, relative = module.replaceAll(".", "/") + ".lean";
    check(module + " bounded original process", proc.returncode === 0 && proc.termination === null &&
          proc.wall_limit_seconds === 1200 && proc.address_space_limit_bytes === 6442450944 &&
          proc.command.length === 5 && proc.command[1] === "-j1" && proc.command[2] === "-o" &&
          proc.command[4] === relative && Number.isFinite(proc.elapsed_seconds) &&
          proc.elapsed_seconds >= 0 && proc.elapsed_seconds <= 1200 && Number.isFinite(proc.peak_rss_kib));
    check(module + " stdout exact", same(H.pin(stdout.raw), stdout.pin) && same(stdout.pin, proc.stdout));
    check(module + " stderr exact", same(H.pin(stderr.raw), stderr.pin) && same(stderr.pin, proc.stderr));
    check(module + " envelope exact", same(H.pin(encoded.raw), encoded.pin));
    const e = JSON.parse(encoded.raw);
    check(module + " original envelope provenance", e.schema === "p196-cp114-original-official-object-v1" &&
          e.module === module && same(e.source, s.source) && same(e.execution, proc) &&
          same(e.original_object, row.object) && same(row.object, row.retained_original_object) &&
          e.encoding === "gzip+base64" && e.old_object_recompiled === false &&
          e.canonical_acceptance === false && e.inherited_research_distribution_qualification_preserved === true);
    check(module + " canonical bounded compressed encoding", typeof e.data === "string" &&
          e.data.length <= 8 * 1024 * 1024 && /^[A-Za-z0-9+/]*={0,2}$/.test(e.data) && e.data.length % 4 === 0);
    const compressed = H.decode(e.data), compressedPin = H.pinBytes(compressed);
    check(module + " exact original compressed bytes", H.encode(compressed) === e.data &&
          compressedPin.bytes === e.compressed_bytes && compressedPin.sha256 === e.compressed_sha256);
    const audits = [...stdout.raw.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gm)].map(x => ({
      declaration:x[1], axioms:x[2] === undefined ? [] : x[2].split(",").map(t => t.trim()).filter(Boolean)}));
    check(module + " complete original audit records", same(audits, row.axioms) && audits.length === s.axiom_commands.length);
    const namespace = module.replace(/^P196\./, "");
    for (let j = 0; j < audits.length; j++) {
      const command = s.axiom_commands[j], name = command.startsWith(namespace + ".") || command.startsWith("W20ScalarT240.") ? command : namespace + "." + command;
      check(module + " axiom declaration " + j, (audits[j].declaration === name || audits[j].declaration.endsWith("." + name)) &&
            audits[j].axioms.every(x => ["propext", "Classical.choice", "Quot.sound"].includes(x)));
    }
    const dependencies = m.imports[module].filter(x => subjects.includes(x));
    check(module + " original successful dependency order", dependencies.every(x => done.has(x)));
    done.add(module);
    objects.push({module, source:s.source, prior_status:row.prior_status, original_status:row.status,
      execution:proc, stdout:stdout.pin, stderr:stderr.pin, envelope:encoded.pin,
      compressed:compressedPin, raw_object:row.object, axioms:audits, expected_commands:s.axiom_commands,
      new_subject_dependencies:dependencies, raw_decode_and_identity_verification:"PENDING_REQUIRED_BEFORE_INSTALL",
      original_source_recompiled_by_intake:false, canonical_acceptance:false, ledger_adoption:false});
  }
  check("all23 source-bound axiom records", objects.reduce((n, x) => n + x.axioms.length, 0) === 23);
  return {schema:"p196-generic-forest-seven-original-metadata-authentication-v1",
    status:"SEVEN_ORIGINAL_PROCESSES_OUTPUTS_ENVELOPES_COMPRESSED_BYTES_AND_AXIOMS_MATCH_RAW_DECODE_PENDING",
    original_result:input.result.pin, inputs:input.inputs.pin, restoration:input.manifest.pin,
    run_id:input.run_id, job_id:input.job_id, run_attempt:1, head_sha:input.head,
    successful_originals:objects, counts:{passed:7,failed:0,blocked:0,invocations:7,printed_axioms:23,
      raw_object_bytes:objects.reduce((n,x)=>n+x.raw_object.bytes,0),compressed_bytes:objects.reduce((n,x)=>n+x.compressed.bytes,0)},
    original_toolchain:r.toolchain, original_foundation:r.foundation,
    original_shared_import_root:r.shared_import_root, qualified_forward_original:forward,
    original26_qualifications_preserved:true, original_log_requests:1, original_artifact_requests:0,
    raw_decode_and_identity_verification:"PENDING_HOST_OFFLINE_REQUIRED_BEFORE_INSTALL",
    raw_installations:0,new_native_invocations:0,old_proof_replays:0,canonical_acceptance:false,ledger_adoption:false,
    checks_total:checks.length,checks};
}