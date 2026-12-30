function currentDataChecks(input) {
  const rows = [];
  const add = (name, pass) => rows.push({name, pass: !!pass});
  const w = input.worker, y = input.workflow, t = input.template, s = input.specs;
  const contains = (...texts) => texts.every(x => w.includes(x));
  const occurrences = (body, text) => body.split(text).length - 1;
  add("Exactly two scopes", JSON.stringify(Object.keys(s)) === '["b3410-original","265-stale-source"]');
  add("Fixed combined ZIP bytes", Object.values(s).reduce((n, v) => n + v.artifact_bytes, 0) === 2216190);
  for (const [scope, expected] of Object.entries(input.expectedTuples)) {
    add(scope + " exact original tuple", expected.every(([key, value]) => s[scope][key] === value));
    for (const kind of ["runner", "workflow"]) {
      const original = input.originals[scope][kind];
      add(scope + " whole " + kind + " identity", original.whole_readback && Object.entries(s[scope][kind]).every(([key, value]) => original.pin[key] === value));
    }
  }
  add("Embedded exact specs", w.includes("SPECS = " + JSON.stringify(s, null, 2) + "\n"));
  add("Main push and attempt one", contains('BRANCH = "main"', 'os.environ.get("GITHUB_REF_NAME") == BRANCH', 'os.environ.get("GITHUB_EVENT_NAME") == "push"', 'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
  add("Two fixed matrix entries", y.includes('scope: ["b3410-original", "265-stale-source"]'));
  add("Only read permissions", y.includes("permissions:\n  contents: read\n  actions: read"));
  add("Exact activation trigger", y.includes("      - research/checkpoints/direct196-5c8c/existing-failures-data01/ACTIVATION.json"));
  add("Pinned upload action only", occurrences(y, "uses: ") === 1 && y.includes("uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
  add("No checkout or shell tracing", !y.includes("actions/checkout") && !y.includes("set -x"));
  add("Masked GitHub token confined to DATA step", y.includes("P196_DATA_TOKEN: ${{ github.token }}") && !y.includes("echo "));
  add("Fresh Root797 owner", contains('task.get("agentNumber") == 797', 'task.get("owner") == "bowen"'));
  add("Fresh active fence", contains('task.get("status") == "active"', 'type(task.get("fence")) is int', 'task["fence"] >= 1'));
  add("Task identity and live expiry", contains('task["taskId"] == ACTIVATION["approved_task_id"]', 'time.time_ns() // 1000000 < task["expiresAt"]'));
  add("Current peer and code hashes", contains('ACTIVATION["current_data_review"] == digest(REVIEW_SOURCE)', 'ACTIVATION["approved_controller"] == digest(WORKER_SOURCE)', 'ACTIVATION["approved_workflow"] == digest(WORKFLOW_SOURCE)'));
  add("No-admission activation", contains('ACTIVATION["component_admission"] is False', 'ACTIVATION["native_runs"] == 0', 'ACTIVATION["provider_runs"] == 0', 'ACTIVATION["git_writes"] == 0'));
  add("Exact three metadata routes", contains('require(path in allowed, "EXACT_METADATA_ENDPOINT")') && occurrences(w, 'get_api("/actions/') === 3);
  add("Token appears only in two API requests", occurrences(w, '"Authorization": "Bearer " + TOKEN') === 2);
  const storage = w.slice(w.indexOf("storage_request ="), w.indexOf("\n    with response:", w.indexOf("storage_request =")));
  add("Storage receives no authorization", !storage.includes("Authorization") && !storage.includes("TOKEN"));
  add("Exact storage origin and no URL credentials", contains('parsed.hostname.endswith(".blob.core.windows.net")', 'parsed.username is None and parsed.password is None', 'parsed.port in (None, 443)'));
  add("Retained no-redirect class", w.includes(input.noRedirect));
  add("No endpoint discovery", !w.includes("per_page=") && !w.includes("list_artifacts") && !w.includes("/actions/runs?"));
  add("One exact archive per matrix job", occurrences(w, "archive = archive_bytes(spec)") === 1 && contains("spec = SPECS[SCOPE]"));
  add("Exact original run, job, artifact", contains('run["head_sha"] == spec["head"]', 'run["run_attempt"] == spec["attempt"]', 'job["id"] == spec["job_id"]', 'job["run_id"] == spec["run_id"]', 'metadata["id"] == spec["artifact_id"]', 'metadata["digest"] == "sha256:" + spec["artifact_sha256"]'));
  add("Expired artifact rejected", contains('metadata["expired"] is False'));
  add("Exact ZIP length and hash", contains('len(raw) == spec["artifact_bytes"]', 'hashlib.sha256(raw).hexdigest() == spec["artifact_sha256"]'));
  add("Original ZIP saved before inspection", w.indexOf('exact_write("original.zip", archive)') < w.indexOf("members, member_rows, raw_total = read_zip"));
  add("No filesystem extraction", !/\.(extract|extractall)\s*\(/.test(w));
  add("Canonical unique paths", contains('normalized == str(path)', '".." not in path.parts', 'normalized not in seen', 'name == item.orig_filename'));
  add("Encrypted and special members rejected", contains("not (item.flag_bits & (1 | 64))", "stat.S_IFMT(mode) in (0, stat.S_IFREG)", "stat.S_IFMT(mode) in (0, stat.S_IFDIR)"));
  add("Stored or deflated compression only", contains("item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)"));
  add("Finite ZIP bounds", contains("MAX_ENTRIES = 32", "MAX_MEMBER = 8 * 1024 * 1024", "MAX_TOTAL = 16 * 1024 * 1024"));
  add("Full bounded member reads", contains('with archive.open(item, "r") as stream:', 'require(len(body) == item.file_size, "ZIP_MEMBER_SIZE")'));
  add("Exact fifteen/ten regular files", contains('len(members) == spec["regular_files"]') && s["b3410-original"].regular_files === 15 && s["265-stale-source"].regular_files === 10);
  add("Complete content-hashed inventory", contains('"crc32": format(item.CRC, "08x")', '"flag_bits": item.flag_bits, **digest(body)'));
  add("Original runner and workflow bound", contains('digest(runner) == spec["runner"] and digest(workflow) == spec["workflow"]'));
  add("Literal-only authenticated TARGETS", contains("targets = ast.literal_eval(literals[0])") && !/(^|[^.\w])(exec|eval|compile)\s*\(/m.test(w));
  add("No process invocation", !/(subprocess\.|os\.(system|execv|execve|popen|spawn)|Popen\s*\()/m.test(w));
  add("Exact receipt run and attempt", contains('github["GITHUB_SHA"] == spec["head"]', 'github["GITHUB_RUN_ATTEMPT"] == str(spec["attempt"])'));
  add("Empty original stages and admissions", contains('report["stages"] == []', 'report["accepted_modules"] == []', 'report["component_verified_prefix"] == []'));
  add("Null runtime flag preserved", contains('"runtime_inputs_unchanged" in report and report["runtime_inputs_unchanged"] is None'));
  add("Absent generated-object field remains absent", contains('report.get("generated_objects_preserved", []) == []') && !/report\[[^\n]+\]\s*=(?!=)/.test(w));
  add("No original generated object members", contains('not any(name.startswith("objects/") for name in members)'));
  add("Original counters and module unrun", contains('type(report.get(key)) is int and report[key] == 0', 'report["modules"][0]["status"] == "UNRUN"'));
  add("Original activation and bootstrap joins", contains('activation["approved_runner_sha256"] == spec["runner"]["sha256"]', 'activation["approved_workflow_sha256"] == spec["workflow"]["sha256"]', 'rows[0]["sha256"] == spec["runner"]["sha256"]'));
  add("Complete failure receipt retained", contains('isinstance(report.get("failure"), dict)', '("LEAN_VERIFICATION.public.json", receipt)'));
  for (const [name, body] of Object.entries(input.sanitizer)) {
    add("Exact reused sanitizer " + name, occurrences(w, body) === 1);
  }
  add("Strict JSON and token rejection", contains("object_pairs_hook=unique, parse_constant=reject_constant", 'TOKEN.encode("utf-8") not in public', 'TOKEN.encode("utf-8") not in manifest'));
  add("Only receipt, bootstrap, inventory in public stream", contains('documents = [("LEAN_VERIFICATION.public.json", receipt),\n                 ("BOOTSTRAP.public.json", bootstrap), ("INVENTORY.json", manifest)]'));
  add("Chunk and bundle hashes", contains('"index": index, "offset": offset, **digest(chunk)', 'base64.b64encode(chunk).decode("ascii")', '"bundle_id": bundle_id'));
  add("Complete wire bounded before emission", contains("sum(len(line) for line in lines) <= MAX_WIRE") && w.indexOf("lines, bundle_id = make_lines") < w.indexOf("    emit_lines(lines)"));
  add("Deadline-bounded nonblocking stdout", contains("os.set_blocking(1, False)", "select.select([], [1], [], min(1.0, remaining()))"));
  add("One cumulative 210-second alarm", contains("DEADLINE_NS = START_NS + 210 * 10**9") && y.includes("signal.setitimer(signal.ITIMER_REAL,210)"));
  add("Memory, CPU, file and descriptor caps", contains("resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2)", "resource.RLIMIT_CPU, (60, 60)", "resource.RLIMIT_FSIZE, (MAX_TOTAL, MAX_TOTAL)", "resource.RLIMIT_NOFILE, (64, 64)"));
  add("Five/four/one-minute outer bounds", y.includes("timeout-minutes: 5") && y.includes("timeout-minutes: 4") && y.includes("timeout-minutes: 1"));
  add("Pre-export duration scope explicit", contains('"current_data_pre_export_elapsed_ns"', "excludes manifest encoding, stdout emission, final status write, and artifact upload."));
  add("Original durations unknown", contains("no original duration inferred or charged by this DATA job.") && Object.values(t.original_whole_charges).every(v => v === null));
  add("Disabled template and fresh fields null", !t.enabled && [t.task,t.current_data_review,t.activation_id,t.approved_task_id].every(v => v === null));
  add("Template code pins", ["bytes","sha256","git_blob_sha1"].every(k => t.approved_controller[k] === input.workerPin[k] && t.approved_workflow[k] === input.workflowPin[k]));
  add("Bootstrap exact worker pin", y.includes("assert pin(source)==" + JSON.stringify(t.approved_controller)));
  add("Current review alias bound", y.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",262144)') && y.includes('activation["current_data_review"]==pin(review)'));
  add("Always preserve original ZIP and recovery files", y.includes("if: always()") && y.includes("compression-level: 0") && y.includes("retention-days: 90"));
  return {schema:"p196.fixed-failure-data-author-comparisons.v1",scope:"Current static source and exact byte joins; no Python, artifact/API, native, or historical suite execution.",rows,counts:{total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length}};
}
