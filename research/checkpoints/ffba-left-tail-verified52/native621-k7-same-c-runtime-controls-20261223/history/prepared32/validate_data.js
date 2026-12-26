function validateNative621(input) {
  const {files, providerFiles, baseline, actualWorkflows, H} = input;
  const checks = [];
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  function check(id, ok) {
    checks.push({id, pass: !!ok});
    if (!ok) throw new Error("Validation failed: " + id);
  }
  const parse = p => JSON.parse(files[p]);
  const plan = parse("target_plan.json"), core = parse("core620.json");
  const closure = parse("accepted285_closure.json"), catalog = parse("provider_catalog.json");
  const scope = parse("scope_and_failure_retention.json");
  const oldPlan = JSON.parse(baseline["target_plan.json"]);
  const authority = new Map(core.pairs.map((r,i) => [r.module,{...r,ordinal:i+1}]));
  check("core-count",core.accepted_count===620&&core.pairs.length===620&&authority.size===620);
  check("current-core-hash",H.sha256(files["core620.json"])===plan.authority.core_sha256);
  check("current-core-git",H.gitBlobOfText(files["core620.json"],H.utf8)===plan.authority.core_git_blob);
  check("current-acceptance-hash",H.sha256(files[plan.authority.current_native_acceptance_file])===plan.authority.current_native_acceptance_sha256);
  check("accepted-baseline615-prefix",equal(core.pairs.slice(0,615),JSON.parse(baseline["core615.json"]).pairs));
  check("target-count",plan.targets.length===scope.new_targets&&scope.new_targets===32);
  check("audit-count",plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===scope.expected_audits&&scope.expected_audits===119);
  check("source-byte-total",plan.targets.reduce((n,t)=>n+t.source_bytes,0)===scope.new_source_bytes&&scope.new_source_bytes===417826);
  check("exact285-count",closure.pairs.length===285&&plan.authority.accepted_pairs===285);
  check("closure-hash",H.sha256(files["accepted285_closure.json"])===plan.authority.closure_sha256);
  check("closure-git",H.gitBlobOfText(files["accepted285_closure.json"],H.utf8)===plan.authority.closure_git_blob);
  const selected = new Map(), emitted = new Set();
  for (const row of closure.pairs) {
    const a = authority.get(row.module);
    check("accepted-known:"+row.module,!!a&&!selected.has(row.module));
    for (const k of ["imports","source_sha256","object_sha256"])
      check("accepted-"+k+":"+row.module,equal(row[k],a[k]));
    check("accepted-order:"+row.module,row.imports.filter(x=>x.startsWith("P196.")).every(x=>emitted.has(x)));
    selected.set(row.module,row); emitted.add(row.module);
  }
  function audits(text) {
    const ns=[],out=[];
    for(const line of text.split("\n")) {
      let m=line.match(/^namespace\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$/);
      if(m){ns.push(m[1]);continue;}
      if(/^end(?:\s+[A-Za-z_][A-Za-z_0-9.]*)?\s*$/.test(line)){ns.pop();continue;}
      m=line.match(/^#print axioms ([A-Za-z_][A-Za-z_0-9.]*)\s*$/);
      if(m)out.push(m[1].startsWith("UniformCapLeftTailDynamics.")?m[1]:[...ns,m[1]].join("."));
    }
    return out;
  }
  const targetMap = new Map(), prior = new Set();
  for(const t of plan.targets) {
    const text=files[t.source_file], id=t.module, peer=files[t.source_review.path];
    check("target-unique-new:"+id,!authority.has(id)&&!targetMap.has(id));
    check("target-full-text:"+id,typeof text==="string"&&H.utf8(text).length===t.source_bytes);
    check("target-sha:"+id,H.sha256(text)===t.source_sha256);
    check("target-git:"+id,H.gitBlobOfText(text,H.utf8)===t.source_git_blob);
    const imports=[...text.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(x=>x[1]);
    check("target-imports:"+id,equal(imports,t.direct_imports));
    check("target-order:"+id,imports.filter(x=>x.startsWith("P196.")).every(x=>selected.has(x)||prior.has(x)));
    check("target-audits:"+id,equal(audits(text),t.expected_audits));
    check("target-option:"+id,text.includes("set_option autoImplicit false")&&text.includes("set_option maxHeartbeats 4000000"));
    check("target-peer-text:"+id,typeof peer==="string"&&H.utf8(peer).length===t.source_review.bytes);
    check("target-peer-sha:"+id,H.sha256(peer)===t.source_review.sha256);
    check("target-peer-git:"+id,H.gitBlobOfText(peer,H.utf8)===t.source_review.git_blob);
    check("target-peer-current-source:"+id,peer.includes(t.source_sha256));
    prior.add(id); targetMap.set(id,t);
  }
  const reachedAccepted=new Set(), reachedTargets=new Set();
  function visit(module) {
    if(!module.startsWith("P196."))return;
    if(authority.has(module)) {
      if(reachedAccepted.has(module))return;
      reachedAccepted.add(module);authority.get(module).imports.forEach(visit);return;
    }
    check("reachable-target:"+module,targetMap.has(module));
    if(reachedTargets.has(module))return;
    reachedTargets.add(module);targetMap.get(module).direct_imports.forEach(visit);
  }
  visit(plan.targets[plan.targets.length-1].module);
  check("exact-reachable-accepted",equal([...reachedAccepted].sort(),[...selected.keys()].sort()));
  check("exact-reachable-targets",equal([...reachedTargets].sort(),[...targetMap.keys()].sort()));
  check("one-provider",plan.providers.length===1&&plan.providers[0].id==="original616");
  check("catalog-hash",H.sha256(files["provider_catalog.json"])===plan.provider_catalog.sha256);
  check("catalog-285-only",catalog.union_pairs===285&&catalog.selected_pairs===285&&catalog.excluded_superset_modules.length===0);
  const provider=plan.providers[0],rows=catalog.providers.original616;
  check("catalog-order",equal(rows.map(r=>r.module),closure.pairs.map(r=>r.module)));
  let pairBytes=0;
  for(const row of rows) {
    const a=authority.get(row.module);
    check("provider-ordinal:"+row.module,row.ordinal===a.ordinal);
    for(const key of ["imports","source_sha256","object_sha256"])
      check("provider-"+key+":"+row.module,equal(row[key],a[key]));
    for(const [kind,ext] of [["source",".lean"],["object",".olean"]]) {
      const pin=row[kind];
      check("provider-relative:"+row.module+":"+kind,pin.relative===row.module.replaceAll(".","/")+ext);
      check("provider-member-suffix:"+row.module+":"+kind,pin.archive_suffix.endsWith("/lean/"+pin.relative)&&pin.full_archive_member===null);
      check("provider-digest:"+row.module+":"+kind,pin.sha256===a[kind+"_sha256"]);
      check("provider-size-mode:"+row.module+":"+kind,Number.isInteger(pin.bytes)&&pin.bytes>0&&pin.bytes<=64*1024*1024&&pin.mode==="0444");
      pairBytes+=pin.bytes;
    }
  }
  check("pair-bytes",pairBytes===168614288&&provider.bytes===pairBytes&&plan.provider_catalog.selected_bytes===pairBytes);
  const spec=JSON.parse(providerFiles["copy616_spec.json"]), contract=JSON.parse(providerFiles["receipt_contract.json"]);
  check("provider-script-sha",H.sha256(providerFiles[provider.script])===provider.script_sha256);
  check("provider-original-selection",equal(rows,JSON.parse(providerFiles["selected285_pairs.json"])));
  check("provider-core-literal",providerFiles["core620.json"]===files["core620.json"]);
  check("provider-runtime-literal",equal(provider.runtime_archive,spec.auxiliary_runtime_archive));
  check("provider-runtime-fixed",provider.runtime_archive.bytes===560416578&&provider.runtime_archive.sha256===plan.runtime.zip_sha256&&provider.runtime_archive.mode==="0444");
  check("provider-archive-fixed",provider.receipt_expected.artifact_id===17921299720&&provider.receipt_expected.expected_zip_bytes===2028791234&&provider.receipt_expected.actual_zip_sha256===spec.artifact.sha256);
  check("provider-receipt-status",provider.receipt_expected.schema===contract.receipt_schema&&provider.receipt_expected.status===contract.required_status);
  for(const key of ["copied_pairs","copied_source_files","copied_object_files","copied_runtime_archives","opened_archive_member_bodies","selected_pair_bytes","selected_bytes"])
    check("provider-receipt-"+key,provider.receipt_expected[key]===contract[key]);
  check("provider-zero-counters",equal(provider.zero_counters,contract.forbidden_counters));
  check("provider-ready-not-promotion",provider.receipt_expected.ready_for_new_proof_gate===false&&provider.receipt_expected.new_acceptance_claim===false);
  const inputManifest=parse(provider.input_manifest_file);
  check("provider-input-manifest-hash",H.sha256(files[provider.input_manifest_file])===provider.input_manifest_sha256);
  check("provider-input-exact-path-set",equal(inputManifest.files.map(x=>x.path).sort(),Object.keys(providerFiles).sort()));
  for(const row of inputManifest.files) {
    check("provider-file-bytes:"+row.path,H.utf8(providerFiles[row.path]).length===row.bytes);
    check("provider-file-sha:"+row.path,H.sha256(providerFiles[row.path])===row.sha256);
    check("provider-file-git:"+row.path,H.gitBlobOfText(providerFiles[row.path],H.utf8)===row.git_blob);
  }
  const providerPeer=files[provider.peer.path];
  check("provider-full-peer-hash",H.sha256(providerPeer)===provider.peer.sha256);
  check("provider-full-peer-git",H.gitBlobOfText(providerPeer,H.utf8)===provider.peer.git_blob);
  check("provider-peer-current-script",providerPeer.includes(provider.script_sha256));
  check("provider-no-python-action",JSON.parse(providerPeer).execution.python_parse_or_import_calls===0);
  check("resources-literal",equal(plan.resources,oldPlan.resources));
  for(const p of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","integrity_helpers.js","action_pins.json"])
    check("literal-inherited-file:"+p,files[p]===baseline[p]);
  check("builder-hash",H.sha256(files["trusted_build.py"])===plan.builder.sha256);
  check("installer-hash",H.sha256(files["install_runtime36.py"])===plan.runtime.installer_sha256);
  for(const key of ["root","lean","checker","lean_sysroot","manifest","install_receipt","lean_sha256","checker_sha256","manifest_sha256","installer_sha256","artifact_id","zip_sha256","zip_bytes","regular_file_bytes"])
    check("runtime-unchanged:"+key,equal(plan.runtime[key],oldPlan.runtime[key]));
  function functions(text) {
    const ms=[...text.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out={};
    for(let i=0;i<ms.length;i++) {
      const end=i+1<ms.length?ms[i+1].index:text.indexOf("\nif __name__",ms[i].index);
      out[ms[i][1]]=text.slice(ms[i].index,end<0?text.length:end);
    }
    return out;
  }
  const oldFns=functions(baseline["run_five_targets.py"]),newFns=functions(files["run_new_targets.py"]);
  const literal=["require","sha","canonical","read_json","write","copy_new","inspect_pairs","memory_available","tools_unchanged","original_receipt","verify_success","inspect_sources","inspect_completed"];
  for(const name of literal)check("literal-verifier-function:"+name,oldFns[name]===newFns[name]);
  check("harness-function-set",equal(Object.keys(oldFns),Object.keys(newFns)));
  const harness=files["run_new_targets.py"], runtime=files["restore_runtime36.py"];
  check("plan-bound-in-harness",harness.includes('PLAN_SHA = "'+H.sha256(files["target_plan.json"])+'"'));
  check("plan-bound-in-runtime",runtime.includes('PLAN_SHA = "'+H.sha256(files["target_plan.json"])+'"'));
  check("core-bound-in-harness",harness.includes('CORE_SHA = "'+plan.authority.core_sha256+'"'));
  for(const fragment of [
    'builder.build(target["module"])','sys.argv = [str(helper_path)]',
    'builder.ROOT = root','builder.RUNTIME = Path(plan["runtime"]["root"])',
    'builder.LEAN = Path(plan["runtime"]["lean"])',
    'builder.CHECKER = Path(plan["runtime"]["checker"])',
    'builder.ENV.pop("P196_GITHUB_TOKEN", None)','builder.ENV.pop("GITHUB_TOKEN", None)',
    'require(len(report["completed_targets"]) == index,',
    'not os.path.lexists(source.with_suffix(".olean"))',
    'active["original_builder_receipt"] = location',
    'active["original_builder_result"] = original',
    '"completed_targets": report["completed_targets"]',
    '"active_target": report.get("active_target")',
    '"original_result_sha256": sha(output)',
    'all285_provider_pairs_runtime_zip_and_receipts_unchanged',
    'all285_and32_sources_tools_and_verified_prefix_unchanged'
  ])check("harness-required:"+fragment,harness.includes(fragment));
  check("single-builder-call-site",(harness.match(/builder\.build\(/g)||[]).length===1);
  check("completed616-export-only-removed",!harness.includes("source_exports = []")&&baseline["run_five_targets.py"].includes("source_exports = []"));
  check("runtime-no-additional-download",!runtime.includes("helper.download_artifact(")&&runtime.includes('"download_attempts": 0'));
  check("runtime-exact-provider-transport",runtime.includes("ORIGINAL616_PROVIDER_SAVED_RUNTIME_ZIP")&&runtime.includes('copy_receipt["new_job"] == rec["new_job"]'));
  check("runtime-readonly-zip",runtime.includes("stat.S_IMODE(archive.stat().st_mode) == 0o444"));
  check("runtime-receipt-post-bound",runtime.includes('sha(copy_receipt_path) == rec["provider_receipt_sha256"]'));
  const oldRuntimeFns=functions(baseline["restore_runtime36.py"]),newRuntimeFns=functions(runtime);
  for(const name of ["require","sha","canonical","safe_error","write"])
    check("literal-runtime-function:"+name,oldRuntimeFns[name]===newRuntimeFns[name]);
  const start='        rec["installer_python_attempts"] = 1\n',end='        require(sha(archive) == ZIP_SHA, "Copied runtime ZIP changed")\n';
  const chunk=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b)+b.length);
  check("installer-invocation-and-verifier-literal",chunk(runtime,start,end)===chunk(baseline["restore_runtime36.py"],start,end));
  const delta=parse("control_delta.json");
  for(const change of delta.changed_files) {
    let forward=files[change.before_path],inverse=files[change.after_path];
    check("delta-old-hash:"+change.after_path,H.sha256(forward)===change.before_sha256);
    check("delta-new-hash:"+change.after_path,H.sha256(inverse)===change.after_sha256);
    for(const e of change.edits) {
      check("delta-forward-count:"+change.after_path+":"+e.label,forward.split(e.before).length-1===e.occurrences);
      forward=forward.split(e.before).join(e.after);
    }
    for(const e of [...change.edits].reverse()) {
      check("delta-inverse-count:"+change.after_path+":"+e.label,inverse.split(e.after).length-1===e.occurrences);
      inverse=inverse.split(e.after).join(e.before);
    }
    check("whole-forward:"+change.after_path,forward===files[change.after_path]);
    check("whole-inverse:"+change.after_path,inverse===files[change.before_path]);
  }
  for(const item of delta.unchanged_files)
    check("unchanged-current-file:"+item.path,files[item.path]===baseline[item.path]&&H.sha256(files[item.path])===item.sha256);
  const manifest=parse("controls_manifest.json");
  check("execution-manifest-status",manifest.status==="INACTIVE");
  for(const item of manifest.files) {
    check("execution-bytes:"+item.path,H.utf8(files[item.path]).length===item.bytes);
    check("execution-sha:"+item.path,H.sha256(files[item.path])===item.sha256);
  }
  check("python-ast-list",equal(manifest.python_asts,["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));
  check("python-static-only-status",parse("static_syntax_validation.json").python_executions===0);
  const workflow=files["workflow.yml.txt"];
  check("workflow-manifest-sha",workflow.includes("--manifest-sha "+H.sha256(files["controls_manifest.json"])));
  for(const fragment of [
    "actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
    "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02",
    "persist-credentials: false","fetch-depth: 1","contents: read","actions: read",
    "github.run_attempt == 1","cancel-in-progress: false","if: always()",
    "timeout-minutes: 120","timeout-minutes: 45","compression-level: 0",
    "retention-days: 90","include-hidden-files: true",
    plan.activation_branch,plan.paths.new_target_work_child,
    plan.paths.provider_work_children.original616,plan.paths.runtime_work_child,
    "original616-selected285-byte-provider-20261223",
    "native621-k7-same-c-runtime-controls-20261223"
  ])check("workflow-required:"+fragment,workflow.includes(fragment));
  check("one-provider-workflow-call",(workflow.match(/python3 -I "\$packet\/copy_original616_selected285\.py"/g)||[]).length===1);
  check("one-runtime-workflow-call",(workflow.match(/python3 -I "\$packet\/restore_runtime36\.py"/g)||[]).length===1);
  check("one-native-workflow-call",(workflow.match(/python3 -I "\$packet\/run_new_targets\.py"/g)||[]).length===1);
  check("no-other-old-provider-workflow-call",!workflow.includes("copy_original38_232.py")&&!workflow.includes("copy_original50.py")&&!workflow.includes("copy_original609_pair.py"));
  const inventory=parse("inherited_workflow_inventory.json");
  check("inherited58-count",inventory.count===58&&inventory.rows.length===58);
  check("actual58-inventory",equal(inventory.rows,actualWorkflows));
  const oldInventory=JSON.parse(baseline["inherited_workflow_inventory.json"]);
  for(const row of oldInventory.rows)
    check("old-workflow-literal:"+row.path,inventory.rows.some(r=>equal(r,row)));
  check("successful616-workflow-bound",inventory.rows.some(r=>r.path===".github/workflows/ffba-k7-five-native616.yml"&&r.git_blob===H.gitBlobOfText(baseline["workflow.yml.txt"],H.utf8)));
  const attachment=parse("provider_sibling_attachment.json");
  check("sibling26-count",attachment.files.length===26);
  for(const row of attachment.files) {
    check("sibling-path:"+row.relative_path,row.current_path===attachment.prefix+"/"+row.relative_path);
    check("sibling-sha:"+row.relative_path,H.sha256(providerFiles[row.relative_path])===row.sha256);
    check("sibling-git:"+row.relative_path,H.gitBlobOfText(providerFiles[row.relative_path],H.utf8)===row.git_blob);
  }
  check("inactive-files-only",Object.keys(files).every(p=>!p.startsWith(".github/")));
  check("no-catalog-append",plan.acceptance.automatic_catalog_append===false&&plan.acceptance.root_original_intake_required===true);
  check("guard-unchanged-declaration",plan.resources.guards_changed===false);
  check("no-author-execution",parse("preparation_history.json").native_attempts===0&&parse("preparation_history.json").provider_attempts===0);
  return {schema:"p196-native621-data-validation/v1",status:"PASS_DATA_AND_STATIC_BINDINGS_ONLY",
    check_count:checks.length,checks,new_targets:scope.new_targets,expected_audits:scope.expected_audits,
    source_bytes:scope.new_source_bytes,selected_accepted_pairs:285,provider_pairs:285,
    pair_bytes:168614288,runtime_zip_bytes:560416578,current_authority:620,
    python_executions:0,compiler_calls:0,checker_calls:0,provider_calls:0,payload_calls:0,
    original_log_reads:0,ref_actions:0,syntax_validation:"Deferred to pinned CI ast.parse preflight before provider execution"};
}
