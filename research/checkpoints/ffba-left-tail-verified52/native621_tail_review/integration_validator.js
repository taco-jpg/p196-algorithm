function reviewNative621Integration(input,H){
 const out=[],c=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const {plan,inventory,texts,catalog,core,closure,targets,manifest,providerContract,providerInput}=input;
 const dict=new Map(inventory.files.map(r=>[r.path,r]));
 const controlPrefix="ffba_pending_research/native621_prepared32/native621-k7-same-c-runtime-controls-20261223/";
 const providerPrefix="ffba_pending_research/native621_prepared32/original616-selected285-byte-provider-20261223/";
 c("inventory/unique-current-paths",dict.size===inventory.files.length);
 for(const row of manifest.files){
  const full=dict.get(controlPrefix+row.path);
  c("execution-manifest/exact-file/"+row.path,!!full&&full.sha256===row.sha256&&full.bytes===row.bytes);
  c("execution-manifest/canonical-relative/"+row.path,typeof row.path==="string"&&!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(x=>x===""||x==="."||x===".."));
 }
 c("execution-manifest/no-duplicate-paths",new Set(manifest.files.map(r=>r.path)).size===manifest.files.length);
 for(const row of providerInput.files){
  const full=dict.get(providerPrefix+row.path);
  c("provider-input-manifest/exact-file/"+row.path,!!full&&full.sha256===row.sha256&&full.bytes===row.bytes&&full.git_blob===row.git_blob);
 }
 c("provider-input-manifest/exact-26",providerInput.files.length===26&&new Set(providerInput.files.map(r=>r.path)).size===26);
 c("provider/unique-fixed-provider",plan.providers.length===1&&plan.providers[0].id==="original616");
 const p=plan.providers[0],r=p.receipt_expected;
 for(const [name,value] of Object.entries({schema:providerContract.receipt_schema,status:providerContract.required_status,copied_pairs:285,copied_source_files:285,copied_object_files:285,copied_runtime_archives:1,opened_archive_member_bodies:571,selected_pair_bytes:168614288,selected_bytes:729030866,ready_for_new_proof_gate:false,new_acceptance_claim:false,original616_gate_or_intake_reexecuted:false})){
  c("provider-receipt/"+name,r[name]===value);
 }
 c("provider-receipt/zero-counters-complete",JSON.stringify(p.zero_counters)===JSON.stringify(providerContract.forbidden_counters));
 c("provider-receipt/manifest-field",p.members_sha256_field===providerContract.manifest_hash_field&&p.members_file===providerContract.selected_members_file);
 c("provider-receipt/receipt-file",p.receipt_file===providerContract.receipt_file);
 c("provider-receipt/exact-current-core",r.core620_sha256===plan.authority.core_sha256);
 c("provider-receipt/exact-runtime",Object.entries(providerContract.runtime_archive).filter(([k])=>["relative","bytes","sha256","mode"].includes(k)).every(([k,v])=>p.runtime_archive[k]===v));
 c("provider/catalog-one-source",JSON.stringify(Object.keys(catalog.providers))===JSON.stringify(["original616"]));
 c("provider/catalog-scope",catalog.union_pairs===285&&catalog.selected_pairs===285&&catalog.excluded_superset_modules.length===0);
 const accepted=new Map(core.pairs.map(x=>[x.module,x]));
 let count=0,bytes=0;const locations={};
 for(const row of catalog.providers.original616){
  const a=accepted.get(row.module);
  c("provider/current-tuple/"+row.module,!!a&&["source_sha256","object_sha256","imports"].every(k=>JSON.stringify(a[k])===JSON.stringify(row[k])));
  locations[row.provenance]=(locations[row.provenance]||0)+1;
  for(const [kind,extension] of [["source",".lean"],["object",".olean"]]){
   const b=row[kind];count++;bytes+=b.bytes;
   c("provider/member-contract/"+row.module+"/"+kind,b.relative===row.module.replaceAll(".","/")+extension&&b.sha256===row[kind+"_sha256"]&&b.mode==="0444"&&Number.isSafeInteger(b.bytes)&&b.bytes>0&&b.bytes<=64*1024*1024&&b.full_archive_member===null&&b.archive_suffix===row.original_location+"/"+b.relative);
  }
 }
 c("provider/exact570-and-byte-total",count===570&&bytes===168614288,{count,bytes,locations});
 c("provider/runtime-separate-from-proof",p.runtime_archive.relative.endsWith(".zip")&&p.runtime_archive.bytes===560416578&&plan.runtime.transport.additional_downloads===0);
 c("provider/whole-artifact-pins",r.artifact_id===17921299720&&r.artifact_run_id===51973578663&&r.expected_zip_bytes===2028791234&&r.expected_zip_sha256===r.actual_zip_sha256&&r.actual_zip_sha256==="ea5e6bdaf76b35fe3c531484b72ef77555150101d8c04731c117fd69a86923ac");
 c("provider/input-manifest-pin",H.sha256(texts["provider_inputs/original616.json"])===p.input_manifest_sha256);
 c("plan/exact-source-byte-total",plan.targets.reduce((n,x)=>n+x.source_bytes,0)===417826);
 c("plan/root-intake-only",plan.acceptance.automatic_catalog_append===false&&plan.acceptance.root_original_intake_required===true&&plan.acceptance.accepted_compile_or_checker_targets.length===0&&plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false);
 const w=texts["workflow.yml.txt"],s=texts["validate_static.py"],h=texts["run_new_targets.py"],rt=texts["restore_runtime36.py"],b=texts["trusted_build.py"];
 const features={
 "workflow/exact-reserved-branch":w.includes("      - "+plan.activation_branch+"\n")&&w.includes("github.ref == 'refs/heads/"+plan.activation_branch+"'")&&!w.includes("workflow_dispatch:")&&!w.includes("schedule:"),
 "workflow/exact-sha-checkout":w.includes("ref: \$"+"{{ github.sha }}")&&w.includes("persist-credentials: false")&&w.includes("fetch-depth: 1"),
 "workflow/read-permissions":w.includes("permissions:\n  contents: read\n  actions: read"),
 "workflow/single-attempt-guard":w.includes("github.run_attempt == 1")&&w.includes("cancel-in-progress: false"),
 "workflow/exact-committed-actions":w.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),
 "workflow/two-complete-sparse-packets":w.includes("research/checkpoints/ffba-left-tail-verified52/native621-k7-same-c-runtime-controls-20261223\n            research/checkpoints/ffba-left-tail-verified52/original616-selected285-byte-provider-20261223"),
 "workflow/manifest-pin":w.includes("--manifest-sha "+H.sha256(texts["controls_manifest.json"])),
 "workflow/always-retention":w.includes("if: always()")&&w.includes("include-hidden-files: true")&&w.includes("retention-days: 90")&&w.includes("compression-level: 0"),
 "workflow/exact-work-roots":Object.values(plan.paths).filter(v=>typeof v==="string"&&v.startsWith("p196_")).every(v=>w.includes(v))&&Object.values(plan.paths.provider_work_children).every(v=>w.includes(v)),
 "workflow/runtime-manifest-receipt-retained":w.includes(plan.runtime.manifest)&&w.includes(plan.runtime.install_receipt),
 "workflow/step-budget":w.includes("timeout-minutes: 120")&&w.includes("timeout-minutes: 45")&&[...w.matchAll(/        timeout-minutes: (\d+)/g)].reduce((n,m)=>n+Number(m[1]),0)===110,
 "workflow/token-only-provider-step":(w.match(/P196_GITHUB_TOKEN:/g)||[]).length===1&&(w.match(/copy_original616_selected285.py/g)||[]).length===1,
 "static/AST-without-project-import":s.includes('ast.parse((base / name).read_text(encoding="utf-8"), filename=name)')&&!s.includes("importlib")&&!s.includes("subprocess")&&!s.includes("exec("),
 "static/resource-before-provider":w.indexOf('validate_static.py')<w.indexOf('copy_original616_selected285.py'),
 "static/cgroup-and-memory-guards":s.includes('memory["mem_available"] >= resources["pre_install_memory_available_bytes"]')&&s.includes('memory["cgroup"]["remaining"] >= resources["pre_install_memory_available_bytes"]'),
 "static/tmpfs-and-disk-guards":s.includes('resources["pre_install_tmpfs_free_bytes"]')&&s.includes('resources["pre_install_disk_free_bytes"]'),
 "static/fresh-runtime-and-evidence":s.includes('not os.path.lexists(plan["runtime"][name])')&&s.includes('not output.exists() and output.parent.is_dir()'),
 "harness/pinned-plan-core":h.includes('PLAN_SHA = "'+H.sha256(texts["target_plan.json"])+'"')&&h.includes('CORE_SHA = "'+plan.authority.core_sha256+'"'),
 "harness/pairwise-disjoint-roots":h.includes('a != b and a not in b.parents and b not in a.parents')&&h.includes('not work.exists() and work.parent.is_dir()'),
 "harness/read-only-inputs":h.includes('stat.S_ISREG(mode) and not (mode & 0o222)')&&h.includes('target.chmod(0o444)'),
 "harness/no-targets-at-import":h.includes('sys.argv = [str(helper_path)]')&&h.includes('spec.loader.exec_module(builder)')&&h.includes('sys.argv = saved_argv'),
 "harness/explicit-builder-context":["ROOT","RUNTIME","LEAN","CHECKER","ENV"].every(k=>h.includes("builder."+k+" =")),
 "harness/clean-tool-environment":h.includes('builder.ENV.pop("P196_GITHUB_TOKEN", None)')&&h.includes('builder.ENV.pop("GITHUB_TOKEN", None)')&&h.includes('LEAN_NUM_THREADS="1"'),
 "harness/single-build-loop":(h.match(/builder\.build\(/g)||[]).length===1&&h.includes('len(report["completed_targets"]) == index'),
 "harness/fresh-each-original":h.includes('not os.path.lexists(source.with_suffix(".olean"))')&&h.includes('target["module"].replace(".", "_")).exists()'),
 "harness/unchanged-success-verifier":input.functionComparison.harness.find(x=>x.name==="verify_success").literal,
 "harness/exact-audits":h.includes('len(rows) == len(expected)')&&h.includes('sorted(n for n, _ in rows) == sorted(expected)')&&h.includes('all(set(a) <= ALLOWED for _, a in rows)'),
 "harness/accepted-never-target":h.includes('target["module"] not in authority and target["module"] not in prior')&&h.includes('reachable == emitted'),
 "harness/provider-pre-and-post":h.includes('report["provider_evidence_before"] = evidence')&&h.includes('after == report["provider_evidence_before"]'),
 "harness/every-target-input-check":h.includes('Bound inputs changed before a new target')&&h.includes('A bound input changed during the original target'),
 "harness/predecessor-readonly-hashes":h.includes('inspect_completed(root, report["completed_targets"])')&&h.includes('stat.S_IMODE(path.stat().st_mode) == 0o444'),
 "harness/failure-prefix-retention":h.includes('except BaseException as error:')&&h.includes('FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED')&&h.includes('FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED'),
 "harness/full-result-console":h.includes('"completed_targets": report["completed_targets"]')&&h.includes('"active_target": report.get("active_target")')&&h.includes('"original_result_sha256": sha(output)'),
 "harness/unattempted-object-guard":h.includes('plan["targets"][report["builder_call_attempts"]:]')&&h.includes('An unattempted target object exists'),
 "runtime/no-second-download":!rt.includes('download_artifact(')&&rt.includes('"download_attempts": 0')&&rt.includes('ORIGINAL616_PROVIDER_SAVED_RUNTIME_ZIP'),
 "runtime/same-provider-receipt":rt.includes('copy_receipt["new_job"] == rec["new_job"]')&&rt.includes('provider_receipt_sha256')&&rt.includes('sha(copy_receipt_path) == rec["provider_receipt_sha256"]'),
 "runtime/exact-installer-only":rt.includes('command = [sys.executable, "-I", str(installer), "--runtime-zip", str(archive)]')&&(rt.match(/subprocess\.run\(/g)||[]).length===1,
 "runtime/unchanged-installer-manifest":rt.includes('MANIFEST_SHA = "'+plan.runtime.manifest_sha256+'"')&&rt.includes('installed["manifest_entry_count"] == 5116')&&rt.includes('installed["installed_entry_count"] == 5118'),
 "runtime/retained-failure-state":rt.includes('FAILED_RUNTIME_RESTORATION_EVIDENCE_RETAINED')&&rt.includes('finally:\n        write(receipt, rec)'),
 "builder/literal-standard-cap":b.includes('resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))')&&b.includes('resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))')&&b.includes('preexec_fn=limits, timeout=1200')&&b.includes("'-j1'"),
 "builder/no-auto-target-import":b.includes('for module in sys.argv[1:]:\n    build(module)'),
 "scope/only-prepared32":!plan.targets.some(x=>x.source_sha256==="b8479090b9adda5017fce1e66aff4eec8a505fcc80bdedbf8463d4c400330af3")
 };
 for(const [id,pass] of Object.entries(features))c(id,pass);
 return{schema:"native621-tail-independent-integration-checks/v1",total:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out,status:out.every(x=>x.pass)?"PASS_STATIC_DATA_AND_CODE_PROPERTIES":"REVIEW_FAILURE"};
}
