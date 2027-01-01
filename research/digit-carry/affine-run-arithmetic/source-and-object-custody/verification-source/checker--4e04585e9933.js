/* Static affine17 custody joins only. No Lean, object, archive, endpoint, or ref operation. */
function checkAffineCustody(data, evidence, textPin) {
  const checks = [];
  const ok = (name, condition) => checks.push({name, pass: Boolean(condition)});
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const modules = data.modules, byCurrent = Object.fromEntries(modules.map(r => [r.current_module,r]));
  const byLegacy = Object.fromEntries(modules.map(r => [r.legacy_module,r]));
  ok("exact seventeen modules", modules.length === 17);
  ok("distinct current modules", Object.keys(byCurrent).length === 17);
  ok("distinct legacy modules", Object.keys(byLegacy).length === 17);
  const remap = name => byCurrent[name]?.legacy_module ?? name;
  for (const row of modules) {
    const label = row.current_module;
    const raw = evidence.current_sources[label];
    ok(label+" current complete source", same(textPin(raw), row.current_source));
    const legacy = raw.replace(/^import\s+([A-Za-z0-9_.]+)\s*$/gm, (all,name) => all.replace(name,remap(name)));
    ok(label+" legacy complete identity", same(textPin(legacy), row.legacy_source));
    ok(label+" original full55 source SHA", evidence.full55_sources[row.legacy_module] === row.legacy_source.sha256);
    ok(label+" original full55 source Git", evidence.full55_source_git["lean/"+row.legacy_module.replaceAll(".","/")+".lean"] === row.legacy_source.git_blob);
    ok(label+" original full55 accepted key", evidence.full55_keys[row.legacy_module] === row.original_full55_kernel_key);
    ok(label+" source selected", evidence.full55_selected.includes(row.legacy_module));
    const imports = [...legacy.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
    ok(label+" exact imports", same(imports,row.imports));
    ok(label+" nonimport body unchanged", raw.split("\n").filter(x=>!/^import /.test(x)).join("\n") === legacy.split("\n").filter(x=>!/^import /.test(x)).join("\n"));
    ok(label+" no raw carrier invented", row.saved_raw_or_compressed_git_carrier === null);
    const original = evidence.original314[row.legacy_module];
    if (row.original_native_object_binding) {
      ok(label+" literal native row", same(original,row.original_native_object_binding));
      ok(label+" original source SHA", original.source_sha256 === row.legacy_source.sha256);
      ok(label+" original kernel key", original.original_stored_kernel_key === row.original_full55_kernel_key);
      ok(label+" original imports", same(original.imports,row.imports));
      ok(label+" original object path", original.object === "lib/"+row.legacy_module.replaceAll(".","/")+".olean");
      ok(label+" source path", original.source === "sources/"+row.legacy_module.replaceAll(".","/")+".lean");
      ok(label+" exact original report", original.original_proof_report_sha256 === data.original_history_archive.report_sha256);
      ok(label+" no new compile/replay", original.new_compilation === false && original.new_replay === false);
      ok(label+" exact archive member", row.named_archive_route.object_member === "lean/"+row.legacy_module.replaceAll(".","/")+".olean");
    } else {
      ok(label+" original314 does not contain object", original === undefined);
      ok(label+" no invented named route", row.named_archive_route === null);
    }
    ok(label+" absent selected124", !evidence.selected124[row.legacy_module]);
    ok(label+" absent custody124", !evidence.custody124[row.legacy_module]);
  }
  const seen = new Set();
  function visit(name) { if (seen.has(name) || !byLegacy[name]) return; seen.add(name); byLegacy[name].imports.forEach(visit); }
  visit("P196.PaperPermutationReturns.Cycles");
  ok("all seventeen are actually required", seen.size === 17);
  const external = [...new Set(modules.flatMap(r=>r.imports).filter(n=>!byLegacy[n]))].sort();
  ok("exact outside imports", same(external,["P196.Foundations.LychrelDigitSums","Std"]));
  ok("nine original object bindings", modules.filter(r=>r.original_native_object_binding).length === 9);
  ok("eight unresolved object identities", modules.filter(r=>!r.original_native_object_binding).length === 8);
  ok("Foundation source identity", data.foundation_reuse.original_ledger.source_sha256 === data.foundation_reuse.source.sha256);
  ok("Foundation object identity", data.foundation_reuse.original_ledger.object_sha256 === data.foundation_reuse.object.sha256);
  ok("full55 phase statuses", ["build","kernel_replay","axioms","rules"].every(k=>evidence.full55_phases[k].status==="passed"));
  ok("full55 reused keys only", evidence.full55_phases.kernel_replay.requested_replay_count === 0);
  ok("full55 no reported error", evidence.full55_errors.length === 0);
  const allowed = new Set(["propext","Classical.choice","Quot.sound"]);
  for(const project of data.historical_full55.named_project_audits) {
    ok(project.project+" every requested name observed", project.requested.every(n=>Object.hasOwn(project.observed_axioms,n)));
    ok(project.project+" original allowed named axioms", Object.values(project.observed_axioms).every(xs=>xs.every(x=>allowed.has(x))));
  }
  ok("consumer unchanged", data.task_scope.consumer_source==="52d73347a7e71e084930cd0c9b68d076ff50a62f" && data.task_scope.consumer_api==="404997012aa52804d56d997695e303fce3bcb695");
  ok("no prohibited activity", ["new_source_or_provider_compilations","kernel_replays","original_endpoint_requests","archive_acquisitions","binary_acquisitions","ref_actions"].every(k=>data.task_scope[k]===0));
  return {comparison_count:checks.length,failed:checks.filter(x=>!x.pass),checks};
}
