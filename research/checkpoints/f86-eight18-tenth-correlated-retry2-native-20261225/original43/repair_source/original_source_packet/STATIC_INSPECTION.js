function inspect(packet, hash) {
  const checks = [];
  const add = (name, pass, detail = null) => checks.push({name, passed: !!pass, detail});
  const src = packet["draft/OuterElevenTenEightFourNineEighteen.lean.txt"];
  const audit = packet["draft/ImportedAudit.lean.txt"];
  const types = JSON.parse(packet["PUBLIC_TYPES.json"]);
  const base = JSON.parse(packet["reference/accepted42.json"]);
  const current = JSON.parse(packet["ACCEPTED_INPUTS43.json"]);
  const graph = JSON.parse(packet["EXACT_SOURCE_CLOSURE.json"]);
  const out = JSON.parse(packet["reference/accepted49/OUTCOME.json"]);
  const run = JSON.parse(packet["reference/accepted49/run.json"]);
  const review = JSON.parse(packet["reference/accepted49/INDEPENDENT_ACTUAL_REVIEW.json"]);
  const exported = JSON.parse(packet["reference/accepted49/export-manifest.json"]);
  const originalModel = JSON.parse(packet["model/ORIGINAL_MODEL_RESULT.json"]);
  const selected = JSON.parse(packet["model/REUSED_U18_SLICE.json"]);
  const composition = JSON.parse(packet["SOURCE_COMPOSITION.json"]);
  const endpoint = types.endpoint;
  const localName = endpoint.split(".").at(-1);
  const si = src.indexOf("theorem " + localName) + ("theorem " + localName).length;
  const sj = src.indexOf(" := by", si);
  const ai = audit.indexOf("\nexample") + "\nexample".length;
  const aj = audit.indexOf(" := by", ai);
  add("full literal public type exact", src.slice(si, sj) === types.literal_full_type);
  add("full literal imported audit exact", audit.slice(ai, aj) === types.literal_full_type);
  add("literal types identical including whitespace", src.slice(si, sj) === audit.slice(ai, aj));
  add("original 17/14 binder prefix exact", types.literal_full_type.startsWith(types.original_binder_prefix));
  let depth = 0, starts = [], start = -1;
  for (let i = 0; i < types.original_binder_prefix.length; i++) {
    const c = types.original_binder_prefix[i];
    if (c === "(") { if (depth === 0) start = i; depth++; }
    if (c === ")") { depth--; if (depth === 0) starts.push(types.original_binder_prefix.slice(start, i + 1)); }
  }
  add("exactly 17 original binders", starts.length === 17, starts.map(s => s.slice(1).split(" :")[0]));
  add("exactly 14 named original premises", starts.filter(s => /^\(h/.test(s)).length === 14);
  const old49 = packet["reference/accepted49/OuterElevenTenEightFourNineNext.lean.txt"];
  const oi = old49.indexOf("theorem actual196_0001000_ten_eight_four_nine_next") + "theorem actual196_0001000_ten_eight_four_nine_next".length;
  const oj = old49.indexOf("    columnSum d L 4 = 9", oi);
  add("binder bytes exactly accepted49", old49.slice(oi, oj).trimEnd() === types.original_binder_prefix.trimEnd());
  add("only one new public theorem", (src.match(/^theorem /gm) || []).length === 1);
  add("only one full-type example", (audit.match(/^example/gm) || []).length === 1);
  add("source direct import only accepted49", JSON.stringify(src.match(/^import .+$/gm)) === JSON.stringify(["import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"]));
  add("audit direct import only new module", JSON.stringify(audit.match(/^import .+$/gm)) === JSON.stringify(["import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"]));
  add("no sorry/admit/native_decide declaration", !/\b(sorry|admit|native_decide|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g, "")));
  add("no axiom declaration", !/^\s*axiom\s/m.test(src));
  add("all mathematical declarations remain uncompiled", types.status === "SOURCE_ONLY_UNCOMPILED");
  add("new object absent", JSON.parse(packet["STATUS.json"]).object_sha256 === null);
  for (const copy of composition.exact_copies) {
    add("exact accepted helper copy: " + copy.name, src.includes(copy.text) && old49.includes(copy.text));
    add("helper copy hash: " + copy.name, hash(copy.text).sha256 === copy.pin.sha256);
  }
  for (const copy of composition.whitespace_only_reuse) {
    const normalize = s => s.split("\n").map(l => l.trimStart()).join("\n");
    add("canonical transport token preservation", normalize(old49).includes(normalize(copy.text)));
    add("canonical transport selected bytes", src.includes(copy.text));
  }
  add("accepted43 and original42 counts", current.imports.length === 43 && base.imports.length === 42);
  for (let i = 0; i < 42; i++) {
    const old = base.imports[i], now = current.imports[i];
    add("old42 entire record exact: " + old.module, JSON.stringify(old) === JSON.stringify(now));
    add("old42 source identity exact: " + old.module, old.source.sha256 === now.source.sha256 && old.source.bytes === now.source.bytes);
    add("old42 object identity exact: " + old.module, old.object.sha256 === now.object.sha256 && old.object.bytes === now.object.bytes);
    add("old42 import edges exact: " + old.module, JSON.stringify(old.imports) === JSON.stringify(now.imports));
    add("old42 null/mode/key fields untouched: " + old.module, JSON.stringify(old.original_acceptance) === JSON.stringify(now.original_acceptance));
  }
  add("original provider descriptors exact", JSON.stringify(base.providers) === JSON.stringify(current.providers));
  add("source-only manifest disabled", current.enabled === false);
  add("no pending old input", current.pending_roots.length === 0);
  const extra = current.imports[42];
  add("new accepted49 source bytes", hash(packet["reference/accepted49/OuterElevenTenEightFourNineNext.lean.txt"]).sha256 === extra.source.sha256);
  add("new accepted49 source count", hash(packet["reference/accepted49/OuterElevenTenEightFourNineNext.lean.txt"]).bytes === extra.source.bytes);
  add("accepted49 complete actual custody review", review.status === "PASS_INDEPENDENT_ORIGINAL_EIGHT49_CUSTODY" && review.all_checks_passed === true && review.blocking_findings.length === 0);
  add("accepted49 actual outcome", out.status === "ACCEPTED_EXACT_ONE_ENDPOINT");
  add("accepted49 same original run", run.source_commit === out.original.head_sha && run.status === "passed");
  add("accepted49 only one passed target", run.targets.length === 1 && run.targets[0].status === "passed" && run.targets[0].module === extra.module);
  add("accepted49 object identity exactly original", run.targets[0].object_sha256 === extra.object.sha256 && out.object.bytes === extra.object.bytes && out.object.hosted_git_blob === extra.object.git_blob);
  add("accepted49 trace/key nulls retained", run.targets[0].trace_sha256 === null && run.targets[0].canonical_replay_key === null && extra.original_acceptance.original_trace_sha256 === null && extra.original_acceptance.original_canonical_replay_key === null);
  add("accepted49 source original mode remains unknown", extra.source.original_mode === null);
  add("accepted49 object original ZIP mode attested", extra.object.original_mode === out.object.original_zip_mode);
  add("accepted49 original compiler/Std unknowns retained", run.original_compiler_binary_sha256 === null && run.original_full_std_inventory === null && run.original_unknown_runtime_fields_preserved === true);
  add("accepted49 three original stages only", JSON.stringify(run.stages.map(s => s.stage)) === JSON.stringify(["compile","official_replay","imported_audit"]));
  for (const st of run.stages) {
    add("accepted49 original " + st.stage + " passed", st.status === "passed" && st.returncode === 0);
    add("accepted49 original " + st.stage + " full42 preservation", st.postcheck.status === "passed" && st.postcheck.accepted_import_count === 42 && st.postcheck.actual_link_count === 42 && st.postcheck.restored_objects.status === "passed" && st.postcheck.mode_failures.length === 0);
    add("accepted49 original " + st.stage + " runtime5151", st.postcheck.runtime.status === "passed" && st.postcheck.runtime.actual_entries === 5151 && st.postcheck.runtime.missing.length === 0 && st.postcheck.runtime.extra.length === 0 && st.postcheck.runtime.changed.length === 0);
    add("accepted49 original " + st.stage + " same object", Object.values(st.postcheck.new_object_hashes).includes(extra.object.sha256));
  }
  const sp = "r64-eight-four-nine-next-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.lean";
  const op = "r64-eight-four-nine-next-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.olean";
  add("original export source binding", exported.members[sp].sha256 === extra.source.sha256 && exported.members[sp].bytes === extra.source.bytes);
  add("original export object binding", exported.members[op].sha256 === extra.object.sha256 && exported.members[op].bytes === extra.object.bytes);
  const nodes = current.imports.map(x => ({module:x.module,imports:x.imports}));
  nodes.push({module:types.module,imports:[extra.module]});
  const map = new Map(nodes.map(n => [n.module,n]));
  let project = 0, std = 0; const missing = [], cyclic = [], seen = new Set(), active = new Set();
  function walk(m) {
    if (active.has(m)) { cyclic.push(m); return; }
    if (seen.has(m)) return;
    seen.add(m); active.add(m);
    for (const d of map.get(m).imports) if (map.has(d)) walk(d);
    active.delete(m);
  }
  for (const n of nodes) for (const d of n.imports) {
    if (map.has(d)) project++; else if (base.standard_imports.includes(d)) std++; else missing.push(d);
  }
  walk(types.module);
  add("44 distinct graph nodes", map.size === 44 && graph.counts.nodes === 44);
  add("80 project edges", project === 80 && graph.counts.project_edges === 80);
  add("5 Std edges", std === 5 && graph.counts.standard_edges === 5);
  add("closed acyclic complete reachability", !missing.length && !cyclic.length && seen.size === 44);
  add("no Eight17 / pending source import", nodes.every(n => n.imports.every(x => !/Seventeen|Eighteenth|Pending/.test(x))));
  const filterIncoming = originalModel.incoming_rows.filter(r => r.U[9] === 18);
  const filterFuture = originalModel.future_rows.filter(r => r.U9 === 18);
  add("retained incoming104 slice exact", filterIncoming.length === 104 && JSON.stringify(filterIncoming) === JSON.stringify(selected.incoming_rows));
  add("retained future371 slice exact", filterFuture.length === 371 && JSON.stringify(filterFuture) === JSON.stringify(selected.future_rows));
  add("model script/results not rerun", selected.original_model_executed_here === false && selected.new_assignment_enumeration === false);
  const joined = originalModel.joined_correlations.filter(r => r[0] === 18);
  add("original29 joined observations exact", joined.length === 29 && JSON.stringify(joined) === JSON.stringify(selected.joined_correlations));
  add("retained joined Q9 projection agrees", joined.every(r => {
    const w = r[1], q = r[3];
    return w === 0 && q === 5 ||
      w === 1 && (q === 5 || q === 6) ||
      (w === 2 || w === 3) && q === 6 ||
      w === 9 && (q === 5 || q === 6 || q === 9);
  }));
  const apis = JSON.parse(packet["API_BINDINGS.json"]).providers;
  for (const a of apis) {
    const r = current.imports.find(x => x.module === a.module);
    add("accepted API source identity: " + a.module, !!r && r.source.sha256 === a.source.sha256 && r.source.bytes === a.source.bytes);
  }
  const clauses = JSON.parse(packet["MATHEMATICAL_PROVENANCE.json"]).steps.at(-1).support;
  add("eight distinct correlated output tuples", clauses.length === 8 && new Set(clauses.map(x => x.join(","))).size === 8);
  add("exact same canonical time witnesses in public type", types.literal_full_type.includes("Canonical (orbit 196 (t - 2)) a V") && types.literal_full_type.includes("Canonical (orbit 196 (t - 1)) p W"));
  add("both full active-column maps retained", types.literal_full_type.includes("∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i") && types.literal_full_type.includes("∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i"));
  add("all extra growth/age facts are conclusions", types.additional_history_age_growth_premises === 0 && types.original_binders === 17 && types.original_premises === 14);
  return {schema:1,status:checks.every(c=>c.passed)?"PASS_AUTHOR_STATIC_SOURCE_AND_DATA_CHECKS":"FAILED_AUTHOR_STATIC_CHECKS",author_only:true,proof_typechecking_claimed:false,model_execution:false,source_execution:false,checks,failed:checks.filter(c=>!c.passed),count:checks.length};
}
