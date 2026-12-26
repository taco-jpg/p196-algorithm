function verifyGlobalPhase45(inputs, pin, extract) {
  const checks = [];
  const canonical = value => Array.isArray(value) ? value.map(canonical) : value && typeof value === "object" ? Object.fromEntries(Object.keys(value).sort().map(k=>[k,canonical(value[k])])) : value;
  const equal = (a, b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  function check(name, ok, details = null) {
    checks.push({name, pass: !!ok, details});
    if (!ok) throw new Error("CHECK_FAILED: " + name);
  }
  const {source, domain, identities, api, audit, graph, sourceFiles, restoration, announcement, announcementReadback} = inputs;
  check("new_source_full_identity", equal(pin(source.text), source.pin));
  const ds = extract(source.text);
  check("four_new_declarations", ds.length === 4);
  check("complete_declaration_identities", equal(ds, identities.declarations));
  const prints = [...source.text.matchAll(/^#print axioms (.+)$/gm)].map(m => m[1]);
  check("three_requested_axiom_prints", equal(prints, ["mem_globalDomain45_iff", "globalDomain45_length", "caps_phase45_global_domain"]));
  check("not_invoked_no_observed_axioms", source.status === "NOT_INVOKED" && identities.status === "NOT_INVOKED" && identities.axioms_observed === null);
  check("no_unsafe_proof_placeholder", !/\b(sorry|admit|native_decide|axiom)\b/.test(source.text));
  check("single_existing_direct_import", equal([...source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]), ["P196.W20ScalarT240.Terminal45TenNineCut"]));
  const endpoint = ds.find(d=>d.name === "caps_phase45_global_domain");
  check("original_five_binders_only", endpoint.type === "theorem caps_phase45_global_domain\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :\n    (rows.getD (b+45) []).take 4 ∈ globalDomain45");
  check("same_actual_row_45", endpoint.body.includes("profile 45 (by decide) (by decide)") && endpoint.body.includes("width rows hc b hb forbidden"));
  check("no_width_or_branch_hypothesis", !/\b(hw|h27|h36|hN12)\b/.test(endpoint.type));
  const tableSource = sourceFiles.Terminal53Finite;
  const literal = tableSource.text.match(/^  \| 45 => (\[\[.*\]\])$/m);
  check("terminal45_literal_found", !!literal);
  check("original_table_exact", equal(JSON.parse(literal[1]), domain.original));
  check("canonical_table_source", equal(pin(tableSource.text), domain.source) && domain.canonical_source_file === "Terminal53Finite.lean");
  check("original_count_97_unique", domain.original.length === 97 && new Set(domain.original.map(JSON.stringify)).size === 97);
  const filtered = domain.original.filter(q=>!equal(q,[4,5,10,9]));
  check("exact_single_row_filter", equal(filtered, domain.refined));
  check("refined_count_96_unique", domain.refined.length === 96 && new Set(domain.refined.map(JSON.stringify)).size === 96);
  check("exact_removed_row", equal(domain.removed,[[4,5,10,9]]) && domain.original.filter(q=>equal(q,[4,5,10,9])).length === 1);
  check("twelve_fourteen_retained", domain.refined.some(q=>equal(q,[4,5,12,14])));
  check("all_rows_original_four_bounds", domain.original.every(q=>q.length===4&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)));
  check("source_filter_matches_table", source.text.includes("(Terminal53.terminalDomain 45).filter (fun q => decide (q ≠ [4,5,10,9]))"));
  check("zero_transition_evaluations", domain.transition_evaluations === 0 && audit.model_transition_evaluations === 0);
  check("five_complete_called_apis", api.entries.length === 5);
  for (const entry of api.entries) {
    const name = entry.module.split(".").at(-1);
    const s = sourceFiles[name];
    check("api_source:" + name, !!s && equal(pin(s.text), entry.source));
    const d = extract(s.text).find(d=>d.name===entry.name);
    check("api_complete:" + entry.name, !!d && equal(d.full_pin,entry.full_pin) && equal(d.type_pin,entry.type_pin) && equal(d.body_pin,entry.body_pin) && d.full === entry.full);
  }
  check("audit_24_source_files", audit.surveyed_modules.length === 24);
  let contracts = 0;
  for (const file of audit.surveyed_modules) {
    const s = sourceFiles[file.name];
    check("survey_source:" + file.name, !!s && equal(pin(s.text), file.source));
    const original = restoration.original_objects.find(x=>x.module===file.module);
    const foundation = restoration.foundation_bundle.selected.find(x=>x.module===file.module);
    check("survey_existing_qualification:" + file.name, !!(original||foundation) && (original ? equal(original.source,file.source) : foundation.source_sha256 === file.source.sha256));
    for (const contract of file.contracts) {
      const d = extract(s.text).find(d=>d.name===contract.name);
      check("survey_contract:" + file.name + "." + contract.name, !!d && d.type === contract.full_type && equal(d.type_pin,contract.type_pin) && equal(d.full_pin,contract.full_decl_pin));
      contracts++;
    }
  }
  check("55_complete_contracts", contracts===55 && audit.total_contracts===55);
  const seen = new Set(), todo = [...graph.direct_imports];
  while(todo.length) {
    const m = todo.pop();
    if(m==="Std"||m==="Lean"||seen.has(m)) continue;
    seen.add(m);
    check("closure_original:" + m, !!restoration.imports[m]);
    todo.push(...restoration.imports[m]);
  }
  check("exact_53_original_closure", seen.size===53 && equal([...seen].sort(),graph.modules.map(x=>x.module)));
  check("all_closure_original_rows_exact", graph.modules.every(row=>{
    const original = restoration.original_objects.find(x=>x.module===row.module) || restoration.foundation_bundle.selected.find(x=>x.module===row.module);
    return equal(original,row.original) && equal(restoration.imports[row.module],row.imports);
  }));
  check("no_dependency_compile_requested", graph.dependency_compile_requests.length === 0 && graph.payload_reads === 0);
  check("announcement_full_readback", String(announcement.id)===String(announcementReadback.id) && announcement.body===announcementReadback.body);
  return {schema:"p196-global-phase45-static-author-checks-v1",status:"PASS_STATIC_SOURCE_METADATA_ONLY",checks,check_count:checks.length,failed:[],source:source.pin,Lean_invocations:0,old_proof_replays:0,payload_reads:0,model_transition_evaluations:0,qualification:"Static identities, source contracts and existing-table filtering only; the new Lean module is NOT_INVOKED."};
}
