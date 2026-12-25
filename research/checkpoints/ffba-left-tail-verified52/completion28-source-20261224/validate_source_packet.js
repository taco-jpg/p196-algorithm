"use strict";
function stripLeanCommentsAndStrings(text) {
  let out = "", depth = 0, quoted = false, escaped = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i], n = text[i + 1];
    if (depth) {
      if (c === "/" && n === "-") { depth++; out += "  "; i++; }
      else if (c === "-" && n === "/") { depth--; out += "  "; i++; }
      else out += c === "\n" ? "\n" : " ";
    } else if (quoted) {
      out += c === "\n" ? "\n" : " ";
      if (escaped) escaped = false;
      else if (c === "\\") escaped = true;
      else if (c === '"') quoted = false;
    } else if (c === "/" && n === "-") { depth = 1; out += "  "; i++; }
    else if (c === "-" && n === "-") {
      while (i < text.length && text[i] !== "\n") { out += " "; i++; }
      if (i < text.length) out += "\n";
    } else if (c === '"') { quoted = true; out += " "; }
    else out += c;
  }
  if (depth || quoted) throw new Error("Unterminated Lean comment or string");
  return out;
}
function inspectLeanSource(text) {
  const clean = stripLeanCommentsAndStrings(text), imports = [], audits = [], declarations = {};
  const stack = [];
  let offset = 0;
  for (const line of clean.split("\n")) {
    let m;
    if ((m = /^\s*import\s+(.+?)\s*$/.exec(line))) imports.push(...m[1].split(/\s+/));
    if ((m = /^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) stack.push(m[1]);
    else if (/^\s*section(?:\s|$)/.test(line)) stack.push("");
    else if (/^\s*end(?:\s|$)/.test(line)) {
      if (!stack.length) throw new Error("Unbalanced namespace end");
      stack.pop();
    } else if ((m = /^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) {
      const ns = stack.filter(Boolean).join(".");
      audits.push(m[1].startsWith("_root_.") ? m[1].slice(7) : ns ? ns + "." + m[1] : m[1]);
    }
    if ((m = /^\s*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)(?=\s|:|\(|$)/.exec(line))) {
      const start = offset + line.search(/\S/), rest = clean.slice(start);
      const body = /:=\s*by\b/.exec(rest);
      if (!body) throw new Error("No explicit by proof at declaration " + m[1]);
      const ns = stack.filter(Boolean).join(".");
      const name = ns ? ns + "." + m[1] : m[1];
      declarations[name] = {header:text.slice(start,start + body.index + 2),start};
    }
    offset += line.length + 1;
  }
  if (stack.length) throw new Error("Unclosed namespace");
  return {imports,audits,declarations};
}
function validateCompletion28Baseline(packet, sha256, byteLength) {
  const checks = [];
  const check = (ok,name) => { if(!ok) throw new Error(name); checks.push(name); };
  const read = path => { check(typeof packet[path] === "string","file exists: " + path); return packet[path]; };
  const json = path => JSON.parse(read(path));
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const manifest = json("manifest.json"), registry = json("registry.json").Completion28;
  const coreText = read("accepted417_core.json"), core = JSON.parse(coreText);
  const expected = json("context/root_expected417_pairs.json");
  const oldCore = json("context/accepted394_core.json");
  const gate = json("context/completion27_gate.json"), bindings = json("context/completion27_original_bindings.json");
  const statements = json("endpoint_statements.json"), scope = json("context/selection_plan.json");
  const expectedRows = Array.isArray(expected) ? expected : expected.pairs;
  check(manifest.schema === "p196-source-only-completion28-v1","manifest schema");
  check(manifest.status === "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING","no proof acceptance promoted");
  check(core.pairs.length === 417 && equal(core.pairs,expectedRows),"exact original417 ordered tuples");
  check(equal(core.pairs.slice(0,394),oldCore.pairs),"exact prior394 prefix continuity");
  check(sha256(coreText) === manifest.accepted417_core_sha256,"accepted417 core pin");
  check(manifest.targets.length === 23 && manifest.endpoint_audit_count === 45,"23 modules and45 endpoints");
  const accepted = new Map(core.pairs.map(r=>[r.module,r])), selected = new Set(manifest.targets.map(r=>r.module));
  check(selected.size === 23,"unique selected modules");
  const done = new Set(), endpoints = [], actualDirect = new Set(), sourceBindings = [], parsed = new Map();
  let sourceBytes = 0;
  for (const row of manifest.targets) {
    const text = read(row.source_path), info = inspectLeanSource(text);
    parsed.set(row.module,info);
    check(!accepted.has(row.module),"target is unaccepted: " + row.module);
    check(sha256(text) === row.source_sha256 && byteLength(text) === row.source_utf8_bytes,"exact source bytes: " + row.module);
    check(equal(info.imports,row.imports),"ordered imports: " + row.module);
    check(equal(info.audits,row.endpoints),"all print-axiom endpoints: " + row.module);
    for (const imp of row.imports) {
      check(done.has(imp) || accepted.has(imp),"ordered import closure: " + row.module + " -> " + imp);
      if (!selected.has(imp)) actualDirect.add(imp);
    }
    for (const endpoint of row.endpoints) {
      check(!!info.declarations[endpoint],"audited declaration exists: " + endpoint);
      const st = statements.endpoints.find(x=>x.endpoint === endpoint);
      check(!!st && st.module === row.module && st.source_sha256 === row.source_sha256,"endpoint source binding: " + endpoint);
      check(st.verbatim_header === info.declarations[endpoint].header && st.header_sha256 === sha256(st.verbatim_header),"complete verbatim header: " + endpoint);
      check(registry.endpoint_modules[endpoint] === row.module,"registry endpoint module: " + endpoint);
      endpoints.push(endpoint);
    }
    sourceBytes += byteLength(text);
    sourceBindings.push({module:row.module,source_sha256:row.source_sha256,source_utf8_bytes:row.source_utf8_bytes,imports:row.imports,endpoints:row.endpoints,scope:row.provenance.scope});
    done.add(row.module);
  }
  check(new Set(endpoints).size === 45 && equal(endpoints,registry.endpoints),"unique ordered45 endpoint registry");
  check(equal(registry.modules,manifest.targets.map(r=>r.module)),"exact ordered23 module registry");
  check(Object.keys(registry.endpoint_modules).length === 45,"no extra registry endpoint mapping");
  check(statements.endpoint_count === 45 && statements.endpoints.length === 45,"endpoint statement count");
  const direct = [...actualDirect].sort().map(m=>accepted.get(m));
  check(equal(direct,manifest.accepted_direct_dependencies),"all exact direct accepted tuples");
  check(direct.length === 15 && manifest.external_toolchain_imports.length === 0,"15 direct accepted dependencies and0 external imports");
  const gateTargets = gate.targets;
  const oldTargets = json("context/original27_source_manifest.json").targets;
  const oldMap = new Map(oldTargets.map(r=>[r.module,r]));
  const actualNonpasses = gateTargets.filter(r=>r.status !== "PASSED");
  const selectedOld = manifest.targets.filter(r=>oldMap.has(r.module));
  check(actualNonpasses.length === 5 && selectedOld.length === 5,"all five original nonpasses selected");
  const statusOf = r => r.status;
  let failed = 0, blocked = 0;
  for (const row of selectedOld) {
    const original = oldMap.get(row.module), record = actualNonpasses.find(x=>x.module === row.module);
    check(!!record,"original nonpass record exists: " + row.module);
    const prior = read("lineage/original27/" + row.module.split(".").pop() + "/source.before.lean.txt");
    check(sha256(prior) === original.source_sha256,"original selected source bytes: " + row.module);
    const oldInfo = inspectLeanSource(prior), currentInfo = parsed.get(row.module);
    for (const [name,d] of Object.entries(oldInfo.declarations)) check(currentInfo.declarations[name]?.header === d.header,"original theorem header retained: " + name);
    check(equal(oldInfo.imports,currentInfo.imports),"original imports retained: " + row.module);
    if (statusOf(record) === "FAILED_NOT_ACCEPTED") {
      failed++;
      const receiptText = read("lineage/original27/" + row.module.split(".").pop() + "/receipt.json");
      const logText = read("lineage/original27/" + row.module.split(".").pop() + "/compile.log");
      const binding = json("lineage/original27/" + row.module.split(".").pop() + "/binding.json");
      check(sha256(receiptText) === binding.receipt_sha256 && sha256(logText) === binding.compile_log_sha256,"full actual failure receipt/log hashes: " + row.module);
      check(binding.original_source_sha256 === original.source_sha256 && binding.current_source_sha256 === row.source_sha256,"actual repair source binding: " + row.module);
      check(row.provenance.scope === "repaired_actual_failure","actual failure scope retained: " + row.module);
    } else {
      blocked++;
      check(statusOf(record) === "BLOCKED_MISSING_ACCEPTED_IMPORTS","actual blocked status: " + row.module);
      check(read(row.source_path) === prior,"blocked source unchanged: " + row.module);
      check(row.provenance.scope === "unchanged_blocked_source","blocked scope retained: " + row.module);
    }
  }
  check(failed === 2 && blocked === 3,"two actual failures andthree unchanged blocked sources");
  check(manifest.targets.filter(r=>!oldMap.has(r.module)).length === 18,"eighteen reviewed outside27 sources");
  for (const pin of manifest.independent_reviews) {
    const text = read(pin.path);
    check(sha256(text) === pin.sha256 && byteLength(text) === pin.utf8_bytes,"exact adopted independent review: " + pin.path);
  }
  const coverage = json("review_adoption.json");
  check(coverage.modules.length === 23,"review coverage every selected source");
  for (const row of manifest.targets) {
    const c = coverage.modules.find(x=>x.module === row.module);
    check(!!c && c.source_sha256 === row.source_sha256 && c.reviews.length > 0,"current-source review chain: " + row.module);
    for (const rp of c.reviews) check(manifest.independent_reviews.some(p=>p.path === rp.path && p.sha256 === rp.sha256),"coverage review pin exists: " + row.module);
    check(c.reviews.some(rp=>read(rp.path).includes(row.source_sha256)),"current exact source hash appears in adopted review: " + row.module);
  }
  const used = new Set(manifest.targets.flatMap(r=>r.imports).filter(m=>selected.has(m)));
  const roots = manifest.targets.filter(r=>!used.has(r.module)).map(r=>r.module);
  check(roots.length === 4 && equal(roots,scope.new_roots),"four derived DAG roots");
  check(scope.original27_passes_selected === 0 && scope.original27_accepted_modules.every(m=>accepted.has(m) && !selected.has(m)),"all23 original accepted modules excluded");
  check(scope.original27_accepted_modules.length === 23,"original acceptance count retained");
  return {
    schema:"p196-completion28-source-transport-validation/v1",
    status:"PASS_CLOUD_V8_DATA_ONLY_SOURCE_TRANSPORT_AND_INTERFACE",
    execution_context:"CLOUD_V8_TEXT_ONLY_NATIVE_ENVIRONMENT_OFFLINE",
    source_modules:23,endpoint_audits:45,accepted_count:417,source_utf8_bytes:sourceBytes,
    accepted_direct_dependencies:direct.length,new_roots:roots.length,roots,
    repaired_actual_failures:failed,unchanged_blocked_sources:blocked,new_reviewed_sources:18,
    original27_passes_selected:0,all_new_proof_checks:"PENDING",
    source_hashes_and_sizes_exact:true,topological_import_closure_exact:true,
    independent_root417_tuple_map_exact:true,prior394_order_exact:true,
    all_original_theorem_headers_unchanged:true,all_print_axiom_targets_mapped:true,
    all_review_chain_hashes_exact:true,source_bindings:sourceBindings,
    compiler_calls:0,checker_calls:0,intake_calls:0,numeric_queries:0,accepted_object_reads:0,
    native_process_calls:0,network_downloads:0,source_mathematics_rederived:false,p196_decided:false,
    checks_completed:checks.length,checks
  };
}

function validateCompletion28(packet, sha256, byteLength) {
  const r = validateCompletion28Baseline(packet,sha256,byteLength);
  const check = (ok,name) => {if(!ok) throw new Error(name);r.checks.push(name);r.checks_completed++;};
  const m = JSON.parse(packet["manifest.json"]);
  const row = m.targets.find(x=>x.module.endsWith(".RootEightPhaseFourteenHeadTenSecond"));
  const before = packet["lineage/preventive_headten/original_ccd31d70.lean"];
  const expected = before.replace("    have hdiv : u0/10=0 := by rw [hu4]; decide","    have hdiv : u0/10=0 := by rw [hu4]").replace("    have hdiv : u0/10=1 := by rw [hu13]; decide","    have hdiv : u0/10=1 := by rw [hu13]");
  check(sha256(before)==="ccd31d700c8ec143ab13ec51f792a48d6826a644d472ca0cccc3b5e1f132394d","exact preventive HeadTen predecessor");
  check(packet[row.source_path]===expected,"exact two trailing decide deletions only");
  check(row.provenance.preventive_proof_delta.own_compilation_failure_observed===false,"no invented HeadTen compilation failure");
  check(m.scope.reviewed_preventive_new_sources===1,"one independently reviewed preventive new-source delta");
  const h=JSON.parse(packet["lineage/original113_preimage/binding.json"]);
  check(h.git_subtree==="d2b8a81a4622178e7b1d40882740d49b619545ab"&&h.file_count===113,"complete frozen113 historical preimage");
  check(sha256(packet["reviews/headten_preventive_9a3ea879.json"])==="9a3ea87999c184ac800882bc55ee7ebb75b8c5f43def634f8247b285244d2aa0","exact independent preventive delta review");
  r.reviewed_preventive_new_sources=1;r.historical_preimage_files=113;
  return r;
}
