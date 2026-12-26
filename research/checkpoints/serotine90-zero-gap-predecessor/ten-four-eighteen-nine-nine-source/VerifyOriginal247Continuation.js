"use strict";
function verifyNativeNine247(input) {
  const U = Function(input.byte_utility.text + "; return P196RawDataBytes;")();
  const checks = [];
  function check(name, condition, detail) {
    if (!condition) throw new Error("FAIL: " + name);
    checks.push({name, status: "PASS", ...(detail === undefined ? {} : {detail})});
  }
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const identity = text => U.rawIdentity(U.utf8Encode(text));
  const sel = input.selected;
  const old = input.baseline;
  const source = name => sel[name].text;
  const core = source("restore_inputs.py");
  const fetch = source("fetch_original247.py");
  const collector = source("collect_evidence.py");
  const preflight = source("preflight.py");
  const workflow = source("native9-workflow.yml");
  const parent = source("original239_authority.py");
  const manifest = JSON.parse(source("candidate-inputs.json"));
  const carrier = JSON.parse(source("original247-spec.json"));
  const baselineManifest = JSON.parse(input.baseline_manifest.text);
  function body(text, name) {
    const start = text.indexOf("def " + name + "(");
    if (start < 0) throw new Error("Missing definition: " + name);
    let line = text.indexOf("\n", start);
    for (;;) {
      const next = text.indexOf("\n", line + 1);
      const row = text.slice(line + 1, next < 0 ? undefined : next);
      if (row && /^\S/.test(row)) return text.slice(start, line + 1);
      if (next < 0) return text.slice(start);
      line = next;
    }
  }
  const defs = text => [...text.matchAll(/^def (\w+)\(/gm)].map(m => m[1]);
  function has(text, fragments, label) {
    for (const [i, fragment] of fragments.entries())
      check(label + ":" + i, text.includes(fragment), fragment);
  }
  function positions(text, fragment) {
    if (!fragment) return [0];
    const result = [];
    let at = 0;
    while ((at = text.indexOf(fragment, at)) >= 0) {
      result.push(at); at += fragment.length;
    }
    return result;
  }
  check("utility-original-identity", identity(input.byte_utility.text).computed_git_blob === input.byte_utility.git_blob);
  check("source-only-actions", Object.values(input.actions).every(v => v === false));
  check("original247-live-authority-remains-unacquired", input.status === "SOURCE_ONLY_CURRENT247_UNACQUIRED");
  for (const [name, row] of Object.entries(sel)) {
    const pin = identity(row.text);
    check("selected-identity:" + name, pin.computed_git_blob === row.git_blob && pin.bytes === row.bytes, pin);
  }
  for (const [name, row] of Object.entries(old)) {
    const pin = identity(row.text);
    check("baseline-identity:" + name, pin.computed_git_blob === row.git_blob && pin.bytes === row.bytes, pin);
  }
  check("baseline-manifest-identity", identity(input.baseline_manifest.text).computed_git_blob === input.baseline_manifest.git_blob);
  check("baseline-workflow-identity", identity(input.baseline_workflow.text).computed_git_blob === input.baseline_workflow.git_blob);
  check("full-inverse-identity", identity(JSON.stringify(input.complete_inverse.body,null,2)+"\n").computed_git_blob === input.complete_inverse.git_blob);
  const inverse = input.complete_inverse.body;
  check("complete-inverse-scope", inverse.files.length === 8 && inverse.total_stages === 67 && inverse.total_positions === 69);
  let stages = 0, occurrences = 0;
  for (const file of inverse.files) {
    if (file.baseline_blob !== null)
      check("inverse-preimage:" + file.path, identity(file.before).computed_git_blob === file.baseline_blob);
    else check("new-file-empty-preimage:" + file.path, file.before === "");
    check("inverse-postimage:" + file.path, identity(file.after).computed_git_blob === file.selected_blob);
    const target = file.path.startsWith(".github/") ? source("native9-workflow.yml") : source(file.path);
    check("inverse-selected-body:" + file.path, target === file.after);
    let text = file.before;
    for (const [i, stage] of file.stages.entries()) {
      if (stage.operation === "create") {
        check("literal-forward:" + file.path + ":" + i, text === "" && stage.old === "" && stage.positions[0] === 0);
        text = stage.new;
      } else {
        const found = positions(text, stage.old);
        check("literal-forward:" + file.path + ":" + i,
              found.length === stage.occurrences && eq(found,stage.positions));
        text = text.split(stage.old).join(stage.new);
      }
      stages++; occurrences += stage.occurrences;
    }
    check("whole-forward:" + file.path, text === file.after);
    for (const [i, stage] of [...file.stages].reverse().entries()) {
      if (stage.operation === "create") {
        check("literal-inverse:" + file.path + ":" + i, text === stage.new);
        text = "";
      } else {
        check("literal-inverse:" + file.path + ":" + i,
              positions(text,stage.new).length === stage.occurrences);
        text = text.split(stage.new).join(stage.old);
      }
    }
    check("whole-inverse:" + file.path, text === file.before);
  }
  check("all-inverse-stages-counted", stages === 67 && occurrences === 69);
  const rootPatch = input.root_registry_repair;
  check("root-path-provenance-inverse", old["original239_authority.py"].text.replace(
      rootPatch.body.before,rootPatch.body.after) === rootPatch.selected_source.text);
  check("root-fa77-preserved", identity(rootPatch.selected_source.text).computed_git_blob ===
      "fa77ebac5029ca56897663c024922f3110ee8149");
  const pathPatch = input.exact_nested_path_repair.body;
  check("nested-path-whole-forward", rootPatch.selected_source.text.replace(pathPatch.before,pathPatch.after) === parent);
  check("nested-path-whole-inverse", parent.replace(pathPatch.after,pathPatch.before) === rootPatch.selected_source.text);
  check("parent-method-inventory-preserved", eq(defs(parent),defs(old["original239_authority.py"].text)));
  for (const name of defs(parent).filter(n => n !== "authenticate_parent_directory"))
    check("parent-unchanged-body:" + name, body(parent,name) === body(old["original239_authority.py"].text,name));
  has(body(parent,"authenticate_parent_directory"),[
      'Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)',
      '("serotine90-ten-four-eighteen-nine-nine-source-original247-donor",',
      '"original", "original239")',
      'expected_view.is_dir() and not expected_view.is_symlink()',
      'require(directory == expected_view',
      'raw = c.regular_bytes(checkout, registry["path"])',
      'registry["supplier_module"] in projects[registry["supplier_project"]]["modules"]',
      'registry["supplier_module"] in projects[registry["supplier_project"]]["roots"]',
      'for name, pin in SPEC["owner_pins"].items():'
    ],"exact-parent-path-and-owner-boundary");
  check("no-old-basename-or-broad-suffix-parent-guard", !body(parent,"authenticate_parent_directory").includes(
      'directory.name == SPEC["directory_name"]') && !pathPatch.after.includes("endswith"));
  check("parent-spec-byte-exact", source("original239-spec.json") === old["original239-spec.json"].text);
  const parentSpec = JSON.parse(source("original239-spec.json"));
  check("parent-original239-and25owners-preserved", parentSpec.source_commit === "c556a4e6b998547d83bde0213ac4786c4f48f85e" &&
        Object.keys(parentSpec.owner_pins).length === 25);
  check("original239-complete-acceptance-explicit-bound", parentSpec.raw_receipt_pins[
        "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json"].bytes === 46854685);
  const changedCore = new Set(["expected_manifest","runtime_paths","validate_acquisition",
                              "prepare_restore_admit","validate_intake","finish_after_and_check"]);
  check("all22-current-core-methods-preserved", defs(core).length === 22 && eq(defs(core),defs(old["restore_inputs.py"].text)));
  for (const name of defs(core).filter(n => !changedCore.has(n)))
    check("core-unchanged-body:" + name, body(core,name) === body(old["restore_inputs.py"].text,name));
  for (const name of ["check.py","run_imported_audits.py","native9_inputs.py","original423_inputs.py","target_constants.py"])
    check("unchanged-whole-runtime-body:" + name, source(name) === old[name].text);
  const helperMap = JSON.parse(core.match(/HELPER_BLOBS = json.loads\(r'''([\s\S]*?)'''\)/)[1]);
  check("whole-helper-map", eq(helperMap,manifest.helper_blobs) && Object.keys(helperMap).length === 16);
  for (const [name,pin] of Object.entries(helperMap)) {
    if (sel[name]) check("helper-source-pin:" + name, pin === sel[name].git_blob);
    else check("unchanged-authority-pin:" + name, baselineManifest.helper_blobs[name] === pin);
  }
  const wfPins = JSON.parse(workflow.match(/          pins = (\{[\s\S]*?\n          \})/)[1]);
  check("workflow-all-pins", eq(wfPins,{ "restore_inputs.py": sel["restore_inputs.py"].git_blob, ...helperMap }));
  check("whole-current-manifest-base-null", manifest.base_commit === null &&
        manifest.restorer_source_git_blob === sel["restore_inputs.py"].git_blob &&
        Object.keys(manifest).length === 64);
  const changedManifest = new Set(["base_commit","restorer_source_git_blob","helper_blobs"]);
  for (const [key,value] of Object.entries(baselineManifest))
    if (!changedManifest.has(key)) check("preserved-manifest-field:" + key, eq(manifest[key],value));
  check("exact-outer247-manifest", eq(manifest.original247,carrier));
  check("manifest-honest-acquisition-plan", manifest.original239_acquisitions === 0 &&
        manifest.current247_acquisitions === 1 && manifest.original423_provider_acquisitions === 0 &&
        manifest.original423_git_blob_acquisitions === 0);
  check("current-runtime-null-until-real-result", Object.entries(manifest.current_runtime_authority)
        .every(([k,v]) => k === "ready" ? v === false : v === null));
  check("nine-full-scope-unchanged", manifest.targets.length === 9 && manifest.endpoints.length === 11 &&
        manifest.expected_new_builds === 9 && manifest.expected_first_replays === 9 &&
        manifest.expected_full_endpoints === 11 && manifest.expected_explicit_arguments === 120);
  const counts = manifest.endpoints.map(e => manifest.audit_explicit_argument_counts[e]);
  check("exact-full11-arity-order", eq(counts,[8,0,10,10,23,9,9,9,9,24,9]) &&
        counts.reduce((a,b)=>a+b,0) === 120);
  for (const [i,row] of manifest.targets.entries())
    check("same-complete-target:" + i, eq(row,baselineManifest.targets[i]));
  for (const [i,row] of manifest.imported_audit_inputs.entries())
    check("same-complete-imported-audit:" + i, eq(row,baselineManifest.imported_audit_inputs[i]));
  check("same64-retained-module-order", manifest.retained_modules.length === 64 &&
        eq(manifest.retained_modules,baselineManifest.retained_modules));
  check("exact441plus7and511", manifest.expected_parent_modules === 63 &&
        manifest.expected_parent_products === 441 && manifest.expected_supplier_products === 7 &&
        manifest.expected_retained_products === 448 && manifest.expected_fresh_products === 63 &&
        manifest.expected_final_products === 511 && manifest.expected_installed_files_including_genuine_ledger === 449);
  const logPin = identity(input.original247_log.text);
  check("whole-original247-log-pin", logPin.computed_git_blob === "c8ae1043786cebd2215622ac6ca1b7c67bfc2c2b" &&
        logPin.bytes === 102290 && logPin.sha256 === input.original247_log.sha256);
  const lines = input.original247_log.text.split("\n").map(s=>s.replace(/^\d{4}-\d\d-\d\dT\S+\s/,""));
  const actualCollector = lines.filter(s=>s.startsWith("{")).map(s=>JSON.parse(s))
        .find(r=>r.copied_files===22818);
  check("actual-collected-record-exact", eq(actualCollector,input.original247_log.collector_record));
  check("actual247-binding-and-count", eq(carrier.binding,actualCollector.binding) &&
        carrier.expected_payloads === actualCollector.copied_files && carrier.expected_total_files === 22819);
  check("exact518-original-missing", eq(carrier.expected_missing,actualCollector.missing) &&
        carrier.expected_missing.length === 518 && new Set(carrier.expected_missing).size === 518);
  check("missing-partition511plusledgerplus6", carrier.expected_missing.filter(p=>p.startsWith("lean/.lake/build/")).length === 511 &&
        carrier.expected_missing.includes("lean/.lake/kernel-replay-ok.json") &&
        carrier.expected_missing.filter(p=>!p.startsWith("lean/.lake/")).length === 6);
  check("actual247-no-custody-error-and-complete239", actualCollector.custody_errors.length === 0 &&
        actualCollector.original239_complete === true && actualCollector.acceptance_claimed === false);
  check("exact247-original-provider-literals", carrier.original247.artifact.id === 17912231020 &&
        carrier.original247.artifact.bytes === 1793410551 &&
        carrier.original247.artifact.sha256 === "d82e61834885ab9cdbb81a724442296f7f0570926fa10f3dd3e8877db0fc93a2" &&
        carrier.original247.source_commit === "d3a1649978f0afca30ead04b031c5ae56405f620" &&
        carrier.original247.run_id === 51946904331 && carrier.original247.job_id === 160609809412 &&
        carrier.original247.run_attempt === 1);
  check("artifact-name-from-saved-original-log", input.original247_log.text.includes(
        "name: " + carrier.original247.artifact.name));
  check("exact247-failure-before-Lean-recorded", input.original247_log.text.includes("original239_authority.py") &&
        input.original247_log.text.includes("line 161") &&
        input.original247_log.text.includes("FileNotFoundError") &&
        carrier.original247_lean_executed === false && carrier.original247_native_acceptance === false);
  check("same-parent239-descriptor", eq(carrier.original239,Object.fromEntries(
        ["source_commit","run_id","job_id","run_attempt","artifact"].map(k=>[k,parentSpec[k]]))));
  check("same-parent239-raw-binding", eq(carrier.original239_binding,parentSpec.raw_receipt_pins["artifact-bindings.json"]));
  check("same-parent239-nested-path-and423", carrier.original239_prefix === "original/original239/" &&
        carrier.original239_files === 22643 && carrier.original423_zip_member === "original/original423-published.zip");
  check("423-raw-publication-source-exact", eq(carrier.original423_zip,manifest.original423.historical_authority.published_zip));
  for (const [path,pin] of Object.entries(carrier.original247_fixed_source_files)) {
    const filename = path.startsWith(manifest.packet+"/") ? path.slice(manifest.packet.length+1) : path;
    const expected = filename === "candidate-inputs.json" ? input.baseline_manifest.git_blob :
      filename.startsWith(".github/") ? input.baseline_workflow.git_blob : old[filename].git_blob;
    check("original247-held-source:" + filename, pin === expected);
  }
  has(fetch,[
      'CARRIER_SPEC_BLOB = "' + sel["original247-spec.json"].git_blob + '"',
      'ORIGINAL = SPEC["original247"]',
      'EXPECTED_PAYLOADS = SPEC["expected_payloads"]',
      'state["archive_acquisitions"] = 1',
      'state["current247_acquisitions"] = 1',
      'state["archive_hash_verified"] = True',
      'state["verified_zip_stat"] = {',
      'record(binding_raw) == BINDING_PIN',
      'binding.get("missing") == SPEC["expected_missing"]',
      'set(entries) == set(files) | {"artifact-bindings.json"}',
      'count == identity["bytes"] and digest.hexdigest() == identity["sha256"]',
      'actual == set(entries)',
      'state.update(retained)',
      '"current247_acquisitions": 1, "original239_acquisitions": 0'
    ],"fetch-complete247-guards");
  check("one247-provider-zip-request-site", (fetch.match(/api \+ "\/zip"/g)||[]).length === 1);
  check("no423-provider-or-git-fetch", !fetch.includes("/git/blobs/") && !fetch.includes("fetch_published423("));
  check("no-old239-runtime-acquisition-path", !fetch.includes('"-original239-download.json"') &&
        !fetch.includes('"-original239.zip"'));
  for (const name of ["require","record","unique_object","canonical_name"])
    check("fetch-preserved-safety-function:" + name, body(fetch,name) === body(old["fetch_original239.py"].text,name));
  has(body(fetch,"validate_retained_inputs"),[
      'record(parent_raw) == SPEC["original239_binding"]',
      'nested == expected_nested',
      'len(nested) == SPEC["original239_files"]',
      'binding["original239_complete"] is True',
      'binding["native_acceptance_claimed_by_collector"] is False',
      'not set(SPEC["expected_missing"]) & set(files)',
      'record(raw)["computed_git_blob"] == expected',
      'record(raw_zip) == expected_zip',
      'base64.b64decode(encoded, validate=True)',
      'decoded == raw_zip',
      '"original_provider_acquisitions": 0, "git_blob_acquisitions": 0'
    ],"authentic-retained-views");
  check("retained-view-validation-does-no-network-or-install",
        !/urlopen|opener\.open|install_exact|write_bytes|mkdir/.test(body(fetch,"validate_retained_inputs")));
  has(body(core,"runtime_paths"),[
      'outer = tmp / CARRIER["directory_name"]',
      'donor = outer.joinpath(*c._relative(CARRIER["original239_prefix"].rstrip("/")))',
      'supplier = outer.joinpath(*c._relative(CARRIER["original423_zip_member"]))'
    ],"core-live-paths");
  has(body(core,"validate_acquisition"),[
      'state["archive_acquisitions"] == state["current247_acquisitions"] == 1',
      'state["original239_acquisitions"] == state["original423_provider_acquisitions"]',
      'state["original423_git_blob_acquisitions"] == 0',
      'state["verified_zip_stat"] == {',
      'max_bytes=CARRIER["binding"]["bytes"]',
      'binding["missing"] == CARRIER["expected_missing"]',
      'actual == set(binding["files"]) | {"artifact-bindings.json"}',
      'retained = f.validate_retained_inputs(outer, binding, remaining)',
      'state["original239"] == retained["original239"]',
      'state["original423"] == retained["original423"]'
    ],"core-live247-revalidation");
  const prepare = body(core,"prepare_restore_admit");
  const sequence = [
      "acquisition = validate_acquisition(", "parent = p.authenticate_original239(",
      "supplier_inputs = validate_supplier_before_install(", "legacy.install_exact(",
      'require(regular_bytes(root, LEDGER) == parent["ledger_raw"]',
      "fingerprints = fingerprint_modules(", "write_receipt(intake_path, intake)"
    ].map(s=>prepare.indexOf(s));
  check("live-full-parent-and423-before-first-install", sequence.every((v,i)=>v>=0 && (i===0||sequence[i-1]<v)),sequence);
  check("after-path-fresh-parent-validation", body(core,"finish_after_and_check").indexOf(
      "parent = p.authenticate_original239(donor, root)") < body(core,"finish_after_and_check").indexOf(
      "intake_raw, intake = validate_intake("));
  has(body(core,"validate_intake"),[
      "current_root, current_tmp, donor, supplier = runtime_paths()",
      "validate_acquisition(tmp, donor, supplier)",
      'intake["current247_acquisitions"] == 1',
      'intake["original239_acquisitions"] == intake["original423_provider_acquisitions"]',
      'intake["original423_git_blob_acquisitions"] == 0'
    ],"after-true-current-transport-counters");
  for (const [alias, text] of [["c",source("native9_inputs.py")],["p",parent],
                              ["s",source("original423_inputs.py")],["f",fetch]]) {
    const actual = new Set(defs(text));
    const references = new Set([...core.matchAll(new RegExp("\\b"+alias+"\\.([A-Za-z_]\\w*)\\(","g"))].map(m=>m[1]));
    for (const name of references) check("current-core-export:" + alias + "." + name, actual.has(name));
  }
  for (const name of ["remaining","record_small","stream_identity","copy_exact","export_current_raw_receipts"])
    check("collector-unchanged-safety-body:" + name, body(collector,name) === body(old["collect_evidence.py"].text,name));
  const cm = body(collector,"main");
  check("zip-fallback-before-any-preservation-work",
        cm.indexOf("early_original_zip_fallback()") < cm.indexOf("preserve_current()") &&
        cm.indexOf("preserve_current()") < cm.indexOf("views = preserve_original()"));
  has(body(collector,"early_original_zip_fallback"),[
      "CURRENT247_ACQUISITIONS",
      'type(observed["current247_acquisitions"]) is int',
      'observed["current247_acquisitions"] in (0, 1)',
      'state.get("archive_hash_verified") is not True',
      'state["verified_zip_stat"]',
      'os.link(archive, output, follow_symlinks=False)',
      '"VERIFIED_ZIP_RETAINED_MEMBER_LINKING_PENDING"'
    ],"same-owned247-zip-fallback");
  has(body(collector,"preserve_original"),[
      'prefix = CARRIER["output_prefix"]',
      'prefix == "original/original247/"',
      'copy_exact(directory, name, prefix + name, pin)',
      '"ALL22819_ORIGINAL_FILES_PRESERVED"',
      '"original239": prefix + CARRIER["original239_prefix"]',
      '"original423_published_zip": prefix + CARRIER["original423_zip_member"]'
    ],"single-whole247-retention");
  check("fallback-removed-only-after-all-original-links", body(collector,"preserve_original").indexOf(
      "ORIGINAL_LINKED = True") < body(collector,"preserve_original").indexOf("(OUTPUT / ZIP_FALLBACK).unlink()"));
  check("no-duplicate239-or423-copy", !body(collector,"preserve_current").includes('copy_exact(TMP, published.name') &&
        !body(collector,"preserve_original").includes('prefix = "original/original239/"'));
  check("unknown-current-acquisition-remains-null-until-observed", collector.includes("CURRENT247_ACQUISITIONS = None") &&
        cm.includes('"current247_acquisitions": CURRENT247_ACQUISITIONS'));
  has(collector,[
      "MAX_RAW_FILE = 32 * 1024 * 1024", "MAX_RAW_TOTAL = 64 * 1024 * 1024", "RAW_CHUNK = 49152",
      'FALLBACK_BYTES <= 2 * 1024 * 1024',
      '"native_acceptance_claimed_by_collector": False'
    ],"preserved-visibility-failure-limits");
  check("collector-has-no-network-or-proof-entry", !/urlopen|subprocess\.|Popen\(|verify\.py.*--changed/.test(collector));
  check("owned-original247-output-prefix-once", carrier.output_prefix === "original/original247/");
  const oldSparse = input.baseline_workflow.text.split("          sparse-checkout: |\n")[1].split("      - name:")[0];
  const newSparse = workflow.split("          sparse-checkout: |\n")[1].split("      - name:")[0];
  check("sparse-checkout-byte-exact", oldSparse === newSparse);
  const patterns = newSparse.trimEnd().split("\n").map(s=>s.trim());
  const covered = path => patterns.some(p => p === "**/AGENTS.md" ? path === "AGENTS.md" || path.endsWith("/AGENTS.md") :
      p.endsWith("/") ? path.startsWith(p.slice(1)) : path === p.slice(1));
  check("all170-source-routes-covered", input.path_closure.paths.length === 170 &&
        input.path_closure.paths.includes(manifest.supplier_central_owner.path) &&
        input.path_closure.paths.every(covered));
  check("all22-ancestor-instruction-routes-covered", input.path_closure.ancestor_instruction_paths.length === 22 &&
        input.path_closure.ancestor_instruction_paths.every(covered));
  check("all24-sparse-patterns", patterns.length === 24 && eq(patterns,input.path_closure.sparse_patterns));
  for (const [name,src] of [["preflight",preflight],["workflow",workflow]]) {
    has(src,[
       '["original239_acquisitions"] == 0',
       '["current247_acquisitions"] == 1',
       "17912231020",
       "d3a1649978f0afca30ead04b031c5ae56405f620"
      ],"frontend247-binding:"+name);
  }
  check("preflight-exact12-activation-paths-preserved", preflight.includes("assert len(exact_paths) == 12") &&
        preflight.includes('old_manifest["base_commit"] is None') &&
        preflight.includes('changed == exact_paths'));
  check("workflow-only-new247-fetch-path", workflow.includes("/fetch_original247.py") &&
        !workflow.includes("/fetch_original239.py"));
  has(workflow,[
      "fetch-depth: 2", "timeout-minutes: 60", "timeout 300 python3 -B",
      "timeout 1800 python3 -B tools/verify.py", "timeout 900 python3 -B",
      "ulimit -v 8388608", "ulimit -t 1800", 'LEAN_NUM_THREADS: "1"',
      "if: always()", "include-hidden-files: true"
    ],"unchanged-runtime-resources-and-custody");
  check("same-existing-supplier-seven-products-and-foundation", body(core,"validate_supplier_before_install") ===
        body(old["restore_inputs.py"].text,"validate_supplier_before_install"));
  check("same-original239-and423-native-guards", body(core,"validate_current_canonical") ===
        body(old["restore_inputs.py"].text,"validate_current_canonical") &&
        body(core,"validate_full_imported") === body(old["restore_inputs.py"].text,"validate_full_imported"));
  check("same-public-source-closure-and-full-result-types", eq(manifest.source_graph,baselineManifest.source_graph) &&
        eq(manifest.audit_public_types,baselineManifest.audit_public_types) &&
        eq(manifest.audit_result_types,baselineManifest.audit_result_types) &&
        eq(manifest.full_support_literals,baselineManifest.full_support_literals));
  return {
    schema:"p196-native9-original247-author-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NO_RUNTIME_EXECUTION",
    passed:checks.length, checks,
    whole_file_pairs:8, literal_stages:67, literal_positions:69,
    source_scope:{targets:9,FIRSTs:9,full_endpoints:11,full_arguments:120,parent_products:441,
                  supplier_products:7,before_products:448,final_products:511},
    carrier_scope:{artifact:17912231020,payloads:22818,total_files:22819,missing:518,
                   nested_original239_files:22643,original239_acquisitions:0,current247_acquisitions:1},
    current_runtime_authority:manifest.current_runtime_authority,
    limitation:"These checks inspect complete immutable source text, literal inverses, exact interfaces and the saved original log. They do not execute Python, Lean, a controller, filesystem restoration, or a provider request."
  };
}
if (typeof module !== "undefined") module.exports = {verifyNativeNine247};
