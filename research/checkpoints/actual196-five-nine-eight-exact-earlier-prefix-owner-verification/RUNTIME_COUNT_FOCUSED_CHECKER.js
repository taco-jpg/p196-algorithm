function reviewRuntimeCountCorrection(I) {
  const rows = [];
  const add = (name, pass) => rows.push({name, pass: !!pass});
  const standard = JSON.parse(I.runtime.body).files;
  const template = JSON.parse(I.template.body);
  const begin = 'standard_pins = unique_json(pins_raw)["files"]';
  const end = '        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]';
  const span = text => {
    const a = text.indexOf(begin), b = text.indexOf(end, a);
    if (a < 0 || b < 0 || text.indexOf(begin, a + 1) >= 0) throw Error("runtime span cardinality");
    return text.slice(a, b);
  };
  const current = span(I.runner.body), old = span(I.baseline.body);
  const additional = 'for path in (lean, checker, toolchain / "lib/lean/libleanshared.so",\n                     toolchain / "lib/lean/libleanshared_1.so", toolchain / "lib/lean/libInit_shared.so"):\n            observed_runtime.append({"path": str(path), **fingerprint(path)})';
  add("standard-library inventory is exactly 1471 distinct paths",
    Array.isArray(standard) && standard.length === 1471 && new Set(standard.map(x => x.path)).size === 1471);
  add("unchanged runtime binding body appends the five exact executable/shared-library records",
    current === old && current.split(additional).length === 2 &&
    current.includes('self.report["runtime_inputs"] = len(observed_runtime)'));
  add("template and descriptor distinguish 1471 standard records from 1476 total runtime bindings",
    template.fresh_runtime.standard_files === standard.length &&
    template.fresh_runtime.total_expected_bindings === standard.length + 5 &&
    I.descriptor.closure.runtime_bindings === standard.length + 5);
  return {
    schema: "p196-independent-runtime-inventory-selector-correction-v1",
    initial_failed_selector: "runtime binding inventory",
    initial_incorrect_expected_standard_count: 1476,
    actual_standard_count: standard.length,
    extra_executable_and_shared_library_bindings: 5,
    actual_total: standard.length + 5,
    reviewer_only_correction: true,
    candidate_edits: 0,
    retained_initial_passes: 113,
    whole_initial_suite_repeated: false,
    total: rows.length,
    passed: rows.filter(x => x.pass).length,
    all_pass: rows.every(x => x.pass),
    comparisons: rows
  };
}
