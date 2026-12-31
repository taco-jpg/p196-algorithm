function checkFinitePredecessor(input, H, parseSimpleLean) {
  const checks = [];
  const check = (name, ok, details = null) => checks.push({ name, pass: !!ok, details });
  const eq = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const samePin = (a, b) => !!a && !!b && a.git_blob === b.git_blob &&
    a.bytes === b.bytes && a.sha256 === b.sha256;
  const mod = "P196.OriginalArithmeticGuard.FinitePredecessorCoverage";
  check("source exact immutable identity", samePin(H.textPin(input.source), input.source_pin));
  check("driver exact immutable identity", samePin(H.textPin(input.driver), input.driver_pin));
  check("sole direct import is qualified Core",
    eq(input.source.split("\n").filter(x => x.startsWith("import ")),
      ["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]));
  check("no proof escape or source computation command",
    !/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|#eval/.test(input.source));
  check("driver noncomputable scope retained", input.driver.includes("noncomputable section\n"));
  check("universe-polymorphic statement retained", input.source.includes("universe u\n"));
  const ds = parseSimpleLean(input.source, mod, H).map(d => {
    const cut = d.full_declaration.indexOf("\n\nend " + mod);
    if (cut >= 0) {
      d.full_declaration = d.full_declaration.slice(0, cut);
      d.source_end_utf16 = d.source_start_utf16 + d.full_declaration.length;
      d.declaration_identity = H.textPin(d.full_declaration);
    }
    return d;
  });
  check("ten complete public declarations", ds.length === 10 && ds.every(d => d.visibility === "public"));
  check("one definition and nine theorems", ds.filter(d => d.kind === "def").length === 1 &&
    ds.filter(d => d.kind === "theorem").length === 9);
  const exampleCount = (input.driver.match(/^example /gm) || []).length;
  check("ten imported complete type examples", exampleCount === 10);
  for (const d of ds) {
    check(d.name + " header", eq(d.full_header, input.declarations.find(x => x.name === d.name)?.full_header));
    check(d.name + " complete type", eq(d.full_type, input.declarations.find(x => x.name === d.name)?.full_type));
    check(d.name + " exact body extent",
      input.source.slice(d.source_start_utf16, d.source_end_utf16) === d.full_declaration);
    check(d.name + " body identity", samePin(H.textPin(d.full_declaration), d.declaration_identity));
    const example = "example " + d.binders + " :\n    " + d.return_type + " :=\n  " +
      d.qualified_name + (d.explicit_arguments.length ? " " + d.explicit_arguments.join(" ") : "") + "\n";
    check(d.name + " complete imported example", input.driver.includes(example));
  }
  const labels = ds.filter(d => d.kind === "theorem").map(d => d.qualified_name);
  const audits = s => s.split("\n").filter(x => x.startsWith("#print axioms ")).map(x => x.slice(14));
  check("source nine ordered audit labels", eq(audits(input.source), labels));
  check("driver nine ordered audit labels", eq(audits(input.driver), labels));
  const byName = Object.fromEntries(ds.map(d => [d.name, d]));
  check("qualified pigeonhole bound invoked literally",
    byName.bounded_finite_return.full_declaration.includes(
      "Agent104.DFASafety.FinitePrefixCertificate.fin_injective_le\n        (n + 1) n"));
  check("period upper bound is explicit",
    byName.bounded_period.return_type.includes("0 < p ∧ p ≤ n ∧ iterate F p (points i) = points i"));
  check("permutation has both inverse laws",
    byName.predecessor_coverage_permutation.return_type.includes("back (forward i) = i") &&
    byName.predecessor_coverage_permutation.return_type.includes("forward (back j) = j"));
  check("outgoing closure is not assumed",
    !byName.predecessor_coverage_permutation.binders.includes("F (points i) = points (forward"));
  check("cover retains exact predecessor direction",
    byName.predecessor_coverage_permutation.binders.includes("∀ j, ∃ i, F (points i) = points j"));
  check("whole-image injection is only restricted to indexed points",
    byName.restriction_injective.return_type === "∀ i j, F (points i) = F (points j) → i = j");
  check("empty family needs no positivity premise",
    !/\(hn\s*:|\(hnpos\s*:/.test(input.source));
  check("exact Core source identity", samePin(H.textPin(input.core), input.contract.source));
  check("exact old helper header", input.core.slice(input.contract.source_start_utf16,
    input.contract.source_start_utf16 + input.contract.full_header.length) === input.contract.full_header);
  check("exact old helper complete body", input.core.slice(input.contract.source_start_utf16,
    input.contract.source_end_utf16) === input.contract.full_declaration);
  check("old helper original source PASS", input.core_receipt.status === "PASS" &&
    input.core_receipt.exit_code === 0);
  check("old helper original qualification PASS", input.core_qualified.status === "PASS" &&
    input.core_qualified.usable_fresh_object === true);
  check("old helper exact source receipt", samePin(input.core_receipt.source, input.contract.source));
  check("old helper object receipt", samePin(input.core_receipt.candidate_object, input.core_object));
  check("old helper original full-type audit PASS", input.core_qualified.imported_type_audit.status === "PASS" &&
    input.core_qualified.imported_type_audit.public_type_count === 19);
  const qa = input.core_qualified.imported_type_audit.printed_axioms.find(x =>
    x.declaration === input.contract.qualified_name);
  check("old helper qualified named axioms", !!qa && eq(qa.axioms, ["propext", "Classical.choice", "Quot.sound"]));
  const order = input.readiness.topological_order;
  check("minimal seven qualified providers", input.readiness.providers.length === 7);
  check("new source last in eight-module order", order.length === 8 && order[7] === mod);
  check("new source remains uninvoked", input.readiness.subject.native_status === "UNINVOKED" &&
    input.readiness.subject.object === null);
  const names = new Set(input.readiness.providers.map(x => x.module));
  for (const p of input.readiness.providers) {
    const whole = input.base_closure.nodes[p.whole_source_reference.path[1]];
    const row = input.cache.native_restored_rows[p.current_authority_reference.path[1]];
    check(p.module + " whole source", samePin(H.textPin(whole.source_text), p.source));
    check(p.module + " exact source row", samePin(p.source, row.source));
    check(p.module + " exact object row", samePin(p.object, row.object));
    check(p.module + " literal imports", eq(p.imports, whole.imports));
    check(p.module + " ready status", p.status === "ACTUAL_QUALIFIED_PROVIDER");
    check(p.module + " imports precede", p.imports.filter(x => x.startsWith("P196.")).every(x =>
      names.has(x) && order.indexOf(x) < order.indexOf(p.module)));
  }
  check("qualified object bytes", input.readiness.providers.reduce((s, x) => s + x.object.bytes, 0) === 18029184);
  check("execution counters remain zero", Object.values(input.readiness.execution).every(x => x === 0));
  return { schema: "P196_FINITE_PREDECESSOR_COVERAGE_STATIC_CHECKS_V1", kind: "STATIC_TEXT_AND_AUTHORITY_ONLY",
    total: checks.length, passed: checks.filter(x => x.pass).length,
    failed: checks.filter(x => !x.pass).length, checks, lean_execution: false };
}
