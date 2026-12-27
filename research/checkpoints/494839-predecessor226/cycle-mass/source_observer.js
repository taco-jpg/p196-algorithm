function inspectCycleMassSource(source, api, pin) {
  const records = [];
  const check = (id, ok, evidence) => records.push({id, pass: !!ok, evidence});
  check("whole-subject-three-pins", ["git_blob", "bytes", "sha256"].every(k => pin(source)[k] === api.subject[k]), api.subject);
  check("no-source-axiom-or-proof-shortcut",
    !/^\s*(?:axiom|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(source),
    "Word-boundary matching; no Lean or finite predicate invocation.");
  check("single-accepted-local-mass-import",
    source.match(/^import .+$/gm).join("\n") === "import P196.W20ScalarT240.Mass",
    source.match(/^import .+$/gm));
  check("whole-actual-carry-source",
    source.includes("edgeCarryMass t (rows.getD (t % 240) [])"),
    "Actual full row at the same temporal phase.");
  check("no-eighty-step-identification",
    !/rowMass rows (?:80|160)\s*=/.test(source),
    "Only the genuine 240-to-0 closing identity is used.");
  check("fixed-twenty-seven-retained",
    source.includes("total (rowMass rows) 240 + 27"),
    "Boundary credit minus debit remains in the statement.");
  check("explicit-native-pending-source-comment",
    source.includes("remain native pending"),
    "Source-only certificate; no compiler claim.");
  return {schema:"p196-cycle-mass-source-observer-supplement-v1",
    checks:records.length, failures:records.filter(r=>!r.pass).length, records,
    subject:api.subject, native_invocations:0, physical_queries:0};
}
