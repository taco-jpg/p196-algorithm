// Read-only source/header checks. No Lean process, network, provider, or mutation.
function verifyPhysicalElevenBindings(source, audit, original, digest) {
  const failures = [];
  const check = (label, ok) => { if (!ok) failures.push(label); };
  const pin = text => ({bytes: digest.utf8(text).length, sha256: digest.sha256(digest.utf8(text))});
  const extract = (text, marker, stop) => {
    const i = text.indexOf(marker);
    if (i < 0 || text.indexOf(marker, i + marker.length) >= 0) throw new Error("ambiguous declaration: " + marker);
    const j = text.indexOf(stop, i + marker.length);
    if (j < 0) throw new Error("missing declaration terminator");
    return text.slice(i + marker.length, j);
  };
  const current = extract(source, "theorem nine_step_fourth_pair_eleven_support\n", " := by");
  const previous = extract(original, "theorem nine_step_fourth_pair_support\n", " := by");
  const imported = extract(audit, "\nexample\n", " :=");
  const premises = type => {
    const marker = "      (iterPairs s L 9).2 i ≤ 9) :\n";
    const i = type.indexOf(marker);
    if (i < 0) throw new Error("missing full terminal premise");
    return type.slice(0, i + marker.length);
  };
  const sp = pin(source), ap = pin(audit), tp = pin(current), pp = pin(premises(current));
  check("source_pin", sp.bytes === 20351 && sp.sha256 === "b65c0755f6b1d6cdae95b9840fbea1d719778ff65abaa0d27deb4a04f89418a3");
  check("audit_pin", ap.bytes === 1532 && ap.sha256 === "92d1b2cf91b3046d75dbb1cd99ecacfbcf343a04093ef96c884aa2c9bd5f815f");
  check("source_audit_complete_type", current === imported);
  check("public_type_pin", tp.bytes === 898 && tp.sha256 === "831d0cf0727fef54966cf8fd24f4bb970368257d3c49311780d756729a5669bf");
  check("all_original_premises", premises(current) === premises(previous));
  check("premise_pin", pp.bytes === 579 && pp.sha256 === "40645dcf0743f5edd709322f7ee249952e220e870eb83b654b7ea248658a8c23");
  const imports = [...source.matchAll(/^import (.+)$/gm)].map(m => m[1]);
  check("direct_imports", JSON.stringify(imports) === JSON.stringify([
    "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical",
    "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical",
    "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic"
  ]));
  const expected = "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical.nine_step_fourth_pair_eleven_support";
  const queries = text => [...text.matchAll(/^#print axioms (.+)$/gm)].map(m => m[1]);
  check("source_query", JSON.stringify(queries(source)) === JSON.stringify([expected]));
  check("audit_query", JSON.stringify(queries(audit)) === JSON.stringify([expected]));
  check("no_forbidden_directives", !/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/^#print axioms .+$/gm, "")));
  return {status: failures.length ? "FAIL" : "PASS", checks: 10, failures, source: sp, audit: ap, full_type: tp, premises: pp};
}
