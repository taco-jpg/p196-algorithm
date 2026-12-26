function verifyOneTenThreePacket(input, hashText) {
  const checks = [];
  function check(name, condition) {
    checks.push({name, pass: !!condition});
    if (!condition) throw new Error("Failed: " + name);
  }
  const {source, audit, baseline, foundation, priorReview, expected} = input;
  const moduleName = expected.module;
  const endpoints = expected.endpoints;
  for (const key of ["source", "audit", "baseline", "foundation", "priorReview"]) {
    const text = input[key];
    const h = hashText(text);
    check(key + " exact byte count", h.bytes === expected.identities[key].bytes);
    check(key + " exact SHA256", h.sha256 === expected.identities[key].sha256);
    check(key + " exact Git identity", h.git_blob === expected.identities[key].git_blob);
  }
  function commands(text) {
    return Array.from(text.matchAll(/^#print axioms (.+)$/gm), m => m[1]);
  }
  check("Foundation-only source import",
    JSON.stringify(source.match(/^import .+$/gm)) === JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
  check("audit imports the current module",
    JSON.stringify(audit.match(/^import .+$/gm)) === JSON.stringify(["import " + moduleName]));
  check("two ordered public endpoints",
    JSON.stringify(Array.from(source.matchAll(/^theorem (\w+)/gm), m => moduleName + "." + m[1])) === JSON.stringify(endpoints));
  check("source commands are the ordered full FQNs", JSON.stringify(commands(source)) === JSON.stringify(endpoints));
  check("audit commands are the ordered full FQNs", JSON.stringify(commands(audit)) === JSON.stringify(endpoints));
  check("resource options copied exactly",
    JSON.stringify(source.match(/^set_option .+$/gm)) === JSON.stringify(baseline.match(/^set_option .+$/gm)));
  check("audit resource options match source",
    JSON.stringify(audit.match(/^set_option .+$/gm)) === JSON.stringify(source.match(/^set_option .+$/gm)));
  check("no hole, native decision or new axiom declaration",
    !/\b(sorry|admit|native_decide)\b|^axiom\s|^unsafe\s/m.test(source));
  check("three-column literal prefix",
    source.includes("def forbiddenPrefix : Nat → Nat\n  | 0 => 1\n  | 1 => 10\n  | 2 => 3\n  | _ => 0"));
  const auditTypes = Array.from(audit.matchAll(/^example([\s\S]*?) := by/gm), m => m[1].trim());
  check("exactly two full imported audit examples", auditTypes.length === 2);
  for (let i = 0; i < endpoints.length; i++) {
    const shortName = endpoints[i].slice(moduleName.length + 1);
    const start = source.indexOf("theorem " + shortName) + ("theorem " + shortName).length;
    const end = source.indexOf(" := by", start);
    const type = source.slice(start, end).trim();
    check("full source type " + shortName, type === expected.types[endpoints[i]]);
    check("full imported audit type " + shortName, auditTypes[i] === type);
  }
  check("generic five-argument application", audit.includes(endpoints[0] + " p L ha hL hp"));
  check("actual six-argument application", audit.includes(endpoints[1] + " k d W hc hW hp"));
  check("generic width guard retained", expected.types[endpoints[0]].includes("(hL : 3 ≤ L)"));
  check("actual width guard retained", expected.types[endpoints[1]].includes("(hW : 4 ≤ W)"));
  check("canonical equality helper copied byte-for-byte", source.includes(expected.sameCanonicalHelper) && baseline.includes(expected.sameCanonicalHelper));
  let transformed = expected.baselineActualBlock;
  for (const patch of expected.actualPatches) {
    check("actual wrapper patch exists: " + patch.before, transformed.split(patch.before).length - 1 === patch.count);
    transformed = transformed.split(patch.before).join(patch.after);
  }
  check("whole actual wrapper equals the explicit transformed baseline", source.includes(transformed + "\n"));
  let inverse = transformed;
  for (const patch of expected.actualPatches.slice().reverse()) {
    inverse = inverse.split(patch.after).join(patch.before);
  }
  check("whole actual wrapper inverse restores the baseline", inverse === expected.baselineActualBlock);
  const prior = JSON.parse(priorReview);
  check("genuine baseline review names exact accepted source pair", prior.reviewed_commit === expected.baselineCommit);
  check("genuine baseline source review status", prior.status === "SOURCE_API_PASS_NATIVE_PENDING");
  check("canonical transport uses representation_next", transformed.includes("representation_next (orbit 196 k) e p L hprev"));
  check("initial-width proof reuses numeric196_width_bounds", transformed.includes("DecimalWidthGrowth.numeric196_width_bounds 0"));
  check("canonical width equality preserved", transformed.includes("have hwidth : W = nextWidth p L"));
  check("same-row digit equality preserved", transformed.includes("same_canonical_columns (step (orbit 196 k)) d f"));
  check("both clock cases covered from the actual carry bound",
    source.includes("by_cases hng : carry p L = 0") &&
    source.includes("have hg : carry p L = 1 := by omega"));
  check("growth uses actual reflected carry transition at column one",
    source.includes("(folded_carry_transition p L 1 (by omega) ha.2.2.2.1).2"));
  check("subtraction normalization is explicit",
    source.includes("have hindex : L - 1 - 1 = L - 2 := by omega"));
  check("second reflected output uses the same actual inner carry",
    source.includes("extended p L (L - 2) = (18 + carry p (L - 2)) % 10"));
  check("seven private theorem boundaries", (source.match(/^private theorem /gm) || []).length === 7);
  check("source explicitly limits mathematical scope", source.includes("not a generic nine-history exclusion"));
  return {checks_passed: checks.length, checks_failed: 0, checks};
}

