function validateActual196Canonical111Source(input, identity) {
  const { source, audit, canonicalSource, canonicalAudit, head74Source,
    head74Review, canonicalReview, foundationSource, sourceReadback,
    auditReadback, expectedSource, expectedAudit } = input;
  const module = "P196.Actual196NongrowthAdjacency.OuterElevenNineActual196FifthTuple";
  const endpoint = "actual196_nine_step_surviving_fifth_tuple_cover";
  const full = module + "." + endpoint;
  const oldName = "canonical_nine_step_surviving_fifth_tuple_cover";
  const checks = [];
  const check = (name, ok, detail) => {
    checks.push({ name, pass: !!ok, detail: detail || null });
    if (!ok) throw new Error(name);
  };
  const theoremType = (text, name) => {
    const marker = "theorem " + name;
    const i = text.indexOf(marker);
    if (i < 0) throw new Error("missing theorem " + name);
    const j = text.indexOf(" := by", i);
    if (j < 0) throw new Error("missing proof boundary " + name);
    return text.slice(i + marker.length, j);
  };
  const exampleType = text => {
    const i = text.indexOf("\nexample");
    const j = text.indexOf(" := by", i);
    if (i < 0 || j < 0) throw new Error("missing imported full example");
    return text.slice(i + "\nexample".length, j);
  };
  const type = theoremType(source, endpoint);
  const auditType = exampleType(audit);
  const oldType = theoremType(canonicalSource, oldName);
  const oldAuditType = exampleType(canonicalAudit);
  const proof = source.slice(source.indexOf(" := by", source.indexOf("theorem " + endpoint)) + 6,
    source.indexOf("\n#print axioms"));
  const imports = source.match(/^import .+$/gm) || [];
  const oldConclusion = oldType.slice(oldType.indexOf("\n    (columnSum", oldType.indexOf("(hterminal")));
  const conclusion = type.slice(type.indexOf("\n    (columnSum", type.indexOf("5 ≤ W 0 ∧")));
  const oldClockHeads = oldType.slice(oldType.indexOf("    (hclock :"), oldType.indexOf("    (hthird :"));
  const clockHeads = type.slice(type.indexOf("    (hclock :"), type.indexOf("    (hterminal :"));
  const oldTerminal = oldType.slice(oldType.indexOf("    (hterminal :"), oldType.indexOf("\n    (columnSum", oldType.indexOf("(hterminal")));
  const terminal = type.slice(type.indexOf("    (hterminal :"), type.indexOf("\n    5 ≤ W 0 ∧"));
  const list = conclusion.slice(conclusion.indexOf("    (["));
  const options = text => text.match(/^set_option .+$/gm) || [];
  check("source UTF-8 size/SHA256/Git identity", JSON.stringify(identity(source)) === JSON.stringify(expectedSource));
  check("audit UTF-8 size/SHA256/Git identity", JSON.stringify(identity(audit)) === JSON.stringify(expectedAudit));
  check("complete source remote readback", sourceReadback.content === source && sourceReadback.sha === expectedSource.git_blob_sha1);
  check("complete audit remote readback", auditReadback.content === audit && auditReadback.sha === expectedAudit.git_blob_sha1);
  check("exact two existing imports", JSON.stringify(imports) === JSON.stringify([
    "import P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport",
    "import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleCanonical"]));
  check("one public theorem, no extra definitions", (source.match(/^theorem /gm) || []).length === 1 &&
    !/^(?:private\s+)?(?:def|abbrev|structure|inductive|axiom)\b/m.test(source));
  check("exact namespace", source.includes("namespace " + module + "\n") && source.endsWith("end " + module + "\n"));
  check("unchanged source options", JSON.stringify(options(source)) === JSON.stringify(options(canonicalSource)));
  check("audit options match source", JSON.stringify(options(audit)) === JSON.stringify(options(source)));
  check("full public/imported type byte equality", type === auditType);
  check("original canonical full audit equality retained", oldType === oldAuditType);
  check("data parameters T D W unchanged within new type", type.startsWith("\n    (T : Nat) (D : Nat → Nat → Nat) (W : Nat → Nat)\n"));
  check("explicit time bound12", type.includes("    (hT : 12 ≤ T)\n"));
  check("same absolute canonical history", type.includes(
    "    (hcanonical : ∀ k : Fin 10,\n      Canonical (orbit 196 (T - 9 + k.val)) (D k.val) (W k.val))"));
  check("clock and seven heads copied literally", clockHeads === oldClockHeads);
  check("terminal premise copied literally", terminal === oldTerminal);
  check("no caller initial-width premise", !type.includes("(hL :") && !type.includes("(hwidth :"));
  check("no caller initial-third premise", !type.includes("(hthird :"));
  check("derived width5 in conclusion", type.includes("\n    5 ≤ W 0 ∧\n"));
  check("tuple order and complete111 membership literal preserved", conclusion === oldConclusion);
  check("literal111 inventory unchanged", (list.match(/^      \(\d+, \d+, \d+, \d+\),?$/gm) || []).length === 111,
    "Textual count only; no transition or candidate evaluation.");
  check("no added membership premise", (type.match(/ ∈/g) || []).length === 1);
  check("no proof hole or unchecked arithmetic primitive", !/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s|^#eval\b/m.test(source));
  check("same-row initial canonical instance", proof.includes(
    "have hc0 : Canonical (orbit 196 (T - 9)) (D 0) (W 0) :=\n    hcanonical ⟨0, by decide⟩"));
  check("same-row heads from supplied Fin0", proof.includes(
    "have h0 : columnSum (D 0) (W 0) 0 = 7 :=\n    (hheads ⟨0, by decide⟩).1") &&
    proof.includes("have h1 : columnSum (D 0) (W 0) 1 = 4 :=\n    (hheads ⟨0, by decide⟩).2"));
  check("Head74 call exact seven arguments", proof.includes(
    "OuterSevenFourThirdSupport.actual196_head74_third_support\n      (T - 9) (D 0) (W 0) ht hc0 h0 h1"));
  check("Head74 width and third both used", proof.includes("obtain ⟨hwidth, hthird⟩ :=") &&
    proof.includes("refine ⟨hwidth, ?_⟩") && proof.includes("hclock hheads hthird hterminal"));
  check("one exact orbit_add transport", (proof.match(/LychrelCertificates\.orbit_add/g) || []).length === 1 &&
    proof.includes("rw [← LychrelCertificates.orbit_add 196 (T - 9) k.val]\n    exact hcanonical k"));
  check("canonical provider exact nine arguments", proof.includes(
    "OuterElevenNineFifthTupleCanonical.canonical_nine_step_surviving_fifth_tuple_cover\n      (orbit 196 (T - 9)) D W hcanonical' hL hclock hheads hthird hterminal"));
  check("audit exact eight argument application", audit.includes(
    "exact " + full + "\n    T D W hT hcanonical hclock hheads hterminal"));
  check("source qualified axiom query", JSON.stringify(source.match(/^#print axioms .+$/gm)) === JSON.stringify(["#print axioms " + full]));
  check("audit qualified axiom query", JSON.stringify(audit.match(/^#print axioms .+$/gm)) === JSON.stringify(["#print axioms " + full]));
  check("Head74 source and genuine root review binding", head74Review.reviewed_commit === "504d9d302e1797146758dcceb954bb05c1871735" &&
    head74Review.source.sha256 === identity(head74Source).sha256 && head74Review.blockers.length === 0 &&
    head74Review.full_public_types["actual196_head74_third_support"] !== undefined ||
    head74Review.reviewed_commit === "504d9d302e1797146758dcceb954bb05c1871735" &&
    head74Review.source.sha256 === identity(head74Source).sha256 && head74Review.blockers.length === 0 &&
    Object.keys(head74Review.full_public_types).some(k => k.endsWith(".actual196_head74_third_support")));
  check("canonical source and genuine root review binding", canonicalReview.reviewed_commit === "b8a6c31c3ca2def4db43dad49d8110343eeb71c2" &&
    canonicalReview.source.sha256 === identity(canonicalSource).sha256 && canonicalReview.blockers.length === 0 &&
    canonicalReview.full_public_type.trim() === oldType.trim());
  check("pending direct-provider statuses preserved", head74Review.native_acceptance === false &&
    canonicalReview.native_acceptance === false);
  check("official accepted orbit_add signature matches rewrite", foundationSource.includes(
    "theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b := by"));
  check("first-hit supplier is not a new import or premise", !imports.some(x => /FirstHitReduction|ActualFirstHitStart|PrefixWidth/.test(x)) &&
    !type.includes("(hfirst"));
  return {
    schema: "p196-actual196-canonical111-source-static-validation-v1",
    status: "AUTHOR_STATIC_CHECKS_PASS_NATIVE_PENDING",
    checks_passed: checks.length, checks_failed: 0, checks,
    full_public_type: type, full_public_type_identity: identity(type),
    source: identity(source), audit: identity(audit),
    complete_membership_literal_identity: identity(conclusion),
    public_argument_count: 8,
    independent_source_review: null, native_acceptance: false,
    lean_compile: null, kernel_replay: null, axiom_result: null,
    native_calls: 0, accepted_proof_reruns: 0, enumerations: 0,
    original_payload_reads: 0
  };
}
