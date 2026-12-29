function validateQ1315SourcePacket(input, hash) {
  const rows = [];
  function check(name, ok, evidence) {
    if (!ok) throw new Error(name);
    rows.push({name, pass: true, evidence});
  }
  function sameId(a, b) {
    return a.bytes === b.bytes && a.sha256 === b.sha256 && a.git_blob === b.git_blob;
  }
  const api = JSON.parse(input.api_text);
  const project = JSON.parse(input.project_text);
  const standard = JSON.parse(input.standard_text);
  const core = JSON.parse(input.core_text);
  const inverse = JSON.parse(input.inverse_text);
  const source = input.source_text;
  check("subject full text", api.subject.full_text === source, api.subject.identity);
  check("subject identity", sameId(hash.id(source), api.subject.identity), api.subject.identity);
  check("project component identity", sameId(hash.id(input.project_text), api.complete_project_source_bank), api.complete_project_source_bank);
  check("standard component identity", sameId(hash.id(input.standard_text), api.complete_standard_source_bank), api.complete_standard_source_bank);
  check("catalog identity", sameId(hash.id(input.core_text), api.current_catalog), api.current_catalog);
  check("catalog927", core.accepted_count === 927 && core.pairs.length === 927, 927);
  check("inverse identity", sameId(hash.id(input.inverse_text), api.namespace_inverse), api.namespace_inverse);
  check("project subject identity", sameId(project.subject.identity, api.subject.identity), project.subject.identity);
  check("project subject text", project.subject.full_text === source, source.length);
  const suppliers = new Map();
  for (const s of project.complete_supplier_sources) {
    check("unique supplier " + s.module, !suppliers.has(s.module), s.identity);
    suppliers.set(s.module, s);
    check("full supplier bytes " + s.module, sameId(hash.id(s.full_text), s.identity), s.identity);
    const accepted = core.pairs.filter(p => p.module === s.module);
    check("exact accepted tuple " + s.module, accepted.length === 1 && accepted[0].source_sha256 === s.identity.sha256, accepted[0]);
  }
  check("supplier count", suppliers.size === 35, suppliers.size);
  for (const c of api.project_contracts) {
    const s = suppliers.get(c.module);
    check("literal project contract " + c.module + "." + c.name, !!s && s.full_text.includes(c.text), c.source);
  }
  const std = new Map();
  for (const s of standard.sources) {
    std.set(s.path, s);
    check("full standard bytes " + s.path, sameId(hash.id(s.text), s.identity), s.identity);
  }
  check("standard owner count", std.size === 8, std.size);
  for (const c of api.standard_contracts) {
    const owner = std.get(c.path);
    check("literal standard contract " + c.name, !!owner && owner.text.includes(c.text), c.source);
  }
  for (const d of api.subject_declarations) {
    check("subject declaration " + d.name, source.slice(d.offset, d.offset + d.text.length) === d.text, {kind:d.kind, offset:d.offset});
  }
  const bodies = [...source.matchAll(/^theorem (\w+)/gm)].map(x => x[1]);
  const audits = [...source.matchAll(/^#print axioms (.+)$/gm)].map(x => x[1].split(".").at(-1));
  check("three theorem bodies", bodies.length === 3, bodies);
  check("three exact ordered audits", JSON.stringify(bodies) === JSON.stringify(audits), audits);
  check("subject declarations", api.subject_declarations.length === 11, api.subject_declarations.length);
  check("exact direct imports", JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1])) === JSON.stringify(api.direct_imports), api.direct_imports);
  for (const name of api.direct_imports) check("complete direct import " + name, suppliers.has(name), suppliers.get(name).identity);
  check("no unadmitted proof shortcut", !/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(source), "source tokens only");
  check("fixed resources", source.includes("set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"), api.limits);
  check("no new induction", !/\binduction\b/.test(source), "accepted scalar and membership consumed");
  check("defining namespace explicit", source.includes("open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates"), "Terminal16State owner");
  check("same original source row", source.includes("phaseThirteenRowImage (PhaseThirteenTargetEndpoint Q k)"), "accepted918 original0/0 row");
  check("target scalar only", source.includes("def phaseFifteenSeededReverseEndpoint (B : List Nat) (k : Nat) : Nat :=") &&
      !/def PhaseFifteen.*Endpoint.*: EndpointRow/.test(source), "no invented target image port");
  check("full original phase14 map", source.includes("paddedScan (Q 14) 0 0 (7+exitCarry (Q 14).reverse 0) 8=(11::B)++[16]"), "outer0/reflected0/base7/terminal8/suffix16");
  check("image prefix supplier", source.includes("aligned_take_same_suffix_port (Q 13) 0 0 k hk"), "accepted844");
  check("residual supplier", source.includes("have hCut0 := padded_scan_append_drop"), "accepted845");
  check("boundary supplier", source.includes("have hConstraints := padded_terminal_eight_endpoint_constraints"), "accepted848");
  check("actual bounded B projection", source.includes("have hB : bounded B := hTrace.2.1.1"), "full HeadTrace/SixteenTrace owners retained");
  check("actual B reverse projection", source.includes("have hBReverse : exitCarry B.reverse 1=1 := hTrace.2.1.2.2.2.2.1"), "fifth SixteenTrace field");
  check("original source terminal retained", source.includes("source_terminal := hTerminal13"), "Q13+[4,10], state2");
  check("original same B terminal retained", source.includes("tail_terminal := hBTerminal"), "B,state4");
  check("whole seeded terminal", source.includes("whole_target_terminal := hWholeTerminal"), "(11::B),state7");
  check("guarded residual", source.includes("have hResidualState :\n      (PhaseThirteenTargetEndpoint Q k).2.2≤"), "no unguarded natural subtraction");
  check("successor offset", source.includes("∀ m : Nat, k=m+1 →\n      m≤B.length ∧") &&
      source.includes("(11::B).drop k=B.drop m"), "same residual and seed shift");
  check("zero boundary retained", source.includes("zero_cut := hZero"), "source0, inlet0, pad7+image, target1");
  check("full boundary retained", source.includes("full_cut := hFull") &&
      source.includes("complete_cut_endpoint_inlets (Q 13) 0 0 0"), "source0/0, target1, sum8");
  check("independent n k closing header", source.includes("(B : List Nat) (n k : Nat)\n    (hWhole : ClosingOpeningWholeState Q B n)"), "no n=k premise");
  check("independent n m annotated header", source.includes("(B : List Nat) (n m : Nat)\n    (hWhole : ClosingOpeningWholeState Q B n)"), "no n=m premise");
  check("whole parent first generic closing", source.includes("exact ⟨hWhole,(phase13_seeded_phase15_endpoint_compatibility Q B k hState hk).2⟩"), "literal whole parent");
  check("whole parent first annotated closing", source.includes("exact ⟨hWhole,hSeeded,hData,hCanonical⟩"), "literal whole parent");
  check("original two seeds", source.includes("invWithPorts (11::B.take m) [2] 0 0 7 ++\n          invWithPorts (11::B.take m) [6] 0 0 7"), "accepted811");
  check("existing seeded suppliers", source.includes("phase12_phase14_predecessor_prefix Q B m hState hm") &&
      source.includes("phase13_phase15_carry_annotated_prefix Q B m hOrdinary") &&
      source.includes("phase13_phase15_seeded_carry_annotated_prefix Q B m hAnnotated"), "accepted792/810/811");
  check("namespace full before identity", sameId(hash.id(inverse.before.full_text), inverse.before.identity), inverse.before.identity);
  check("namespace full after identity", sameId(hash.id(inverse.after.full_text), inverse.after.identity), inverse.after.identity);
  check("namespace current text", inverse.after.full_text === source, inverse.after.identity);
  check("one namespace edit", inverse.edits.length === 1, inverse.edits);
  const e = inverse.edits[0];
  check("exact forward namespace delta", inverse.before.full_text.split(e.old).length === 2 &&
      inverse.before.full_text.replace(e.old,e.new) === source, e);
  check("exact inverse namespace delta", source.split(e.new).length === 2 &&
      source.replace(e.new,e.old) === inverse.before.full_text, e);
  check("proof prefix byte preservation", inverse.before.full_text.slice(inverse.before.full_text.indexOf("namespace PhaseThirteenFifteenEndpointCompatibility")) ===
      source.slice(source.indexOf("namespace PhaseThirteenFifteenEndpointCompatibility")), "all declarations/proofs/audits literal");
  check("no subject action recorded", Object.values(api.actions).every(v=>v===0), api.actions);
  check("native pending qualification", api.status === "SOURCE_ONLY_NATIVE_PENDING", api.status);
  return {schema:"cap-q1315-static-source-api-validation-v1",status:"PASS",checks:rows.length,results:rows,
    qualification:"Static text/identity/API validation only. No subject, scalar, inverse, checker, predicate, Lean, native, kernel or accepted proof was executed.",
    subject:api.subject.identity,catalog:api.current_catalog};
}
