export function checkOriginalMotifPrefixCycle(raws, refs, textPin) {
  const checks = [];
  const check = (id, ok) => checks.push({ id, pass: Boolean(ok) });
  const ordered = x => Array.isArray(x) ? x.map(ordered) : (x !== null && typeof x === "object" ? Object.fromEntries(Object.keys(x).sort().map(k => [k, ordered(x[k])])) : x);
  const eq = (a, b) => JSON.stringify(ordered(a)) === JSON.stringify(ordered(b));
  for (const [name, ref] of Object.entries(refs)) {
    const got = textPin(raws[name]);
    check("identity:" + name + ":git", got.git_blob === ref.git_blob);
    check("identity:" + name + ":bytes", got.bytes === ref.bytes);
    check("identity:" + name + ":sha256", got.sha256 === ref.sha256);
  }
  const D = JSON.parse(raws.declarations);
  const T = JSON.parse(raws.types);
  const C = JSON.parse(raws.contracts);
  const S = JSON.parse(raws.sdk);
  const G = JSON.parse(raws.closure);
  const A = JSON.parse(raws.actual109);
  const R = JSON.parse(raws.reuse);
  const I = JSON.parse(raws.generalization);
  const J = JSON.parse(raws.generated_audits);
  const W = JSON.parse(raws.addition);
  const source = raws.source, driver = raws.driver;
  check("source:namespace", source.includes("namespace P196.OriginalMotifPrefixCycle"));
  check("source:exact-imports", eq([...source.matchAll(/^import (.+)$/gm)].map(x => x[1]),
    ["P196.OriginalMotifCertificate", "P196.CarrySwitchOriginalSixPrefixObstruction"]));
  const code = source.replace(/\/-[\s\S]*?-\//g, "").replace(/--[^\n]*/g, "");
  check("source:no-placeholder-or-evaluator", !/\b(sorry|axiom|admit|native_decide|by_contra|run_tac)\b/.test(code));
  check("carrier:exact-three-fields", source.includes(
    "structure MotifDynamics (p : Nat) where\n  frame : Fin p → Frame\n  next : Fin p → Fin p\n  edge : ∀ i, MotifEdge (frame i) (frame (next i))"));
  check("carrier:no-safety-projections", !code.includes(".safe_base") && !code.includes(".safety_loop"));
  check("carrier:accepted-projection", source.includes("⟨C.frame, C.next, C.edge⟩"));
  check("source:original-iteration", source.includes("CarryHistory.iterPairs_admissible q L t ha"));
  check("source:accepted-edge", source.includes("motif_edge_sound (C.edge"));
  check("source:prefix-room-before-suffix", source.includes("(f.left ++ motifPower f.motif (k + 1)).length"));
  check("source:three-copies", source.includes("certificateState C i 2 6"));
  check("source:existing-NoSix", source.includes("apply actual_no_six_return q L ha hL"));
  check("declarations:count", D.declarations.length === 12);
  for (const d of D.declarations) {
    check("decl:" + d.name + ":slice", source.slice(d.source_start_utf16, d.source_end_utf16) === d.full_declaration);
    check("decl:" + d.name + ":source", eq(d.source, refs.source));
    check("decl:" + d.name + ":header", d.full_declaration.startsWith(d.full_header));
    check("decl:" + d.name + ":header-hash", eq(textPin(d.full_header), d.header_identity));
    check("decl:" + d.name + ":declaration-hash", eq(textPin(d.full_declaration), d.declaration_identity));
  }
  check("types:count12", T.types.length === 12);
  check("types:examples12", [...driver.matchAll(/^example :/gm)].length === 12);
  check("types:five-audits", T.ordered_axiom_audits.length === 5);
  for (const t of T.types) {
    check("type:" + t.index + ":source", eq(t.source, refs.source));
    check("type:" + t.index + ":source-slice", source.slice(t.source_declaration_start_utf16, t.source_declaration_end_utf16) === t.full_declaration);
    check("type:" + t.index + ":driver", eq(t.driver, refs.driver));
    check("type:" + t.index + ":example-slice", driver.slice(t.driver_start_utf16, t.driver_end_utf16) === t.full_imported_example);
    check("type:" + t.index + ":example-hash", eq(textPin(t.full_imported_example), t.example_identity));
    check("type:" + t.index + ":qualified-term", t.full_imported_example.endsWith(t.qualified_name));
    check("type:" + t.index + ":complete-type", t.complete_imported_type.length > 0 && t.full_imported_example.includes(t.complete_imported_type));
    check("type:" + t.index + ":generated-owner", !t.generated_from_structure ||
      (t.source_declaration_name === "MotifDynamics" && t.full_declaration.includes("structure MotifDynamics")));
  }
  const sourceAudits = [...source.matchAll(/^#print axioms (\S+)$/gm)].map(x =>
    "P196.OriginalMotifPrefixCycle." + x[1]);
  const driverAudits = [...driver.matchAll(/^#print axioms (\S+)$/gm)].map(x => x[1]);
  check("audits:source-order", eq(sourceAudits, T.ordered_axiom_audits));
  check("audits:driver-order", eq(driverAudits, T.ordered_axiom_audits));
  check("types:full-driver", T.full_driver_utf8 === driver);
  check("contracts:count23", C.contracts.length === 23);
  const byModule = new Map(G.nodes.map(n => [n.module, n]));
  for (const c of C.contracts) {
    const n = byModule.get(c.module);
    check("contract:" + c.index + ":owner", n && eq(c.source, n.source));
    check("contract:" + c.index + ":slice", n && n.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16) === c.full_declaration);
    check("contract:" + c.index + ":header", c.full_declaration.startsWith(c.full_header));
    check("contract:" + c.index + ":header-hash", eq(textPin(c.full_header), c.header_identity));
    check("contract:" + c.index + ":declaration-hash", eq(textPin(c.full_declaration), c.declaration_identity));
    check("contract:" + c.index + ":public", c.private === false && c.visibility === "PUBLIC");
  }
  check("contracts:8-whole-suppliers", C.whole_suppliers.length === 8);
  for (const s of C.whole_suppliers) {
    check("whole:" + s.module + ":source-hash", eq(textPin(s.full_source_utf8), s.source));
    check("whole:" + s.module + ":graph-body", s.full_source_utf8 === byModule.get(s.module)?.full_source_utf8);
  }
  check("SDK:11-contracts", S.contracts.length === 11);
  for (const c of S.contracts) {
    const s = S.whole_sources.find(x => x.module === c.module);
    check("SDK:" + c.index + ":source", s && eq(textPin(s.full_source_utf8), c.source));
    check("SDK:" + c.index + ":slice", s && s.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16) === c.full_declaration);
    check("SDK:" + c.index + ":named-header", c.full_header.includes("theorem " + c.name));
    check("SDK:" + c.index + ":header-hash", eq(textPin(c.full_header), c.header_identity));
    check("SDK:" + c.index + ":declaration-hash", eq(textPin(c.full_declaration), c.declaration_identity));
  }
  check("closure:19-modules", G.nodes.length === 19);
  check("closure:unique-modules", new Set(G.nodes.map(x => x.module)).size === G.nodes.length);
  check("closure:13-qualified", G.nodes.filter(n => n.object).length === 13);
  check("closure:five-pending-plus-own", G.nodes.filter(n => !n.object).length === 6);
  const order = new Map(G.topological_order.map((m,i) => [m,i]));
  for (const n of G.nodes) {
    check("node:" + n.index + ":source-hash", eq(textPin(n.full_source_utf8), n.source));
    check("node:" + n.index + ":imports", eq([...n.full_source_utf8.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),n.imports));
    check("node:" + n.index + ":order-member", order.has(n.module));
    if (n.object) {
      const q = n.qualification, p = A.providers[q.path[1]];
      check("node:" + n.index + ":qualified-module", p?.module === n.module);
      check("node:" + n.index + ":qualified-source", p && eq(p.source,n.source));
      check("node:" + n.index + ":qualified-object", p && eq(p.object,n.object));
      check("node:" + n.index + ":authority", eq(q.document,refs.actual109));
    } else {
      check("node:" + n.index + ":explicit-uncompiled", /PENDING|UNINVOKED/.test(n.status));
      check("node:" + n.index + ":no-object-credit", n.object === null);
    }
  }
  for (const e of G.edges)
    check("edge:" + e.importer + "->" + e.imported, order.get(e.imported) < order.get(e.importer));
  check("closure:actual109", eq(G.current_authority.actual109, refs.actual109));
  check("closure:current1010", eq(G.current_authority.current1010, refs.context));
  check("closure:Native5-adoption", eq(G.current_authority.adoption, refs.adoption));
  let forward = I.before_source_utf8;
  for (const e of I.source_edits) {
    check("generalization:forward-region:" + e.index, forward.slice(e.start_utf16,e.start_utf16+e.before.length) === e.before);
    forward = forward.slice(0,e.start_utf16) + e.after + forward.slice(e.start_utf16+e.before.length);
  }
  check("generalization:forward-whole", forward === source && I.after_source_utf8 === source);
  let reverse = source;
  for (const e of [...I.source_edits].reverse()) {
    check("generalization:reverse-region:" + e.index, reverse.slice(e.start_utf16,e.start_utf16+e.after.length) === e.after);
    reverse = reverse.slice(0,e.start_utf16) + e.before + reverse.slice(e.start_utf16+e.after.length);
  }
  check("generalization:reverse-whole", reverse === I.before_source_utf8);
  for (const d of D.declarations.filter(x => x.kind === "theorem")) {
    const at = I.before_source_utf8.indexOf("theorem " + d.name);
    const oldBody = I.before_source_utf8.indexOf(":=",at);
    const body = d.full_declaration.slice(d.full_declaration.indexOf(":="));
    check("generalization:proof-literal:" + d.name, I.before_source_utf8.slice(oldBody,oldBody+body.length) === body);
  }
  check("driver:four-type-addition-forward", J.before_full_utf8.slice(0,J.region.start_utf16)+J.region.after+J.before_full_utf8.slice(J.region.start_utf16) === driver);
  check("driver:four-type-addition-reverse", driver.slice(0,J.region.start_utf16)+driver.slice(J.region.start_utf16+J.region.after.length) === J.before_full_utf8);
  check("driver:chain-identity", J.before_full_utf8 === I.after_driver_utf8);
  check("donor:literal-power-adapter", R.literal_private_adapter.donor_record.full_declaration === R.literal_private_adapter.local_record.full_declaration);
  check("addition:source-whole", W.source_after_utf8 === source && W.source_before_utf8 === "");
  check("addition:driver-whole", W.driver_after_utf8 === driver && W.driver_before_utf8 === "");
  check("NoSix:qualification-pending", R.no_six_supplier.status === "CLOSED_SOURCE_PEER_NATIVE6_RESULT_PENDING");
  const findings = checks.filter(x => !x.pass).map(x => ({check:x.id}));
  return {schema:"P196_ORIGINAL_MOTIF_PREFIX_CYCLE_AUTHOR_CHECKS_V1",
    status:findings.length ? "FINDINGS" : "PURE_STATIC_COMPARISONS_COMPLETE",
    comparisons:checks.length,passed:checks.length-findings.length,findings,checks,
    native_invocations:0,source_invocations:0,driver_invocations:0,original_endpoint_requests:0};
}
