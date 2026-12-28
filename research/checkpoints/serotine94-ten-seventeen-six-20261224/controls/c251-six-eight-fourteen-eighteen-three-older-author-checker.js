function checkSixEight(U, H, I) {
  const checks = [];
  const add = (id, pass, detail = null) => {
    checks.push({id, pass: Boolean(pass), detail});
  };
  const norm = s => s.replace(/\s+/g, " ").trim();
  const identity = (pin, raw) => typeof raw === "string" &&
    U.git(raw) === pin.blob && U.bytes(raw) === pin.bytes && U.sha256(raw) === pin.sha256;
  const count = (s, needle) => s.split(needle).length - 1;
  add("source.identity", identity(I.source.pin, I.source.raw));
  add("audit.identity", identity(I.audit.pin, I.audit.raw));
  add("source.readback", I.source.status === "FULL_READBACK_EXACT");
  add("audit.readback", I.audit.status === "FULL_READBACK_EXACT");
  const S = I.source.raw, A = I.audit.raw, C = I.conservation;
  const ds = H.declarations(S);
  const pubs = ds.filter(d => d.raw.startsWith("theorem "));
  add("public.only_one", pubs.length === 1);
  add("public.complete_header", pubs[0].header === I.interface.complete_header);
  add("public.full17", U.eq(H.inputs(pubs[0].header), I.interface.outer_explicit_inputs) &&
      I.interface.outer_explicit_count === 17 && I.interface.outer_explicit_inputs.length === 17);
  add("public.exact_input_order", I.interface.outer_explicit_inputs.join(" ") ===
      "y z u v LY LZ LU LV D haZ haU haV zy uz vu bitD prefixY");
  add("public.no_new_caller", norm(pubs[0].header).includes(
      "(prefixY : Prefix y LY 6 8 (14 + 4 * D)) : SixEightFourteenEighteenThreeOlderData y z u v LY LZ LU LV D"));
  add("audit.complete_header", A.includes(I.interface.audit_complete_header + " := by"));
  add("audit.same_inputs", U.eq(H.inputs(I.interface.audit_complete_header), I.interface.outer_explicit_inputs));
  add("audit.same_type", norm(I.interface.audit_complete_header.replace(/^example/, "theorem " + pubs[0].name)
      .replaceAll("Direct196Nongrowth.SixEightFourteenEighteenThreeOlderIncoming.", "")) === norm(pubs[0].header));
  add("audit.ordered_call", A.includes("exact " + I.interface.ordered_application));
  add("audit.qualified_check", count(A, "#check @" + I.interface.qualified_name) === 1);
  add("audit.qualified_axioms", count(A, "#print axioms " + I.interface.qualified_name) === 1);
  add("source.private16", ds.filter(d => d.raw.startsWith("private theorem ")).length === 16);
  add("source.options", U.eq(S.match(/^set_option .+$/gm), ["set_option autoImplicit false", "set_option Elab.async false"]));
  add("source.no_proof_escape", !/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
  const parts = C.source_parts;
  const reconstructed = parts.order.map(k => parts.parts[k].endsWith("\n\n") || k === "footer"
      ? parts.parts[k] : parts.parts[k] + "\n").join("");
  add("source.parts_exact", reconstructed === S);
  add("source.helper_join", parts.parts.helpers === C.literal_helpers.map(x => x.complete_text).join(""));
  add("source.helpers9", C.literal_helpers.length === 9);
  for (const h of C.literal_helpers) {
    const donor = C.donor_sources.find(d => d.source.blob === h.source.blob);
    add("literal." + h.name, identity(h.pin, h.complete_text) &&
      count(S, h.complete_text) === 1 && !!donor && donor.complete_source.includes(h.complete_text));
  }
  for (const [name, tr] of Object.entries(C.scalar_and_definition_transformations)) {
    let f = tr.old, ok = true;
    for (const o of tr.operations) {
      ok = ok && f.slice(o.offset_utf16, o.offset_utf16 + o.before.length) === o.before &&
        U.bytes(o.before) === o.before_utf8 && U.bytes(o.after) === o.after_utf8;
      f = f.slice(0, o.offset_utf16) + o.after + f.slice(o.offset_utf16 + o.before.length);
    }
    let b = tr.new;
    for (const o of tr.operations.slice().reverse()) {
      ok = ok && b.slice(o.offset_utf16, o.offset_utf16 + o.after.length) === o.after;
      b = b.slice(0, o.offset_utf16) + o.before + b.slice(o.offset_utf16 + o.after.length);
    }
    add("transform." + name, ok && f === tr.new && b === tr.old &&
        identity(tr.old_pin, tr.old) && identity(tr.new_pin, tr.new) && S.includes(tr.new) &&
        I.context[4].complete_text.includes(tr.old));
  }
  const inputImports = [...S.matchAll(/^import (.+)$/gm)].map(m => m[1]);
  add("source.direct_imports", U.eq(inputImports, I.context[5].direct_imports));
  add("context.six_records", I.context.length === 6 && new Set(I.context.map(x => x.module)).size === 6);
  for (let n = 0; n < I.context.length; n++) {
    const r = I.context[n];
    add("context.identity." + n, identity(r.pin, r.complete_text));
    add("context.imports." + n, U.eq([...r.complete_text.matchAll(/^import (.+)$/gm)].map(m => m[1]), r.direct_imports));
  }
  for (let n = 0; n < 4; n++)
    add("basis.whole_record." + n, I.context[n].module === I.original_four_record_hashes[n].module &&
      U.sha256(U.canonical(I.context[n])) === I.original_four_record_hashes[n].sha256);
  add("context.exact_new_record", I.context[5].pin.blob === I.source.pin.blob && I.context[5].complete_text === S);
  const actualEdges = [], external = [];
  for (const r of I.context) for (const im of r.direct_imports)
    (I.context.some(x => x.module === im) ? actualEdges : external).push({from:r.module,to:im});
  add("graph.6_8", I.graph.project_nodes === 6 && I.graph.project_edges === 8 &&
      U.eq(I.graph.nodes, I.context.map(r => r.module)) &&
      U.eq(actualEdges, I.graph.edges) && U.eq(external, I.graph.external_edges));
  add("graph.only_new_leaf", I.graph.root === I.context[5].module &&
      I.graph.edges.filter(e => e.from === I.graph.root).length === 2);
  add("accepted.four_preserved", I.original_four_basis.complete_original_descriptors.length === 4);
  const O = I.accepted_older_rows, R = O.complete_context_record.original_descriptor;
  add("accepted.older_descriptor", U.eq(O.complete_context_record, I.context[4]) &&
      R.module === I.context[4].module && R.status === "ORIGINAL_NATIVE_PASS_RESTORE_ONLY_NO_CANONICAL_KEY");
  add("accepted.older_source", R.selected_source.blob === I.context[4].pin.blob &&
      R.source.bytes === U.bytes(I.context[4].complete_text) && R.source.sha256 === U.sha256(I.context[4].complete_text));
  add("accepted.older_audit", identity(O.complete_audit.pin, O.complete_audit.raw) &&
      R.selected_audit.blob === O.complete_audit.pin.blob && R.raw_provenance.audit_source.sha256 === O.complete_audit.pin.sha256);
  add("accepted.ordinary_acceptance", identity(O.complete_acceptance.pin, O.complete_acceptance.raw) &&
      R.original_individual_acceptance.blob === O.complete_acceptance.pin.blob);
  const accepted = JSON.parse(O.complete_acceptance.raw);
  add("accepted.target_only_status", accepted.status === "passed" &&
      R.registry_admission_claim === false && R.acceptance_kind === "RAW_OFFICIAL_CHECKER_RECEIPTS");
  add("accepted.exact_endpoint", R.raw_provenance.endpoints.includes(
      "Direct196Nongrowth.TwelveSeventeenOlderRows.physical_twelve_seventeen_older_rows"));
  add("accepted.no_accepted_replay", I.actions.accepted_recompilations === 0 && I.actions.native_runs === 0);
  add("api.count11", I.called_apis.length === 11);
  for (const a of I.called_apis) {
    const r = I.context.find(x => x.module === a.module);
    const n = a.qualified_name.split(".").pop();
    const d = r && H.declarations(r.complete_text).find(x => x.name === n);
    add("api." + n, !!d && d.header === a.complete_header &&
      U.eq(H.inputs(d.header), a.outer_explicit_inputs) && a.source.blob === r.pin.blob);
  }
  for (const d of I.imported_definitions) {
    const r = I.context.find(x => x.module === d.module);
    add("definition." + d.name, !!r && r.complete_text.includes(d.complete_text) && d.source.blob === r.pin.blob);
  }
  const data = parts.parts.data;
  add("data.40_fields", I.field_ledger.length === 40 &&
    norm(data.slice(data.indexOf(":=") + 2)) === norm(I.field_ledger.map(x => x.statement).join(" ∧ ")));
  add("data.whole_caller", norm(I.field_ledger.slice(0,8).map(x=>x.statement).join(" ∧ ")) ===
    norm("Admissible LZ z ∧ Admissible LU u ∧ Admissible LV v ∧ PhysicalStep z y LZ LY ∧ PhysicalStep u z LU LZ ∧ PhysicalStep v u LV LU ∧ D ≤ 1 ∧ Prefix y LY 6 8 (14 + 4 * D)"));
  add("data.same_maps", ["PhysicalStep z y LZ LY","PhysicalStep u z LU LZ","PhysicalStep v u LV LU"].every(x=>data.includes(x)));
  add("data.both_whole_branches", data.includes("(D = 0 → SevenOlderRows v u LV LU)") &&
      data.includes("(D = 1 → OlderRows v u LV LU)"));
  add("data.free_reflected_three", data.includes("carry u (LU - 3) ≤ 1") &&
      !data.includes("carry u (LU - 3) ="));
  add("data.unified_third", data.includes("u 2 = 6 + 2 * D + 9 * carry u (LU - 2)") &&
      data.includes("v 2 + 10 * carry u (LU - 1) = 13 + D + 4 * carry u (LU - 2)"));
  add("data.reflected_ports", data.includes("carry v (LV - 2) + carry u (LU - 1) = 1") &&
      data.includes("carry v 3 + carry u (LU - 1) = 1") &&
      data.includes("carry v (LV - 3) = carry u (LU - 2)"));
  add("proof.accepted_D1_call", count(S, "exact physical_twelve_seventeen_older_rows v u z LV LU LZ\n      haV haU vu uz targetPrefix growingU headU secondU lowTwoU") === 1);
  add("proof.new_D0_call", count(S, "exact physical_three_four_seven_older_rows v u z LV LU LZ\n      haV haU vu uz targetPrefix growingU headU secondU lowTwoU") === 1);
  add("proof.head_one_reuse", count(S, "one_head_second_le_ten v LV haV (by omega) headV") === 1);
  add("proof.no_canonical_choices", !/canonical_exists|Classical\.choose|physical_step_of_orbit/.test(S));
  add("boundaries.no_execution_mutations", Object.values(I.actions).every(x => x === 0));
  add("boundaries.source_only", I.source_only === true && I.context[5].status === "SOURCE_ONLY_NOT_RUN");
  return {schema:"p196-c251-six-eight-full17-author-check-result-v1", role:"AUTHOR_STATIC_CHECKS_ONLY",
    source:I.source.pin, audit:I.audit.pin, total:checks.length, passed:checks.filter(x=>x.pass).length,
    failed:checks.filter(x=>!x.pass), checks, independent_review:"PENDING",
    native:"NOT_RUN", p196:"UNRESOLVED"};
}
