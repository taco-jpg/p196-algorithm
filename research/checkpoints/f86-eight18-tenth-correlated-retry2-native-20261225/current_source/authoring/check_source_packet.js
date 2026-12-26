function verifyPacket(payload, digest) {
  const checks = [];
  const add = (name, pass, details = null) => {
    checks.push({ name, pass: !!pass, details });
    if (!pass) throw new Error(name);
  };
  const parse = path => JSON.parse(payload[path]);
  const src = payload["draft/OuterElevenTenEightEighteenTenthSupport.lean.txt"];
  const audit = payload["draft/FullTypeAudit.lean.txt"];
  const endpoint = parse("ENDPOINTS.json");
  const types = parse("FULL_PUBLIC_TYPES.json");
  const graph = parse("EXACT_SOURCE_CLOSURE.json");
  const accepted = parse("authority/ACCEPTED_INPUTS43.json");
  const prior42 = parse("authority/ORIGINAL42_REFERENCE.json");
  const prior = payload["reference/pending/Eight18.lean.txt"];
  const result = parse("model/RESULT.json");
  const composition = parse("PROOF_COMPOSITION.json");
  const parsedImports = text => [...text.matchAll(/^import\s+([^\r\n]+)/gm)]
    .flatMap(m => m[1].trim().split(/\s+/));
  const shortName = endpoint.endpoint.split(".").at(-1);
  const sourceType = src.slice(src.indexOf("theorem " + shortName) + ("theorem " + shortName).length,
    src.indexOf(" := by", src.indexOf("theorem " + shortName))).trim();
  add("new source full identity", digest(src).sha256 === endpoint.source.sha256 &&
    digest(src).bytes === endpoint.source.bytes && digest(src).git_blob_sha1 === endpoint.source.git_blob_sha1);
  add("new audit full identity", digest(audit).sha256 === endpoint.audit.sha256 &&
    digest(audit).bytes === endpoint.audit.bytes && digest(audit).git_blob_sha1 === endpoint.audit.git_blob_sha1);
  add("full public type exact", sourceType === types.full_type.trim());
  add("literal audit exact", audit.includes(types.literal_expanded_audit_type));
  add("original seventeen binders", [...types.public_telescope.matchAll(/\([A-Za-z_][A-Za-z_0-9]*\s*:/g)].length === 17);
  add("same full telescope in current prior source", prior.includes(types.public_telescope.trim()));
  add("same full telescope in new source", src.includes(types.public_telescope));
  add("same full telescope in full audit", audit.includes(types.public_telescope));
  add("one public theorem", [...src.matchAll(/^theorem /gm)].length === 1);
  add("no prohibited proof declaration", !/\b(sorry|admit|native_decide|axiom)\b/.test(src));
  add("sole pending dependency import", JSON.stringify(parsedImports(src)) === JSON.stringify(["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"]));
  add("sole new module audit import", JSON.stringify(parsedImports(audit)) === JSON.stringify([endpoint.module]));
  add("five fixed Boolean row certificates", [...src.matchAll(/^private theorem row_[01239] :/gm)].length === 5);
  add("explicit decidability unfold", src.includes("unfold PortGuard PriorTail Compatible labelClass"));
  add("SAME physical extra-case proof present", src.includes("private theorem future_nine_three_impossible"));
  add("SAME terminal contradiction present", src.includes("nextColumns C (L + 1) 9 = 18") &&
    src.includes("exact (by decide : ¬ (18 : Nat) ≤ 9) hs"));
  add("U18 grown column correction retained", src.includes("Q U L 9 + (Q U L 9 + carry (Q U L) (L - 10)) / 10"));
  add("exact accepted43 manifest", digest(payload["authority/ACCEPTED_INPUTS43.json"]).sha256 ===
    "ae17b59b597f33fd3b6c8612dad93eceafd4cd0746c62a0aa5f39b0f8df00df1");
  add("accepted43 count", accepted.imports.length === 43);
  const old = new Map(prior42.imports.map(r => [r.module, JSON.stringify(r)]));
  add("original42 count", old.size === 42);
  for (const r of accepted.imports) {
    if (old.has(r.module)) add("unchanged original record " + r.module, old.get(r.module) === JSON.stringify(r));
    const path = "reference/accepted_sources/" + r.module.replaceAll(".", "/") + ".lean.txt";
    add("accepted full source " + r.module, digest(payload[path]).sha256 === r.source.sha256 &&
      digest(payload[path]).bytes === r.source.bytes);
    add("accepted import list " + r.module, JSON.stringify(parsedImports(payload[path])) === JSON.stringify(r.imports));
  }
  add("graph counts", graph.nodes.length === 45 && graph.project_edges.length === 81 && graph.standard_edges.length === 5);
  const map = new Map(graph.nodes.map(n => [n.module, n]));
  for (const node of graph.nodes) {
    add("graph source identity " + node.module, digest(payload[node.source.packet_file]).sha256 === node.source.sha256);
    add("graph imports " + node.module, JSON.stringify(parsedImports(payload[node.source.packet_file])) === JSON.stringify(node.imports));
  }
  for (const edge of graph.project_edges) add("closed project edge " + edge.from + " -> " + edge.to,
    map.has(edge.from) && map.has(edge.to) && map.get(edge.from).imports.includes(edge.to));
  add("graph no unresolved declarations", graph.missing.length === 0 && graph.cycles.length === 0 && graph.unreachable.length === 0);
  add("no pending provider promotion", graph.pending_inputs === 1 &&
    graph.nodes.find(n => n.module.endsWith(".OuterElevenTenEightFourNineEighteen")).accepted_provider === null);
  const ds = text => [...text.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure)\s+([^\s(:]+)/gm)]
    .map(m => ({name:m[1],offset:m.index}));
  const declaration = (text, name) => {
    const rows = ds(text), i = rows.findIndex(d => d.name === name);
    if (i < 0) throw new Error(name);
    let body = text.slice(rows[i].offset, i + 1 < rows.length ? rows[i + 1].offset : text.length);
    const doc = body.lastIndexOf("\n/--");
    if (doc > body.lastIndexOf(":= by")) body = body.slice(0,doc);
    return body.trimEnd() + "\n";
  };
  for (const r of composition.reused_private_declarations) add("exact copied private declaration " + r.name,
    declaration(src,r.name) === declaration(prior,r.name) &&
    digest(declaration(src,r.name)).sha256 === r.identity.sha256);
  add("original one-evaluation result bytes", digest(payload["model/RESULT.json"]).sha256 ===
    "d2babf382a3ee7e133f0a444d2d248fefea1f6e8e746e26dfd41e87745b59eb0");
  add("all80 original rows retained", result.rows.length === 80 && result.assignment_count === 80);
  for (let i=0;i<result.rows.length;i++) add("original row index " + i, result.rows[i].index === i);
  add("original60/20 split", result.guarded_count === 60 && result.rejected_count === 20);
  add("original34 quadruples retained", result.quadruples.length === 34);
  const formal = result.quadruples.filter(r => !(r[0]===9 && r[1]===9 && r[2]===3));
  const list = "  [\n" + formal.map(r => "    (" + r.join(", ") + ")").join(",\n") + "\n  ]";
  add("exact33 formal support rows", formal.length === 33 && src.includes(list) && audit.includes(list.trim()));
  add("weaker raw guard disclosed", JSON.stringify(result.historical_comparison.current_only) === "[[9,9,3]]" &&
    result.historical_comparison.historical_only.length === 0);
  const run = parse("reference/pending/Eight18.run.json");
  add("observed native stages only, no admission", run.status === "passed" && run.stages.length === 3 &&
    parse("PENDING_DEPENDENCY.json").accepted_input_provider === null);
  for (const stage of run.stages) add("observed prior stage " + stage.stage,
    stage.status === "passed" && stage.returncode === 0 && stage.postcheck.status === "passed");
  add("source remains uncompiled", parse("STATUS.json").native_acceptance === false &&
    parse("STATUS.json").compile === "NOT_RUN");
  return {schema:1,status:"PASS_STATIC_SOURCE_DATA_BINDING_CHECKS_ONLY",check_count:checks.length,checks,
    lean_executed:false,model_reexecuted:false,provider_acquired:false,source_independently_approved:false};
}
