function verifyActualOldestGrowth(subject, parent, combined, H) {
  const checks = [];
  function check(name, condition, detail) { checks.push({name, pass: Boolean(condition), detail}); }
  const N = subject.new_module, C = N.components, S = N.complete_source, A = N.complete_audit;
  const K = subject.conservation.complete_record, ctx = subject.complete_source_context;
  function identity(text, pin) { return typeof text === "string" && H.git(text) === pin.blob && H.bytes(text) === pin.bytes && H.sha256(text) === pin.sha256; }
  function normalized(text) { return text.replace(/\s+/g, " ").trim(); }
  function params(header) {
    const text = header.replace(/^(?:theorem\s+\S+|example)/, "");
    const result = []; let i = 0;
    while (i < text.length) {
      if (text[i] === ":") break;
      if (text[i] !== "(") { i++; continue; }
      let depth = 1, j = i + 1;
      for (; j < text.length && depth; j++) { if (text[j] === "(") depth++; if (text[j] === ")") depth--; }
      if (depth) throw Error("Unbalanced public binder");
      const block = text.slice(i + 1, j - 1), colon = block.indexOf(":");
      if (colon < 0) throw Error("Missing binder type");
      result.push(...block.slice(0, colon).trim().split(/\s+/)); i = j;
    }
    return result;
  }
  const sourceImports = text => [...text.matchAll(/^import\s+(\S+)/gm)].map(m => m[1]);
  check("new source identity", identity(S, N.source));
  check("new audit identity", identity(A, N.audit));
  check("one public theorem", (S.match(/^theorem /gm) || []).length === 1);
  check("one private bit helper", (S.match(/^private theorem /gm) || []).length === 1 && S.includes(C.helper));
  check("two public data definitions", (S.match(/^def /gm) || []).length === 2);
  check("six original explicit inputs", JSON.stringify(params(C.header)) === JSON.stringify(["k","d","L","hcan","prefixData","fourth"]));
  const oldH = parent.actual.components.header;
  check("original caller type literal", C.header.replace(C.thm,parent.actual.components.thm).replace(C.defName,parent.actual.components.newName) === oldH);
  const example = A.slice(A.indexOf("example"), A.indexOf(" :=", A.indexOf("example")));
  check("audit full type matches", normalized(example) === normalized(C.header.replace("theorem " + C.thm, "example")));
  check("qualified axiom query", A.includes("#print axioms Direct196Nongrowth." + C.module + "." + C.thm));
  check("ordered full6 application", A.includes(C.thm + "\n    k d L hcan prefixData fourth"));
  check("one audit example and query", (A.match(/^example/gm)||[]).length === 1 && (A.match(/^#print axioms /gm)||[]).length === 1);
  check("options unchanged", JSON.stringify(S.match(/^set_option.*$/gm)) === JSON.stringify(parent.actual.complete_source.match(/^set_option.*$/gm)));
  check("no new resource or trust bypass", !/\b(sorry|admit|native_decide)\b|^axiom\s|^set_option\s+(?:maxHeartbeats|maxRecDepth)/m.test(S));
  let forward = parent.actual.complete_source;
  for (const op of K.source.operations) { if (forward.split(op.old).length !== 2) throw Error("Nonunique source span"); forward = forward.replace(op.old,op.new); }
  check("eight source operations exact forward", K.source.operations.length === 8 && forward === S);
  let inverse = S;
  for (const op of [...K.source.operations].reverse()) { if (inverse.split(op.new).length !== 2) throw Error("Nonunique inverse span"); inverse = inverse.replace(op.new,op.old); }
  check("whole source inverse", inverse === parent.actual.complete_source);
  let outsideOld = parent.actual.complete_source, outsideNew = S;
  for (const op of K.source.operations) { outsideOld = outsideOld.replace(op.old,""); outsideNew = outsideNew.replace(op.new,""); }
  check("source outside bytes literal", outsideOld === outsideNew && H.bytes(outsideOld) === K.source.outside.bytes && H.sha256(outsideOld) === K.source.outside.sha256);
  let pred = parent.actual.components.selectedDef;
  for (const op of K.predicate.operations) { pred = op.old === "" ? pred.slice(0,op.at)+op.new+pred.slice(op.at) : pred.replace(op.old,op.new); }
  check("three predicate operations exact", K.predicate.operations.length === 3 && pred === C.selectedDef);
  for (const op of [...K.predicate.operations].reverse()) { pred = op.old === "" ? pred.slice(0,op.at)+pred.slice(op.at+op.new.length) : pred.replace(op.new,op.old); }
  check("whole predicate inverse", pred === parent.actual.components.selectedDef);
  let aud = parent.actual.complete_audit;
  for (const op of K.audit.operations) { if (aud.split(op.old).length-1 !== op.count) throw Error("Audit occurrence count"); aud = aud.split(op.old).join(op.new); }
  check("three audit operations exact forward", K.audit.operations.length === 3 && aud === A);
  for (const op of [...K.audit.operations].reverse()) aud = aud.split(op.new).join(op.old);
  check("whole audit inverse", aud === parent.actual.complete_audit);
  check("78 original entries retained in order", C.oldEntries.length === 78 && C.entries.length === 80 && JSON.stringify(C.entries.slice(0,78)) === JSON.stringify(C.oldEntries));
  const ret = C.proof.slice(C.proof.lastIndexOf("exact ⟨")+7).split("⟩")[0].split(",").map(x=>x.trim());
  check("80-entry constructor exact", JSON.stringify(ret) === JSON.stringify(C.entries));
  const take = C.proof.match(/obtain ⟨([\s\S]*?)⟩ := parent\.2/);
  check("same 77 tail entries destructured", !!take && JSON.stringify(take[1].split(",").map(x=>x.trim())) === JSON.stringify(C.oldEntries.slice(1)));
  check("whole immediate parent retained", C.selectedDef.includes("  " + parent.actual.components.newName + " k d L ∧") && C.entries[0] === "parent");
  check("no new canonical choice or step", !/\b(canonical_exists|previous_columns|physical_step_of_orbit)\b/.test(C.proof));
  check("whole SevenGrowth retained", C.dataDef.includes("NineNineElevenMiddleNineSevenGrowthData c b a u v w q r"));
  check("whole SevenGrowth frontier retained", C.dataDef.includes("MiddleNineSevenGrowthFrontier c b a u v w q r"));
  check("all four B1 conclusions retained", C.dataDef.includes("carry a (LA - 1) = 1 ∧\n  carry b LB = 0 ∧ Prefix b LB 7 8 8 ∧ carry c LC = 1"));
  check("B1 conclusion guard only", C.guard.startsWith("carry (columnSum v LV) (LV - 2) = 1 →") && !C.header.includes("highTwo"));
  check("qNine used on same frontier", C.proof.includes("have frontier := seven.2 qNine highTwoOne"));
  check("existing aFit supplies Prefix fit", C.proof.includes("Nat.le_trans (by decide : 3 ≤ 5) aFit"));
  check("same a first-four projections", C.proof.includes("ports.1, ports.2.1, ports.2.2.1") && C.proof.includes("ports.2.2.2.1"));
  for (const api of subject.complete_called_public_interfaces) {
    check("complete call and argument count: " + api.role, params(api.complete_header).length === api.explicit_inputs && C.proof.split(api.selected_call).length === 2);
    const record = ctx.find(r=>r.module===api.module);
    check("called source identity: " + api.role, !!record && record.pin.blob === api.source.blob && record.complete_text.includes(api.complete_header));
    check("called complete audit identity: " + api.role, identity(api.complete_audit, api.audit));
  }
  check("retained eighth bit projection", C.proof.includes("history.2.2.2.2.2.2.2.1") && subject.exact_definitions.EarlierFiveFourthData.includes("carry v (LV - 1) ≤ 1 ∧ carry v (LV - 2) ≤ 1"));
  check("existing B0 growth used", C.proof.includes("exact cGrows highTwoZero"));
  check("B1 growth uses same bounded bit", C.proof.includes("(carry (columnSum v LV) (LV - 2)) vHighTwoBound highTwoZero"));
  check("unconditional identical c conclusion", C.proof.includes("have oldestGrows : carry (columnSum c LC) LC = 1") && C.selectedDef.endsWith("carry (columnSum c LC) LC = 1"));
  check("all 85 parent records literal", ctx.length === 89 && JSON.stringify(ctx.slice(0,85)) === JSON.stringify(parent.complete_source_context));
  check("all context source identities exact", ctx.every(r=>identity(r.complete_text,r.pin)));
  check("all direct imports literal", ctx.every(r=>JSON.stringify(sourceImports(r.complete_text))===JSON.stringify(r.direct_imports)));
  const edges = ctx.flatMap(r=>r.direct_imports.filter(n=>n!=="Std").map(n=>[r.module,n]));
  check("147 exact graph edges", edges.length===147 && JSON.stringify(edges)===JSON.stringify(subject.literal_import_graph));
  check("140 parent edges literal", JSON.stringify(edges.slice(0,140))===JSON.stringify(parent.literal_import_graph));
  const modules = new Map(ctx.map(r=>[r.module,r]));
  check("unique complete context and no missing project imports", modules.size===89 && edges.every(e=>modules.has(e[1])));
  const reached=new Set(),active=new Set(); let cycle=false;
  function visit(name) { if(name==="Std"||reached.has(name))return;if(active.has(name)){cycle=true;return;}active.add(name);for(const d of modules.get(name).direct_imports)visit(d);active.delete(name);reached.add(name); }
  visit(N.module);
  check("acyclic whole reachable closure", !cycle && reached.size===89);
  check("donor overlaps preserve source and imports", combined.complete_source_context.every(r=>{const s=modules.get(r.module);return s&&s.complete_text===r.complete_text&&s.pin.blob===r.pin.blob&&JSON.stringify(s.direct_imports)===JSON.stringify(r.direct_imports);}));
  const bodyAudits=ctx.filter(r=>typeof r.audit?.complete_text==="string");
  check("all 50 embedded audit identities exact", bodyAudits.length===50 && bodyAudits.every(r=>identity(r.audit.complete_text,r.audit.pin || r.audit)));
  check("inherited representation boundary retained", ctx.filter(r=>r.audit&&!r.audit.complete_text).length===4 && ctx.filter(r=>!r.audit).length===35);
  check("new full6 source and audit readbacks bound", subject.artifact_readbacks.every(x=>x.created&&x.readback_verified));
  check("scope is source-only", subject.native.status==="NOT_RUN" && subject.independent_review.status==="PENDING" && subject.actions.original_endpoint_reads===0 && subject.actions.ref_changes===0);
  return {checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),scope:"author structural checks only; source assessments and genuine review are separate"};
}
