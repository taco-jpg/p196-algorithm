return function check(input) {
  const checks = [];
  function put(name, ok, details) {
    checks.push({name, pass: !!ok, ...(details === undefined ? {} : {details})});
  }
  const {source, audit, rowsBody, original, api, defs} = input;
  const extracted = [];
  const armRx = /\| (false|true), ([0-9]+) => \[([\s\S]*?)(?=\n  \|)/g;
  const material = rowsBody + "\n  | END";
  for (const m of material.matchAll(armRx)) {
    const mode = m[1] === "true" ? 1 : 0, x = Number(m[2]);
    const rows = [...m[3].matchAll(/\[([0-9, ]+)\]/g)]
      .map(n => n[1].split(",").map(t => Number(t.trim())));
    put("literal-row-shape-" + mode + "-" + x, rows.every(r => r.length === 5));
    for (const r of rows) extracted.push([mode,x,...r]);
  }
  const expected = [];
  for (const mode of original.mode_tables)
    for (const row of mode.all_correlated_rows)
      if (row[6] === 1) expected.push([mode.mode,...row.slice(0,6)]);
  put("635-stored-rows-copied-in-original-order",
    JSON.stringify(extracted) === JSON.stringify(expected),
    {rows: extracted.length, counts: [0,1].map(m => extracted.filter(r => r[0] === m).length)});
  put("no-selected-row-duplicated", new Set(extracted.map(r=>JSON.stringify(r))).size === extracted.length);
  put("original-case-count-unchanged", original.mode_tables.map(m=>m.all_correlated_rows.length).join(",")==="470,1175");
  const declNames = [...source.matchAll(/^(?:def|theorem) ([A-Za-z_][A-Za-z_0-9]*)\b/gm)].map(m=>m[1]);
  put("public-inventory-12", declNames.length===12 &&
    JSON.stringify(declNames)===JSON.stringify(api.map(a=>a.name)));
  put("all-public-source-queries", JSON.stringify([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(declNames));
  put("all-public-import-queries", JSON.stringify([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].split(".").at(-1)))===JSON.stringify(declNames));
  put("full-audit-12-examples-89-arguments", [...audit.matchAll(/^example\b/gm)].length===12 &&
    api.reduce((s,a)=>s+a.arity,0)===89);
  for(const d of defs) {
    put("source-full-body-"+d.name, source.includes("def "+d.name+" "+d.params+" : Prop :=\n  "+d.body));
    put("audit-full-Iff-body-"+d.name, audit.includes("("+d.body.replaceAll("\n","\n    ")+") := Iff.rfl"));
  }
  put("Survives-full-body-audit", audit.includes("([y, u, v, w, z] ∈ survivingRows growing x) := Iff.rfl"));
  put("survivingRows-full-equality-audit", audit.includes("("+rowsBody.replaceAll("\n","\n    ")+") := rfl"));
  put("38-partitioned-closed-checks", [...source.matchAll(/^private theorem finite_(?:false|true)_[0-9]+ :/gm)].length===38);
  put("38-mode-x-checks-exact", [false,true].every(b => Array.from({length:19},(_,x)=>
    source.includes("private theorem finite_"+b+"_"+x+" :")).every(Boolean)));
  put("no-new-classifier-definition", !/\bdef (?:forwardPrefix|highDigits|lowDigits|lookupC|wordCode|fset|closed|init)\b/.test(source));
  put("original-fset-referenced", source.includes("Agent124.Forward.Mem Agent124.FwdW3.fset"));
  put("accepted-closure-init-reused", source.includes("Agent124.Forward.invariant") &&
    source.includes("Agent124.FwdW3.closed") && source.includes("Agent124.FwdW3.init"));
  put("exact-four-ports-in-predicate", source.includes("u = carry h (H - 3) ∧ v = carry p (P - 3) ∧\n  w = carry g (P - 3) ∧ z = carry (nextColumns g P) (P - 2)"));
  put("full-SourceGuard-and100-retained", defs[0].body.includes("Direct196History100.SourceGuard g P") &&
    defs[0].body.includes("carry (nextColumns (nextColumns g P) (P + 1)) (P + 1) = 0"));
  put("full-digit-map-bridge", source.includes("(hHP : SameIncomingDigits d e H P)") &&
    source.includes("(hPG : SameIncomingDigits e f P P)") &&
    source.includes("SameIncomingDigits d e H P ∧ SameIncomingDigits e f P P ∧") &&
    source.includes("hHP.columns") && source.includes("hPG.columns"));
  put("both-original-mode-arms-retained", source.includes("e 0 = 3 ∧ e (P - 1) = 3") &&
    source.includes("columnSum d H 0 = 15 ∧ e 0 = 5 ∧ e (P - 1) = 1"));
  put("three-physical-prefix-identities", source.includes("prefix_three_step H h p") &&
    source.includes("prefix_three_step P p g") && source.includes("prefix_three_step P g r"));
  put("SourceGuard-instantiated-only-0-1-2", ["hguard 0","hguard 1","hguard 2"].every(s=>source.includes(s)) &&
    !source.includes("hguard 3"));
  put("actual-canonical-membership-no-Mem-premise", api.find(a=>a.name==="actual_guard_survives").header.includes("Canonical (orbit 196 t) d H") &&
    !api.find(a=>a.name==="actual_guard_survives").header.includes("(hmem"));
  put("retained-partial-witnesses-only", ["PrefixRelation false 4 9 1 1 0 1","PrefixRelation true 3 6 0 1 0 1"].every(s=>source.includes(s)));
  put("no-new-seeds", !/(9336|9900093|8055|48-digit)/.test(source));
  put("no-new-limits", !/set_option (?:maxHeartbeats|maxRecDepth|debug|trace)/.test(source));
  put("no-proof-admission-bypass", !/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  put("imports-only-three-known-modules", JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify([
    "P196.Direct196History100.Criterion","P196.Agent124ForwardInvariant.A124W3Final",
    "P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore"]));
  put("own-audit-namespace-open", audit.includes("open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility"));
  put("no-stale-iterPairs-owner", !source.includes("CarryHistory.iterPairs"));
  return {schema:"executed-text-and-literal-copy-checks-v1",checks,passed:checks.filter(c=>c.pass).length,
    total:checks.length,all_pass:checks.every(c=>c.pass),parser_executed:false,lean_executed:false,
    enumeration_executed:false,tuples_copied_not_recomputed:true};
};