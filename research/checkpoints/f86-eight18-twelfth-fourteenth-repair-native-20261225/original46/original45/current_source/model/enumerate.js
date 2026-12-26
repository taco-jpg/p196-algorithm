function enumerateProjection(historicalTriples) {
  const floor = (n) => Math.floor(n / 10);
  const mod = (n) => n % 10;
  const labelClass = (x) =>
    (x === 2 || x === 7) ? 1 :
    x === 9 ? 2 :
    [10, 11, 14, 15, 16].includes(x) ? 3 :
    (x === 12 || x === 17) ? 4 : 0;
  const compatible = (x, y) => {
    if (!(x < 19 && y < 19 && x % 5 !== 3 && y % 5 !== 3)) return false;
    const a = labelClass(x), b = labelClass(y);
    return a === 0 || (a === 1 ? b === 0 || b === 1 :
      a === 2 ? b !== 1 : a === 3 ? b === 0 || b === 2 || b === 3 :
      b === 0 || b === 2);
  };
  const pairedTail = (w, a, q9) =>
    (w === 0 && a === 0 && q9 === 5) ||
    (w === 1 && a === 0 && (q9 === 5 || q9 === 6)) ||
    ((w === 2 || w === 3) && a === 0 && q9 === 6) ||
    (w === 9 && ((a === 0 && (q9 === 5 || q9 === 6)) ||
      (a === 1 && q9 === 9)));
  const rows = [];
  for (const w of [0, 1, 2, 3, 9])
  for (const u of [0, 1])
  for (const t of [0, 1])
  for (const r of [0, 1])
  for (const e of [0, 1]) {
    const a = floor(w + u);
    const v = mod(w + 1) + mod(w + u);
    const b = floor(v + t);
    const x = mod(v + 1) + mod(v + t);
    const c = floor(x + r);
    const q9 = 5 + 4 * a + 2 * b + c;
    const q10 = mod(x + 1) + mod(x + r);
    const k = floor(q10 + e);
    const B8 = 0;
    const B9 = q9 + floor(q9 + k);
    const B10 = mod(q10) + mod(q9 + k);
    const guards = {
      paired_tail: pairedTail(w, a, q9),
      adjacent_B8_B9: compatible(B8, B9),
      adjacent_B9_B10: compatible(B9, B10)
    };
    const rejected_by = Object.keys(guards).filter(key => !guards[key]);
    rows.push({ index: rows.length, w, cuts: { u, t, r, e },
      a, v, b, x, c, q9, q10, k, B8, B9, B10, guards,
      passed: rejected_by.length === 0, rejected_by });
  }
  const lex = (a, b) => {
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] - b[i];
    return 0;
  };
  const unique = (rs) => [...new Map(rs.map(r => [JSON.stringify(r), r])).values()].sort(lex);
  const guarded = rows.filter(r => r.passed);
  const triples = unique(guarded.map(r => [r.w, r.q9, r.q10]));
  const quadruples = unique(guarded.map(r => [r.w, r.q9, r.q10, r.k]));
  const old = unique(historicalTriples);
  const oldKeys = new Set(old.map(JSON.stringify));
  const newKeys = new Set(triples.map(JSON.stringify));
  return {
    schema: 1,
    status: "NEW_LOCAL_GUARD_PROJECTION_NECESSARY_SUPPORT_ONLY",
    assignment_count: rows.length,
    guarded_count: guarded.length,
    rejected_count: rows.length - guarded.length,
    rows,
    triples,
    quadruples,
    historical_comparison: {
      historical_triples: old,
      historical_count: old.length,
      current_count: triples.length,
      current_only: triples.filter(r => !oldKeys.has(JSON.stringify(r))),
      historical_only: old.filter(r => !newKeys.has(JSON.stringify(r))),
      historical_model_reexecuted: false,
      historical_triples_claimed_as_new_discovery: false
    },
    actual_word_witness_claimed: false,
    orbit_reachability_claimed: false,
    lean_or_provider_calls: 0
  };
}
