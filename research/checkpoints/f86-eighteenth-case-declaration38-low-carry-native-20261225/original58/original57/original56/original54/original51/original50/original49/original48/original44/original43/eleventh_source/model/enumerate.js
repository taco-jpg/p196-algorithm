function enumerateEight17Eleventh() {
  "use strict";
  const labelClass = x => (x === 2 || x === 7) ? 1 :
    x === 9 ? 2 :
    (x === 10 || x === 11 || x === 14 || x === 15 || x === 16) ? 3 :
    (x === 12 || x === 17) ? 4 : 0;
  const compatible = (x, y) => {
    if (!(x < 19 && y < 19 && x % 5 !== 3 && y % 5 !== 3)) return false;
    const p = labelClass(x), q = labelClass(y);
    return p === 0 || (p === 1 ? q === 0 || q === 1 :
      p === 2 ? q !== 1 : p === 3 ? q === 0 || q === 2 || q === 3 :
      q === 0 || q === 2);
  };
  const rows = [], triples = new Map(), quadruples = new Map();
  for (let u = 11; u <= 18; ++u) {
    for (let a = 0; a <= 1; ++a) for (let b = 0; b <= 1; ++b)
    for (let c = 0; c <= 1; ++c) for (let e = 0; e <= 1; ++e) {
      const uCut10 = Math.floor((u + a) / 10);
      const t10 = (u + 1) % 10 + (u + a) % 10;
      const tCut10 = Math.floor((t10 + b) / 10);
      const r9 = 10 + tCut10;
      const r10 = (t10 + 1) % 10 + (t10 + b) % 10;
      const rCut10 = Math.floor((r10 + c) / 10);
      const q9 = 1 + 2 * tCut10 + rCut10;
      const q10 = (r10 + 1) % 10 + (r10 + c) % 10;
      const qCut10 = Math.floor((q10 + e) / 10);
      const b8 = 0;
      const b9 = q9;
      const b10 = q10 % 10 + (q9 + qCut10) % 10;
      const guards = {
        actual_U_cut10_is_one: uCut10 === 1,
        actual_known_Q9_bounds: 1 <= q9 && q9 <= 4,
        same_B8_B9_Compatible: compatible(b8, b9),
        same_B9_B10_Compatible: compatible(b9, b10)
      };
      const survives = Object.values(guards).every(Boolean);
      const row = {
        input: { U10: u, U_cut11: a, T_cut11: b, R_cut11: c, Q_cut11: e },
        derived: { U_cut10: uCut10, T10: t10, T_cut10: tCut10,
          R9: r9, R10: r10, R_cut10: rCut10,
          Q9: q9, Q10: q10, Q_cut10: qCut10,
          B8: b8, B9: b9, B10: b10 },
        guards, survives
      };
      rows.push(row);
      if (survives) {
        const triple = [u, q9, q10], quad = [u, q9, q10, qCut10];
        triples.set(JSON.stringify(triple), triple);
        quadruples.set(JSON.stringify(quad), quad);
      }
    }
  }
  if (rows.length !== 128) throw new Error("Wrong fixed assignment count");
  const numericLex = (x, y) => {
    for (let i = 0; i < x.length; ++i) if (x[i] !== y[i]) return x[i] - y[i];
    return 0;
  };
  const support = [...triples.values()].sort(numericLex);
  const cutSupport = [...quadruples.values()].sort(numericLex);
  return {
    schema: 1,
    status: "NEW_BOUNDED_SAME_HISTORY_NECESSARY_SUPPORT_ONLY",
    expected_assignments: 128, assignments: rows.length,
    surviving_assignments: rows.filter(r => r.survives).length,
    distinct_correlated_triples: support.length,
    distinct_correlated_cut_quadruples: cutSupport.length,
    all_rows: rows, correlated_support: support, correlated_cut_support: cutSupport,
    already_known_overlap: "Q9!=3 follows from existing Eight49 plus Eight17; it is not a new result.",
    interpretation: "Actual-column necessary relaxation with shared U/T/R/Q cuts at L-11 and the SAME B adjacent pairs. No orbit or full-word realizability is asserted.",
    dependency_custody: "Eight17 native success is retained, but final full ZIP custody and input admission remain pending.",
    old_model_execution: false, native_proof_execution: false
  };
}
