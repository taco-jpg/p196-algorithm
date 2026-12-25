function evaluateFollowingColumnKernel() {
  const rows = [];
  const excluded = [];
  for (const F of [7, 8]) {
    for (let X = 0; X <= 18; X++) {
      for (const d of [0, 1]) for (const t of [0, 1])
      for (const z of [0, 1]) for (const c of [0, 1]) {
        const H = X % 10 + (X + d) % 10;
        const K = (H + 1) % 10 + (H + t) % 10;
        const M = (K + c) % 10 + (K + z) % 10;
        const delta = Math.floor((X + d) / 10);
        const epsilon = Math.floor((H + t) / 10);
        const zeta = Math.floor((K + z) / 10);
        const preceding = F === 7
          ? ((delta === 0 && c === 0 && epsilon === 1 && zeta === 1) ||
             (delta === 1 && c === 1))
          : (c === 1 && (delta === 0 || (delta === 1 && epsilon === 0)));
        if (!preceding || M > 9) continue;
        const row = [F,X,c,delta,epsilon,zeta,d,t,z,H,K,M];
        if (F === 7 ? X <= 11 : 2 <= X && X <= 12) rows.push(row);
        else excluded.push(row);
      }
    }
  }
  const growthBounds = [];
  for (const F of [7, 8]) for (let V = 0; V <= 18; V++)
    for (const R of [0, 1]) {
      const D = Math.floor((V + 1) / 10);
      const X = V + F + 5 + R - 10 * (D + 1);
      const good = F === 7 ? X <= 11 : 2 <= X && X <= 12;
      if (X < 0 || !good) throw new Error("growth bound");
      growthBounds.push([F,V,D,R,X]);
    }
  const follows = ([F,X,c,dlt,eps,zeta]) =>
    (F === 7 &&
      ((dlt === 0 && c === 0 && eps === 1 && zeta === 1 &&
        [7,8].includes(X)) ||
       (dlt === 1 && c === 1 &&
        (X === 9 || (X === 10 && eps === 0 && zeta === 0))))) ||
    (F === 8 && c === 1 &&
      ((dlt === 0 &&
        ((eps === 0 && [2,3,4].includes(X)) ||
         (eps === 1 && [4,5,7,8].includes(X)))) ||
       (dlt === 1 && eps === 0 && [9,10,12].includes(X))));
  if (!rows.every(follows)) throw new Error("following support");
  return {
    status: "UNVERIFIED_LOCAL_ARITHMETIC_CHECK_ONLY",
    row_fields: ["F","X","c","delta","epsilon","zeta","d","t","z","H","K","M"],
    necessary_rows: rows,
    excluded_by_actual_growth_bounds: excluded,
    growth_bound_fields: ["F","V","D","R","X"],
    growth_bound_checks: growthBounds,
    full_words_constructed: 0,
    actual_orbit_claims: 0,
    native_proof_invocations: 0
  };
}
