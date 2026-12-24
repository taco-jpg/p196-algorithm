function deriveIncrementalFifth(input) {
  const need = (ok, message) => { if (!ok) throw new Error(message); };
  const count = lists => lists.reduce((n, xs) => n + xs.length, 0);
  const sorted = xs => [...xs].sort((a, b) => a - b);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const { fourthMasks, fifthMasks, fourthPairs, fifthPairs,
          oldRemovedPairs, allFactoredPairs } = input;
  for (const rows of [fourthMasks, fifthMasks, fourthPairs, fifthPairs,
                      oldRemovedPairs, allFactoredPairs])
    need(rows.length === 12, "Wrong clock length");
  need(count(fourthPairs) === 130 && count(fifthPairs) === 120, "Changed pair projections");
  need(count(oldRemovedPairs) === 12 && count(allFactoredPairs) === 22, "Changed old seed");
  const phases = [], unaryByColumn = [0, 0, 0, 0];
  for (let p = 0; p < 12; p++) {
    need(fourthMasks[p].length === 4 && fifthMasks[p].length === 4, "Wrong coefficient order");
    const newUnary = [];
    for (let j = 0; j < 4; j++) {
      const old = fourthMasks[p][j], keep = fifthMasks[p][j];
      need(Number.isInteger(old) && Number.isInteger(keep) &&
           old > 0 && old < (1 << 19) && keep > 0 && keep < (1 << 19), "Invalid mask");
      need((keep & ~old) === 0, "Fifth projection expands Fourth");
      const values = [];
      for (let v = 0; v < 19; v++) if ((old & (1 << v)) && !(keep & (1 << v))) values.push(v);
      newUnary.push(values); unaryByColumn[j] += 20 * values.length;
    }
    const oldPairs = new Set(fourthPairs[p]), keepPairs = new Set(fifthPairs[p]);
    need(oldPairs.size === fourthPairs[p].length && keepPairs.size === fifthPairs[p].length,
         "Duplicate projected pair");
    need([...keepPairs].every(c => oldPairs.has(c)), "Fifth pairs outside Fourth");
    const newPairsRaw = fourthPairs[p].filter(c => !keepPairs.has(c));
    need(newPairsRaw.every(c => !oldRemovedPairs[p].includes(c)), "Overlap with retained pair bodies");
    need(same(sorted([...oldRemovedPairs[p], ...newPairsRaw]), sorted(allFactoredPairs[p])),
         "Old142-pair seed identity changed");
    const survivesUnary = code => {
      const z = code % 19, x = Math.floor(code / 19);
      need(Number.isInteger(code) && code >= 0 && x < 19, "Invalid19*x+z code");
      return !!((fifthMasks[p][2] & (1 << z)) && (fifthMasks[p][3] & (1 << x)));
    };
    const newPairs = newPairsRaw.filter(survivesUnary);
    const newPairsImpliedByUnary = newPairsRaw.filter(c => !survivesUnary(c));
    const retainedOldPairsNowImplied = oldRemovedPairs[p].filter(c => !survivesUnary(c));
    phases.push({ phase: p, newUnary, newPairsRaw, newPairs,
                  newPairsImpliedByUnary, retainedOldPairsNowImplied });
  }
  need(same(unaryByColumn, [60, 100, 80, 0]), "Changed incremental unary counts");
  const newUnaryClauses = unaryByColumn.reduce((a, b) => a + b, 0);
  const newPairRawClauses = 20 * phases.reduce((n, p) => n + p.newPairsRaw.length, 0);
  const newPairClauses = 20 * phases.reduce((n, p) => n + p.newPairs.length, 0);
  const pairClausesImpliedByNewProjection = newPairRawClauses - newPairClauses;
  const retainedOldPairsNowImplied = 20 * phases.reduce((n, p) => n + p.retainedOldPairsNowImplied.length, 0);
  need(newUnaryClauses === 240 && newPairRawClauses === 200, "Wrong expected increment");
  need(1000 + newUnaryClauses === input.priorFifthUnaryClauses, "Prior unary count differs");
  need(240 - retainedOldPairsNowImplied + newPairClauses === input.priorFifthResidualPairClauses,
       "Prior residual pair count differs");
  return { classification: "INACTIVE SOURCE-ONLY INCREMENTAL FIFTH PLAN",
    baseline: { fourthClauses: 1240, retainEveryOriginalClauseBody: true },
    coordinateOrder: ["w=X[t][18]", "y=X[t][19]", "z=X[t][20]", "x=X[t][21]"],
    pairCode: "19*x+z", actualRows: 240, clock: 12, laps: 20,
    unaryByColumn, newUnaryClauses, newPairRawClauses, newPairClauses,
    pairClausesImpliedByNewProjection, retainedOldPairsNowImplied,
    incrementalClauses: newUnaryClauses + newPairClauses,
    totalClausesAfterAppend: 1240 + newUnaryClauses + newPairClauses,
    phases, newVariables: 0, payloadEmitted: false, activated: false,
    scope: "Saved masks/pair arrays only. No support union, edge, graph, propagation, search or bitmapping census.",
    residualPremise: "All240 new coefficient exclusions are included, while every oldFourth body is retained.",
    formalStatus: "Pending accepted fullFifth receipt and exact four-array export binding.",
    clauseCountBasis: "Value restrictions on unchanged original IDs; earlier audited whole-family blocker costs had no alias/tautology skips. No new CNF literal payload is asserted here."
  };
}
