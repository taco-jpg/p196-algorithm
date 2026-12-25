function checkBinaryRecurrenceCases() {
  const starts = [2n, 4n, 6n, 8n, 9n];
  const ends = [4n, 5n, 6n, 7n, 9n];
  const rows = [];
  for (const x0 of starts) {
    for (let code = 0; code < 64; code++) {
      const b = Array.from({ length: 6 }, (_, i) => BigInt((code >> i) & 1));
      const x1 = 2n * x0 + b[0];
      const x2 = (x1 + 1n) % 10n + 8n + (x1 + b[1]) / 10n;
      const x3 = (x2 + 1n) % 10n + (x2 + b[2]) % 10n;
      const x4 = (x3 + 1n) % 10n + 6n + (x3 + b[3]) / 10n;
      const x5 = (x4 + 1n) % 10n + (x4 + b[4]) % 10n;
      const x6 = x5 % 10n + (x5 + b[5]) % 10n;
      const x = [x0, x1, x2, x3, x4, x5, x6];
      const premises = Object.fromEntries(x.map((v, i) => ["hx" + i, v <= 18n]));
      Object.assign(premises, {
        hc0: x0 + b[0] < 10n,
        hc2: 10n <= x2 + b[2],
        hc4: 10n <= x4 + b[4],
        hc5: 10n <= x5 + b[5],
        hend: ends.includes(x6)
      });
      const failed = Object.keys(premises).filter(k => !premises[k]);
      const conclusion =
        ((x0 === 2n || x0 === 6n) && [4n, 5n, 9n].includes(x6)) ||
        ((x0 === 4n || x0 === 8n) && x6 === 9n) ||
        (x0 === 9n && ends.includes(x6));
      if (failed.length === 0 && !conclusion) {
        throw new Error("The stated arithmetic implication is false at " + x0 + "/" + code);
      }
      rows.push({
        x0: Number(x0), code,
        bits: b.map(Number), coordinates: x.map(Number),
        false_premises: failed, conclusion
      });
    }
  }
  const surviving = rows.filter(r => r.false_premises.length === 0);
  return {
    status: "EXACT_BIGINT_SOURCE_CHECK_ONLY_NOT_LEAN_ACCEPTANCE",
    arithmetic: "All recurrences evaluated using nonnegative BigInt division/remainder.",
    scope: "The five stated starts times the six binary premises only.",
    cases: rows.length, satisfying_premises: surviving.length,
    violations: 0,
    pairs: [...new Set(surviving.map(r => r.x0 + "," + r.coordinates[6]))]
      .map(s => s.split(",").map(Number)).sort((a,b) => a[0]-b[0] || a[1]-b[1]),
    rows
  };
}
