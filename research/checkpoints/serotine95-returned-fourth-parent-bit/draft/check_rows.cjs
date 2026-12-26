"use strict";
const fs = require("fs");
const input = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const rows = input.rows;
const checks = rows.flatMap((r, n) => r.x.map((x, i) => ({
  row: n,
  index: i,
  low: Math.floor((x + r.low[i]) / 10) === r.low[i + 1],
  high: Math.floor((x + r.high[i + 1]) / 10) === r.high[i],
  emission: (x + r.low[i]) % 10 + (x + r.high[i + 1]) % 10 === r.y[i]
})));
const failed = checks.filter(c => !c.low || !c.high || !c.emission);
console.log(JSON.stringify({
  status: "EXACT_ROW_IDENTITY_CHECKS_ONLY_NOT_EXHAUSTIVE_NOT_LEAN_ACCEPTED",
  checked_rows: rows.length,
  checked_cells: checks.length,
  failures: failed,
  does_not_prove_forcing_or_realization: true
}, null, 2));
if (failed.length) process.exitCode = 1;
