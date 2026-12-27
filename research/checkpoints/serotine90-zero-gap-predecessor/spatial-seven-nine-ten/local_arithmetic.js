"use strict";
function spatial7910Diagnostic() {
  const outputs = [7, 9, 10];
  const rows = [];
  for (const a of [0, 1]) for (const b of [0, 1]) {
    let states = [{ a, b, coeff: [], low: [a], high: [b] }];
    const counts = [];
    for (let j = 0; j < outputs.length; j++) {
      const next = [];
      for (const s of states) for (let q = 0; q <= 18; q++) for (const hNext of [0, 1]) {
        const l = s.low[j], h = s.high[j];
        const lNext = Math.floor((q + l) / 10);
        if (h !== Math.floor((q + hNext) / 10)) continue;
        if (outputs[j] + 10 * (lNext + h) !== 2 * q + l + hNext) continue;
        next.push({ a, b, coeff: [...s.coeff, q], low: [...s.low, lNext], high: [...s.high, hNext] });
      }
      states = next;
      counts.push(states.length);
    }
    for (const s of states) rows.push({ ...s, stage_counts: counts });
  }
  const q = [3, 9, 15, 0, 15, 9, 3], L = q.length, carry = [0];
  for (const v of q) carry.push(Math.floor((v + carry[carry.length - 1]) / 10));
  const digits = q.map((v, i) => (v + carry[i]) % 10);
  const output = digits.map((v, i) => v + digits[L - 1 - i]);
  const sourceDigits = [0, 0, 6, 0, 9, 9, 3];
  const columnSums = sourceDigits.map((v, i) => v + sourceDigits[L - 1 - i]);
  const number = BigInt(sourceDigits.slice().reverse().join(""));
  const reverse = BigInt(sourceDigits.join(""));
  return {
    schema: "p196-spatial-seven-nine-ten-local-check-v1",
    status: "PURE_JS_NECESSARY_CELL_CHECK_AND_EXPLICIT_FINITE_COUNTEREXAMPLE",
    rows,
    physical: {
      q, L, i: 0, carry, digits, output,
      admissible: {
        width_positive: L > 0,
        outer_positive: q[0] > 0,
        bounded: q.every(v => 0 <= v && v <= 18),
        symmetric: q.every((v, i) => v === q[L - 1 - i]),
        even_center: q.every((v, i) => i !== L - 1 - i || v % 2 === 0)
      },
      room: 2 < L, nongrowing: carry[L] === 0,
      original_four_case: [[3,14,14],[13,14,4],[3,4,15],[13,4,5]],
      outside_original_four: ![[3,14,14],[13,14,4],[3,4,15],[13,4,5]].some(a => a.every((v, i) => v === q[i])),
      source_digits_low_first: sourceDigits,
      decimal_column_sums: columnSums,
      decimal_number: number.toString(),
      decimal_reverse: reverse.toString(),
      decimal_next: (number + reverse).toString()
    },
    qualification: "Local enumeration is not a Lean proof or an actual196 occurrence claim. Only the one explicit finite row is asserted realizable here.",
    operations: { provider: 0, native: 0, refs: 0 }
  };
}
