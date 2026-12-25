// One fixed source-centre boundary control; no search or census.
const half = [9,9,10,9,9,9,4,14,4,12];
function advance(q) {
  const carry = [0], digits = [];
  for (let i = 0; i < q.length; ++i) {
    const total = q[i] + carry[i];
    digits.push(total % 10);
    carry.push(Math.floor(total / 10));
  }
  const terminal = carry[q.length];
  if (terminal) digits.push(terminal);
  return {
    next: digits.map((d,i) => d + digits[digits.length-1-i]),
    carry, terminal
  };
}
const rows = [[...half, ...half.slice(0,-1).reverse()]], steps = [];
for (let k = 0; k < 5; ++k) {
  const step = advance(rows[k]);
  steps.push(step); rows.push(step.next);
}
const result = {
  status: "COMPUTATIONAL_ONLY_LEAN_DRAFT_UNCOMPILED",
  j: 6, u: 8, v: 9,
  widths: rows.map(r => r.length),
  carries: steps.map(s => s.terminal),
  rows,
  stepCarryArrays: steps.map(s => s.carry),
  finalLow: rows[5].every(x => x <= 9),
  state21At8: [2,3,4].map(k => [steps[k].carry[8], steps[k].carry[rows[k].length-8]])
};
console.log(JSON.stringify(result, null, 2));
