// Local scalar custody: no orbit, width, or whole-row existence search.
const rows = [];
for (const a of [0, 1]) for (const b of [0, 1]) {
  const target = [11, 5 + 9*a, 2 + 9*b, 14, 9];
  let states = [{low: [0], high: [0], coeff: []}];
  for (let i = 0; i < 5; i++) {
    const next = [];
    for (const s of states) for (let x = i === 0 ? 1 : 0; x <= 18; x++)
      for (const h of [0, 1]) {
        if (Math.floor((x+h)/10) !== s.high[i]) continue;
        if ((x+s.low[i])%10 + (x+h)%10 !== target[i]) continue;
        next.push({low: [...s.low, Math.floor((x+s.low[i])/10)],
          high: [...s.high, h], coeff: [...s.coeff, x]});
      }
    states = next;
  }
  rows.push({a, b, target, local_solutions: states});
}
console.log(JSON.stringify({status: "COMPUTATIONAL_SANITY_ONLY_NOT_LEAN_VERIFIED",
  scope: "Five fixed nongrowth local cells only; no global row occurrence asserted.",
  total_local_solutions: rows.reduce((n,r) => n+r.local_solutions.length, 0),
  rows}, null, 2));
