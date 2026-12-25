// Independent replay of one supplied complete word; no graph or orbit search.
const source = [9,9,10,9,9,9,4,8,7,5,9,13,2,2,13,9,5,7,8,4,9,9,9,10,9,9];
function normalize(q) {
  const carries = [0], outputs = [];
  for (let i = 0; i < q.length; i++) {
    const a = q[i] + carries[i];
    outputs.push(a % 10);
    carries.push(Math.floor(a / 10));
  }
  const width = q.length + (carries[q.length] === 0 ? 0 : 1);
  const extended = i => i < q.length ? outputs[i] : carries[q.length];
  const word = Array.from({length: width}, (_, i) =>
    extended(i) + extended(width - 1 - i));
  return {word, carry: carries[q.length], carries, outputs, width};
}
const rows = [source], normalizations = [];
for (let t = 0; t < 5; t++) {
  const result = normalize(rows[t]);
  normalizations.push(result);
  rows.push(result.word);
}
const value = q => q.reduceRight((n, a) => 10n * n + BigInt(a), 0n);
const j = 6, v = 13, L = source.length;
const records = rows.map((row, t) => ({
  row, width: row.length, value: value(row).toString(),
  mod9: Number(value(row) % 9n), mod3: Number(value(row) % 3n),
  mod11: Number(value(row) % 11n),
  admissible: row.length > 0 && row[0] > 0 &&
    row.every(a => Number.isInteger(a) && 0 <= a && a <= 18) &&
    row.every((a, i) => a === row[row.length - 1 - i]) &&
    (row.length % 2 === 0 || row[Math.floor(row.length / 2)] % 2 === 0)
}));
const e = rows[2], N = e.length;
const ce = normalizations[2].carries;
const ch = normalizations[3].carries;
const ck = normalizations[4].carries;
const cuts = Array.from({length: v - (j + 2) + 1}, (_, a) => a + j + 2).map(i => ({
  i, values: rows.slice(2).map(q => q[i]),
  low: [ce[i], ch[i], ck[i]],
  high: [ce[N-i], ch[N-i], ck[N-i]]
}));
console.log(JSON.stringify({
  status: "COMPUTATIONAL_REPLAY_ONLY_LEAN_WITNESS_PENDING",
  j, v, L, N, records, cuts,
  carries: normalizations.map(x => x.carry),
  prefix: source.slice(0,4),
  collar: source.slice(4,j).every(a => a === 9),
  marker: source[j],
  nextMarker: e[j+1],
  nineStrip: e.slice(j+2,v).every(a => a === 9),
  firstExit: e[v],
  finalSmall: rows[5].every(a => a <= 9)
}, null, 2));
