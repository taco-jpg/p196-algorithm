function row(q) {
  const c = [0], out = [];
  for (let i = 0; i < q.length; i++) { out.push((q[i] + c[i]) % 10); c.push(Math.floor((q[i] + c[i]) / 10)); }
  const ov = c[q.length], digits = out.concat(ov ? [ov] : []);
  const next = digits.map((x, i) => x + digits[digits.length - 1 - i]);
  return { q, c, out, ov, next, L: q.length };
}
function state(r, j) { return [r.ov, r.c[j] ?? 0, r.c[Math.max(0, r.L - j)], r.ov ? (r.L - j < r.L ? r.out[r.L - j] : r.ov) : -1, j > 0]; }
function equal(a, b) { return JSON.stringify(a) === JSON.stringify(b); }
function score(rows, j) {
  const s = rows.map(r => state(r, j));
  return 5 * (s[0][3] + s[0][1] + 10 * s[0][2]) + [8, 4, 2, 1].reduce((a, w, i) => a + w * (s[i + 1][1] + s[i + 1][2]), 0);
}
function inspect(q) {
  const rows = []; let word = q;
  for (let r = 0; r < 10; r++) { const rr = row(word); rows.push(rr); word = rr.next; }
  const pattern = [1, 0, 0, 0, 0, 1, 0, 1, 0];
  if (pattern.some((v, i) => rows[i].ov !== v)) return null;
  const j = (q.length + 1) / 2, S = score(rows, j), res = S % 11;
  if (res !== 0 && res !== 9) return null;
  const target = [[1, 1, 1, 0, true], [0, 0, 0, -1, true], [1, 0, 0, 0, true], [0, 0, 0, -1, true]];
  if (target.some((t, i) => !equal(state(rows[i + 5], j), t))) return null;
  return { q, j, upperScore: S, residue: res, rows: rows.map(r => ({ q: r.q, overflow: r.ov, state: state(r, j) })), DglobalBinary: rows[9].q.every(x => x === 0 || x === 11) };
}
function search(maxWidth) {
  let candidates = 0, physical = 0, first = null, full = null;
  const summaries = [];
  for (let L = 3; L <= maxWidth; L += 2) {
    let count = 0, hits = 0;
    const left = Array((L - 1) / 2).fill(0); left[0] = 10;
    function descend(p) {
      if (p < left.length) { for (let a = 0; a <= 18; a++) { left[p] = a; descend(p + 1); } return; }
      for (let b = 0; b <= 18; b += 2) {
        const q = [...left, b, ...left.slice().reverse()]; candidates++; count++;
        const found = inspect(q);
        if (found) { physical++; hits++; if (!first) first = found; if (found.DglobalBinary && !full) full = found; }
      }
    }
    descend(1); summaries.push({ width: L, candidates: count, hits });
  }
  return { candidates, physical, summaries, first, full };
}
console.log(JSON.stringify(search(9), null, 2));
