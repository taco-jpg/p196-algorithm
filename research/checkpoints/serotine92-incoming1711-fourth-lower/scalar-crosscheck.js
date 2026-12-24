// Supporting local cross-check; general proof is Incoming1711FourthLower.lean.txt.
const tuples = [];
for (let q1 = 0; q1 <= 18; q1++)
for (let q2 = 0; q2 <= 18; q2++)
for (let h1 = 0; h1 <= 1; h1++)
for (let h2 = 0; h2 <= 1; h2++)
for (let h3 = 0; h3 <= 1; h3++) {
  const c2 = Math.floor((q1 + 1) / 10);
  if (h1 !== Math.floor((q1 + h2) / 10)) continue;
  if (h2 !== Math.floor((q2 + h3) / 10)) continue;
  if ((q1 + 1) % 10 + h1 !== 7) continue;
  if ((q2 + c2) % 10 + (q1 + h2) % 10 !== 11) continue;
  tuples.push({q1, q2, h1, h2, h3, c2, delayed: (q2 + h3) % 10});
}
console.log(JSON.stringify({tuples, min: Math.min(...tuples.map(x => x.delayed))}, null, 2));
