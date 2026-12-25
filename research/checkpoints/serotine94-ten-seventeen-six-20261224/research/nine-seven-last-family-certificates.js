// Bounded arithmetic review only; not a Lean compilation or word-existence search.
function reviewLastFamilyCertificates() {
  const rows = [];
  const ng = [["ng005",0,0,5,2,1],["ng0117",0,1,17,18,1],["ng114",1,1,4,11,1],["ng119",1,1,9,14,0],["ng0015",0,0,15,7,1],["ng012",0,1,2,11,0],["ng1015",1,0,15,7,0],["ng009",0,0,9,4,1],["ng017",0,1,7,13,1],["ng007",0,0,7,3,1],["ng0111",0,1,11,15,1],["ng117",1,1,7,13,0],["ng104",1,0,4,1,1],["ng003",0,0,3,1,1],["ng0115",0,1,15,17,1],["ng1113",1,1,13,16,0],["ng101",1,0,1,0,0]];
  for (const [name, lo, hi, out, value, bit] of ng) {
    for (let a = 0; a < 19; ++a) for (let u = 0; u < 2; ++u) {
      const premise = hi === Math.floor((a + u) / 10) &&
        (a + lo) % 10 + (a + u) % 10 === out;
      rows.push({name, a, u, premise, conclusion: a === value && u === bit});
    }
  }
  for (let a = 0; a < 19; ++a) for (let u = 0; u < 2; ++u) {
    const h = Math.floor((a + u) / 10);
    const z = a % 10 + (7 + h) % 10;
    rows.push({name: "growth_a_second", a, u,
      premise: (a + 1) % 10 + (15 + h) % 10 === 8,
      conclusion: a === 2 || a === 11});
    rows.push({name: "growth_a_fourth", a, u,
      premise: (a + 1) % 10 + (15 + h) % 10 === 5,
      conclusion: a === 9 && u === 0});
    rows.push({name: "growth_a_fifth", a, u,
      premise: h === 0 && (a + 1) % 10 + 9 === 17,
      conclusion: a === 7});
    rows.push({name: "growth_a_sixth", a, u,
      premise: z === 4 || z === 9,
      conclusion: z === 9 && ((a === 2 && h === 0) || (a === 11 && h === 1))});
    rows.push({name: "growth_u_second", a, u,
      premise: (a + 1) % 10 + (16 + h) % 10 === 11,
      conclusion: a === 4 || a === 13});
  }
  for (let k = 0; k < 2; ++k) for (let a = 0; a < 19; ++a)
    for (let u = 0; u < 2; ++u) {
      const h = Math.floor((a + u) / 10);
      rows.push({name: "growth_a_third", k, a, u,
        premise: (a + k) % 10 + (2 + 9 * k + h) % 10 === 8,
        conclusion: a === 6 || a === 15});
      rows.push({name: "growth_u_third", k, a, u,
        premise: (a + k) % 10 + (4 + 9 * k + h) % 10 === 7,
        conclusion: a === 3 || a === 12});
      rows.push({name: "growth_u_fourth_delay", k, a, u,
        premise: (a + k) % 10 + (3 + 9 * k + h) % 10 === 4,
        conclusion: (a + u) % 10 <= 2});
    }
  return {scope: "25 closed Fin certificates; no word search",
    status: "COMPUTED_ARITHMETIC_ONLY", certificates: 25,
    assignments: rows.length, failures: rows.filter(r => r.premise && !r.conclusion), rows};
}
