function enumerate000Second() {
  const rows = [];
  for (const H of [10, 11]) for (let a = 0; a <= 18; ++a)
    for (const x of [0, 1]) for (const y of [0, 1]) for (const z of [0, 1]) {
      if (Math.floor((a + x) / 10) !== 0) continue;
      const b = 2 * a + x - 10 * Math.floor(a / 10);
      if (b < 0 || b > 18 || Math.floor((b + y) / 10) !== 1) continue;
      const c = 2 * b + y - 10 * (Math.floor(b / 10) + 1);
      if (c < 0 || c > 18 || Math.floor((c + z) / 10) !== H - 10) continue;
      const d = 2 * c + z - 10 * (Math.floor(c / 10) + H - 10);
      if (d < 0 || d > 18) continue;
      rows.push({G0:H,U1:a,V1:b,R1:c,G1:d,backU2:x,backV2:y,backR2:z});
    }
  return {rows, byHead:[10,11].map(H=>({G0:H,
    count:rows.filter(r=>r.G0===H).length,
    outputSecond:[...new Set(rows.filter(r=>r.G0===H).map(r=>r.G1))].sort((a,b)=>a-b)
  }))};
}
