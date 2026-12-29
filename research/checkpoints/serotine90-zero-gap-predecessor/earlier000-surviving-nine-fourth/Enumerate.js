function fourthNineRows() {
  const rows = [];
  for (let u = 0; u <= 18; u++) for (let x = 0; x <= 1; x++)
  for (let y = 0; y <= 1; y++) for (let z = 0; z <= 1; z++) {
    const v = 2*u + x - 10*(Math.floor(u/10) + 1);
    const r = 2*v + 1 + y - 10*Math.floor((v+1)/10);
    const g = 2*r + z - 10*(Math.floor(r/10) + 1);
    if (v < 0 || r < 0 || g < 0 ||
        Math.floor((u+x)/10) !== 1 ||
        Math.floor((v+y)/10) !== 0 ||
        Math.floor((r+z)/10) !== 1) continue;
    rows.push({u,v,r,g,x,y,z});
  }
  return rows;
}
