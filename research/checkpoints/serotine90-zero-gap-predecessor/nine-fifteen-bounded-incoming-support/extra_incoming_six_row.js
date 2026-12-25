function sixthIncomingAdvance(entries, out, sg, i, j, fixed = {}) {
  const clocks = [sg, 0, 1, 0, 1, 0];
  const found = new Map();
  const m = j + 6;
  for (const entry of entries) {
    const state = entry.state, columns = [], ports = [];
    function layer(k, x) {
      if (x > 18 || (fixed[k] !== undefined && x !== fixed[k])) return;
      const low = state[7 + 2*k], high = state[8 + 2*k];
      const previous = k === 0 ? state[0] : k === 1 ? state[1] : k === 2 ? state[2] : state[3];
      for (let nextHigh = 0; nextHigh <= 1; nextHigh++) {
        if (high !== Math.floor((x + nextHigh)/10)) continue;
        const nextLow = Math.floor((x + low)/10);
        if (k === 0 && sg === 1 && i === m-1 &&
            !(x%2 === 0 && nextLow === high && nextHigh === low)) continue;
        const y = clocks[k] ?
          (x + low)%10 + (i === 0 ? 1 : (previous + high)%10) :
          (x + low)%10 + (x + nextHigh)%10;
        columns[k] = x;
        ports[2*k] = nextLow;
        ports[2*k+1] = nextHigh;
        if (k < 5) { layer(k+1, y); continue; }
        if (y !== out) continue;
        if (sg === 0 && i === m) {
          if (ports[10] !== ports[11]) continue;
          let ok = true;
          for (const [a, prevIndex, lowIndex] of [[0,0,4],[1,1,5],[2,2,6]]) {
            ok = ok && columns[a] === state[prevIndex] &&
              state[7+2*a] === state[8+2*a] && ports[2*a+1] === state[lowIndex];
          }
          for (const a of [3,4]) {
            ok = ok && columns[a]%2 === 0 &&
              ports[2*a] === state[8+2*a] && ports[2*a+1] === state[7+2*a];
          }
          if (!ok) continue;
        }
        const next = [columns[0], columns[1], columns[2], columns[4],
          state[7], state[9], state[11], ...ports];
        const key = next.join(",");
        if (!found.has(key)) found.set(key, {
          state: next,
          source_path: [...entry.source_path, columns[0]],
          r_path: [...entry.r_path, columns[1]]
        });
      }
    }
    for (let x = i === 0 ? 1 : 0; x <= 18; x++) layer(0,x);
  }
  return [...found.values()];
}
function sixthIncomingExplore(j, sg, stateCap = 60000) {
  const clocks = [sg,0,1,0,1,0], m = j+6;
  let entries = [{state:[0,0,0,0,0,0,0,...clocks.flatMap(c=>[0,c])],source_path:[],r_path:[]}];
  const counts = [];
  const end = sg === 0 ? m : m-1;
  for (let i=0;i<=end;i++) {
    const out = i<j ? (i===2?10:9) : [4,17,16,5,9,13,2][i-j];
    const fixed = i===0 ? {2:15,3:6,4:13,5:4} :
      i===1 ? {3:12,4:5,5:9} :
      i===2 ? {3:14,4:9,5:15} :
      i===3 ? {3:9,4:9,5:9} : {};
    entries = sixthIncomingAdvance(entries,out,sg,i,j,fixed);
    counts.push({i,out,states:entries.length});
    if (entries.length>stateCap) return {j,sg,status:"STATE_CAP",counts};
  }
  if (sg === 0) return {j,sg,status:"COMPLETE",counts,entries};
  const projected=entries.map(e=>({
    state:[e.state[1],e.state[2],e.state[3],e.state[5],e.state[6],...e.state.slice(9)],
    path:e.r_path,
    source_path:e.source_path
  }));
  return {j,sg,status:"SOURCE_CLOSED_LAST_FIVE_CELL_PENDING",counts,projected};
}
