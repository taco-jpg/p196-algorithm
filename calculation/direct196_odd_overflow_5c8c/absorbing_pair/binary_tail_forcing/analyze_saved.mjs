// Saved-node predicate only. This file does not enumerate outgoing columns.
export function matchesBinaryTailForcing(ports) {
  if (!Array.isArray(ports) || ports.length !== 10) return false;
  const p = ports.slice(1);
  const pair = (i,l,h) => p[i][0] === l && p[i][1] === h;
  return p[0][2] <= 2 &&
    pair(1,0,1) && pair(2,1,0) && pair(3,0,1) && pair(4,1,0) &&
    pair(5,0,0) && p[5][2] === 9 &&
    pair(6,1,1) && pair(7,1,1) && p[7][2] === 0 && pair(8,0,0);
}
export function analyzeSaved(records, classified) {
  const survivors = classified.filter(x => !Object.values(x.flags).some(Boolean));
  const matching = survivors.filter(x => matchesBinaryTailForcing(JSON.parse(records[x.index].state)));
  return {
    old_survivors: survivors.length,
    old_mask7_survivors: survivors.filter(x=>x.mask===7).length,
    new_matching: matching.length,
    new_mask7_matching: matching.filter(x=>x.mask===7).length,
    records: matching.map(x=>({...x,ports:JSON.parse(records[x.index].state)}))
  };
}
