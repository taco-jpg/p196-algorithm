export function inspectSavedFork(savedChain, oldRankSource, earlierRankSource) {
  const nodes = source => [...source.matchAll(/RankTree\.node\s+(\d+)\s+\[([\d,\s]+)\]\s+(\d+)/g)]
    .map(m => ({key: Number(m[1]), word: m[2].split(",").map(x => Number(x.trim())), rank: Number(m[3])}));
  const oldNodes = nodes(oldRankSource), earlyNodes = nodes(earlierRankSource);
  if (oldNodes.length !== 194 || earlyNodes.length !== 101) throw new Error("Original tree counts differ");
  const branch = savedChain.branch;
  const words = branch.sources.map(w => w.split(",").map(Number));
  const lookup = (table, word) => table.find(r => JSON.stringify(r.word) === JSON.stringify(word)) || null;
  if (branch.rows.length !== 32 || new Set(branch.rows.map(r => JSON.stringify(r.source))).size !== 16)
    throw new Error("Saved fork size differs");
  return {
    target: branch.target, source_count: words.length, port_count: branch.rows.length,
    all_saved_ports_growth: branch.rows.every(r => r.carry === 1),
    lookups: words.map(word => ({word, old194: lookup(oldNodes, word), earlier101: lookup(earlyNodes, word)})),
    growth5_cut_matches: words.filter(w => JSON.stringify(w) === "[4,18,5,4,13]" || JSON.stringify(w) === "[4,18,5,4,15]"),
    direct_accepted_four_column_matches: words.filter(w => w[0] === 10 && (w[1] === 6 || w[1] === 15)),
    new_inverse_queries: 0, new_orbit_queries: 0
  };
}
