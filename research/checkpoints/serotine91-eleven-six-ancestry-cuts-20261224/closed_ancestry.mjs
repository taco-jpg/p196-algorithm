export function closedRanks(graph) {
  const reverse = {}, pending = {}, rank = {}, queue = [];
  for (const [p, row] of Object.entries(graph)) {
    pending[p] = row.sources.length;
    if (!row.sources.length) { rank[p] = 0; queue.push(p); }
    for (const q of row.sources) (reverse[q] ??= []).push(p);
  }
  for (let i = 0; i < queue.length; ++i) {
    const q = queue[i];
    for (const p of reverse[q] || []) if (--pending[p] === 0) {
      rank[p] = 1 + Math.max(...graph[p].sources.map(s => rank[s]));
      queue.push(p);
    }
  }
  return rank;
}
export function closure(graph, roots, rank) {
  const seen = new Set(), todo = roots.map(w => w.join(","));
  while (todo.length) {
    const p = todo.pop();
    if (seen.has(p)) continue;
    if (rank[p] === undefined) throw Error("Open ancestry: " + p);
    seen.add(p); todo.push(...graph[p].sources);
  }
  return [...seen].map(p => ({ word: p.split(",").map(Number), rank: rank[p],
    rows: graph[p].rows, sources: graph[p].sources }));
}
