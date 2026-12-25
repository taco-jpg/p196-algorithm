export function collectClosedGrandparentClosure(focusedRows, graph, closedRanks, oldFiveNodes, elevenClosure) {
  const old5 = Object.fromEntries(oldFiveNodes.map(n => [n.word, n.rank]));
  const old6 = Object.fromEntries(elevenClosure.nodes.filter(n => n.reuse_five_rank == null && !n.reuse_cut3_leaf).map(n => [n.word.join(","), n.rank]));
  const roots = [...new Set(focusedRows.flatMap(x => x.alternatives.filter(a => a.closedRank !== null).map(a => a.word)))];
  const seen = new Set(), todo = [...roots], nodes = [];
  while (todo.length) {
    const key = todo.pop();
    if (seen.has(key)) continue;
    seen.add(key);
    if (!graph[key] || closedRanks[key] == null) throw Error("Incomplete saved closure: " + key);
    const word = key.split(",").map(Number);
    const a = old5[word.slice(0, 5).join(",")];
    const b = key === "5,3,4,11,0,16" ? 0 : old6[key];
    nodes.push({...graph[key], word, rank: closedRanks[key], reuse_five_rank: a ?? null, reuse_eleven_rank: b ?? null});
    todo.push(...graph[key].sources);
  }
  return {roots: roots.map(k => k.split(",").map(Number)), nodes,
    full_palindromes: nodes.filter(n => n.word.join(",") === [...n.word].reverse().join(",")).map(n => n.word),
    new_queries: 0, source_graph: "e4605a799e4f93546df5bb3ede3400568516122d", status: "SAVED_DATA_ONLY"};
}
