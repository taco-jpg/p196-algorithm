function projectAcceptedOLookup436(sourceMap, projection) {
  const tables = {};
  for (const [role, source] of Object.entries(sourceMap)) {
    const start = source.indexOf("def rankTree : RankTree :=");
    if (start < 0) throw Error("Missing literal rankTree: " + role);
    const suffix = source.slice(start);
    const next = suffix.slice(1).search(/\n(?:def|(?:private\s+)?theorem)\s/);
    const literal = next < 0 ? suffix : suffix.slice(0, next + 1);
    const entries = [...literal.matchAll(/RankTree\.node\s+(\d+)\s+(\[[\d,\s]+\])\s+(\d+)/g)].map(m => ({
      key: m[1], word: JSON.parse(m[2]), rank: Number(m[3]), literal: m[0]
    }));
    if (!entries.length) throw Error("Empty literal extraction: " + role);
    const index = new Map();
    for (const entry of entries) {
      const key = JSON.stringify(entry.word);
      if (index.has(key)) throw Error("Duplicate literal word in " + role);
      index.set(key, entry);
    }
    tables[role] = { entries, index };
  }
  const lookup = word => Object.fromEntries(Object.entries(tables).map(([role,t]) => [role, t.index.get(JSON.stringify(word)) || null]));
  const selected = projection.selected.map(item => ({word:item.word,saved_rank:item.rank,matches:lookup(item.word)}));
  const closure = projection.closure.map(item => ({word:item.word,saved_rank:item.rank,matches:lookup(item.word)}));
  return {
    operation:"Literal word/rank projection only; no inverse evaluation, rank assignment, or proof execution.",
    table_sizes:Object.fromEntries(Object.entries(tables).map(([role,t])=>[role,t.entries.length])),
    selected, closure,
    selected_accepted_matches:selected.filter(x=>Object.values(x.matches).some(Boolean)).length,
    closure_accepted_matches:closure.filter(x=>Object.values(x.matches).some(Boolean)).length,
    closure_unmatched:closure.filter(x=>!Object.values(x.matches).some(Boolean)).map(x=>({word:x.word,saved_rank:x.saved_rank}))
  };
}
