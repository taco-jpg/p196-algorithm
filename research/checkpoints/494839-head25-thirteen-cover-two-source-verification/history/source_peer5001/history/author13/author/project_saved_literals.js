function projectForced24Heads(input) {
  if (input.source_rows.length !== 4504) throw new Error("fixed source-row count");
  const groups = new Map();
  input.source_rows.forEach((row, source_index) => {
    if (row.length !== 15 || row.some(n => !Number.isSafeInteger(n) || n < 0 || n > 18)) {
      throw new Error("fixed natural literal domain");
    }
    const head = row.slice(0, 13), key = JSON.stringify(head);
    if (!groups.has(key)) groups.set(key, {head, source_indices: []});
    groups.get(key).source_indices.push(source_index);
  });
  const rows = [...groups.values()].sort((a,b) => {
    for (let i=0;i<13;i++) if (a.head[i] !== b.head[i]) return a.head[i]-b.head[i];
    return 0;
  });
  if (rows.length !== 34) throw new Error("fixed projection cardinality");
  return {
    operation: "LITERAL_TAKE13_PROJECTION_ONLY",
    source_rows: 4504, source_depth: 15, projected_depth: 13,
    distinct_heads: rows.length,
    groups: rows,
    physical_transition_calls: 0,
    carry_or_guard_evaluations: 0,
    proof_evaluations: 0
  };
}
