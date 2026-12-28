function propagateNewZeroRanks(input) {
  const key = w => w.join(",");
  const rows = new Map(), ranks = new Map(), reverse = new Map();
  for (const row of input.rows) {
    const k = key(row.word);
    if (rows.has(k)) throw new Error("Duplicate saved target " + k);
    rows.set(k, row);
    for (const p of new Set(row.predecessors.map(key))) {
      if (!reverse.has(p)) reverse.set(p, []);
      reverse.get(p).push(k);
    }
  }
  for (const a of input.old_rank_boundaries) {
    const k = key(a.word);
    if (ranks.has(k) && ranks.get(k).rank !== a.rank) throw new Error("Old rank conflict " + k);
    ranks.set(k, {word:a.word,rank:a.rank,origin:"unchanged_old_boundary",source:a.source});
  }
  const queue = [], seedKeys = new Set();
  for (const a of input.new_zero_seeds) {
    const k = key(a.word);
    if (a.rank !== 0 || !rows.has(k) || rows.get(k).predecessors.length !== 0 || ranks.has(k) || seedKeys.has(k)) throw new Error("Invalid new empty seed " + k);
    ranks.set(k, {word:a.word,rank:0,origin:"reused_new_empty_seed"});
    seedKeys.add(k); queue.push(k);
  }
  const derived = [], trace = [];
  let candidateChecks=0, skippedKnown=0;
  for (let h=0;h<queue.length;h++) {
    const trigger=queue[h];
    for (const k of reverse.get(trigger) || []) {
      if (ranks.has(k)) { skippedKnown++; continue; }
      candidateChecks++;
      const row=rows.get(k), ps=row.predecessors.map(key);
      const unresolved=ps.filter(p => !ranks.has(p));
      if (unresolved.length) {
        trace.push({word:row.word,trigger:trigger.split(",").map(Number),unresolved:unresolved.map(p=>p.split(",").map(Number))});
        continue;
      }
      const dependencies=ps.map(p=>ranks.get(p));
      if (!dependencies.length) throw new Error("Unseeded empty row reached");
      const rank=1+Math.max(...dependencies.map(d=>d.rank));
      const node={word:row.word,rank,predecessors:row.predecessors,source:row.source,dependencies,trigger:trigger.split(",").map(Number),origin:"new_dependent_rank"};
      ranks.set(k,{word:row.word,rank,origin:"new_dependent_rank"});
      derived.push(node); queue.push(k);
    }
  }
  return {schema:"p196-D17-new-zero-dependent-rank-result-v1",status:"COMPUTATIONAL_EVIDENCE_NO_NATIVE",new_seed_count:seedKeys.size,derived,blocked_trace:trace,root_status:input.roots.map(word=>({word,rank:ranks.get(key(word))?.rank??null,status:ranks.has(key(word))?"KNOWN_BOUNDARY_OR_NEW_DERIVATION":"UNRESOLVED"})),counts:{saved_rows:rows.size,old_rank_boundaries:input.old_rank_boundaries.length,seeds:seedKeys.size,new_derived:derived.length,candidate_checks:candidateChecks,skipped_known:skippedKnown},operations:{inverse:0,old_rank_recalculation:0,cycle_search:0},qualification:"Only dependency propagation from54 previously saved rank0 rows ran. Existing ranks were reused unchanged. No P196 verdict."};
}
