function inspectRetainedP13Rows(baseline) {
  if (baseline.counts.retained !== 100) throw Error("Expected saved100 baseline");
  const retained = baseline.all_records.filter(r => r.retained);
  const indices = retained.map(r => r.index);
  if (JSON.stringify(indices) !== JSON.stringify(baseline.retained_indices))
    throw Error("Saved order mismatch");
  const p13 = retained.filter(r => r.p_third === 13);
  const carryPremise = p13.filter(r => {
    const old = baseline.original_old_twenty[r.original_record.old_twenty_index];
    return old.q[2] === 14 && old.q_ports.high[3] === 0;
  });
  const modeCounts = rows => ({
    nongrowing_y: rows.filter(r => r.original_record.y_mode === 0).length,
    growing_y: rows.filter(r => r.original_record.y_mode === 1).length
  });
  return {
    schema: "saved-data-query-only-v1",
    status: "SOURCE_ONLY_NOT_RUN",
    input_retained_indices: indices,
    output_retained_indices: indices.slice(),
    input_count: retained.length,
    output_count: retained.length,
    rows_removed: 0,
    retained_modes: modeCounts(retained),
    p13_indices: p13.map(r => r.index),
    p13_old_fibers: [...new Set(p13.map(r => r.original_record.old_twenty_index))],
    p13_modes: modeCounts(p13),
    q14_high_zero_p13_indices: carryPremise.map(r => r.index),
    q14_high_zero_old_fibers: [...new Set(carryPremise.map(r => r.original_record.old_twenty_index))],
    q14_high_zero_modes: modeCounts(carryPremise),
    q14_high_zero_records: carryPremise.map(r => ({
      index: r.index,
      original_record: r.original_record,
      old_twenty: baseline.original_old_twenty[r.original_record.old_twenty_index]
    })),
    terminal_fourth_ports_present: false,
    claims: [
      "All saved100 records and their order remain unchanged.",
      "The new Lean consequence constrains extra SAME-terminal carry ports.",
      "The universal p.fourth4/p.high4=1 implication does not remove a saved row.",
      "No new transition census, graph expansion, orbit realization, or native proof was run.",
      "The q.third5 upper-bound question is outside this selected packet."
    ]
  };
}
