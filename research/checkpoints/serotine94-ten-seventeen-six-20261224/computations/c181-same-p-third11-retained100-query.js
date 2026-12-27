function inspectRetainedP11Rows(baseline) {
  const retained = baseline.all_records.filter(r => r.retained);
  const indices = retained.map(r => r.index);
  if (retained.length !== 100 ||
      JSON.stringify(indices) !== JSON.stringify(baseline.retained_indices))
    throw Error("Saved100 identity or order mismatch");
  const selected = retained.filter(r => r.p_third === 11 && r.q_third === 12);
  const modes = rows => ({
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
    retained_modes: modes(retained),
    selected_indices: selected.map(r => r.index),
    selected_old_fibers: [...new Set(selected.map(r => r.original_record.old_twenty_index))],
    selected_modes: modes(selected),
    selected_records: selected.map(r => ({
      index: r.index,
      original_record: r.original_record,
      old_twenty: baseline.original_old_twenty[r.original_record.old_twenty_index]
    })),
    terminal_high_ports_present: false,
    precision: "Only saved input rows are queried. The new SAME-terminal h.high3 law does not delete an old row. No transition census, original-orbit realization or native proof was run."
  };
}
