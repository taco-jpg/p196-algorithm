// Serialize the existing saved literals; never compute reverse-add or new rows.
// Inputs are the parsed result_429_2000.json, frozen GenericTraceCore fragment,
// and frozen CertificateFooter fragment stored beside this serializer.
export function serializeSavedRows(saved, core, footer) {
  if (saved.values.length !== 1572 || saved.checks !== 1571 ||
      saved.anchor.time !== 429 || saved.last_time !== 2000 ||
      saved.values[0] !== saved.anchor.value || saved.prior_rows_recomputed !== 0)
    throw new Error("Saved interval or anchor mismatch");
  for (const value of saved.values)
    if (typeof value !== "string" || !/^[1-9][0-9]*$/.test(value))
      throw new Error("Expected a positive decimal literal");
  const chunks = [];
  for (let s = 1; s < saved.values.length; s += 32)
    chunks.push({start: saved.values[s - 1], values: saved.values.slice(s, s + 32)});
  const id = i => String(i).padStart(2, "0");
  const parts = [core, "\n/- Saved literal rows only. Each check advances from its literal start;\nno certificate below evaluates orbit 196 before time 429. -/\n"];
  chunks.forEach((c, i) => {
    const n = id(i);
    parts.push("\nprivate def start_" + n + " : Nat := " + c.start + "\n\nprivate def chunk_" + n + " : List Nat :=\n  [" + c.values.join(",\n   ") + "]\n\nprivate theorem chunk_" + n + "_checked : traceCheck safe start_" + n + " chunk_" + n + " = true := by\n  decide\n");
  });
  for (let i = 0; i < chunks.length - 1; i++)
    parts.push("\nprivate theorem chunk_" + id(i) + "_last :\n    traceLast start_" + id(i) + " chunk_" + id(i) + " = start_" + id(i+1) + " := by\n  rfl\n");
  parts.push("\nprivate def remainingRows : List Nat :=\n  " + chunks.map((_, i) => "chunk_" + id(i)).join(" ++ ") + "\n\nprivate theorem remainingRows_length : remainingRows.length = 1571 := by\n  decide\n\nprivate theorem remainingRows_checked : traceCheck safe start_00 remainingRows = true := by\n  simp only [remainingRows, traceCheck_append,\n    " + chunks.map((_, i) => "chunk_" + id(i) + "_checked" + (i < chunks.length - 1 ? ", chunk_" + id(i) + "_last" : "")).join(",\n    ") + ", Bool.true_and]\n");
  parts.push(footer);
  return parts.join("");
}
