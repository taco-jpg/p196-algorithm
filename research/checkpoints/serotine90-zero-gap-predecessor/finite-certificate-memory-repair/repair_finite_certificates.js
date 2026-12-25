"use strict";

/*
Source-only deterministic repair for the finite StackState certificates.
No Lean invocation, proof execution, native evaluation, repository mutation,
or binary payload access occurs in this generator.
The caller supplies the complete original source text.
*/
function repairFiniteCertificates(source) {
  const chunkSize = 8;
  const startMarker = "private theorem first_certificate";
  const endMarker = "private theorem checked_transfer";
  const start = source.indexOf(startMarker);
  const end = source.indexOf(endMarker, start);
  if (start < 0 || end <= start ||
      source.indexOf(startMarker, start + startMarker.length) >= 0)
    throw new Error("Certificate section is absent or nonunique");
  const originalSection = source.slice(start, end);
  if (!originalSection.includes("private theorem prefix_certificate") ||
      !originalSection.includes("private theorem suffix_certificate") ||
      !originalSection.includes("private theorem certificate_at"))
    throw new Error("Unexpected original certificate section");
  const roles = [
    { name: "first_certificate", source: "cut1", target: "cut2", out: 9, nine: true },
    ...Array.from({ length: 12 }, (_, n) => {
      const i = n + 2;
      return { name: "prefix_" + String(i).padStart(2, "0") + "_certificate",
        source: "cut" + i, target: i === 13 ? "stableNine" : "cut" + (i + 1),
        out: i === 2 ? 10 : 9, nine: false };
    }),
    { name: "stable_certificate", source: "stableNine", target: "stableNine", out: 9, nine: false },
    ...[4, 8, 7, 5, 9, 13].map((out, n) => {
      const i = n + 17;
      return { name: "suffix_" + i + "_certificate",
        source: i === 17 ? "stableNine" : "cut" + i, target: "cut" + (i + 1),
        out, nine: false };
    })
  ];
  function table(name) {
    const marker = "private def " + name + " : List StackState := [";
    const a = source.indexOf(marker);
    const b = source.indexOf("\n]", a);
    if (a < 0 || b < a) throw new Error("Missing literal table " + name);
    return source.slice(a + marker.length, b).match(/⟨[^⟩]+⟩/g) || [];
  }
  function appendExpression(names) {
    return names.reduceRight((rest, x) => rest ? x + " ++ (" + rest + ")" : x, "");
  }
  function proofExpression(names) {
    return names.reduceRight((rest, x) =>
      rest ? "(stepCheck_append " + x + " " + rest + ")" : x, "");
  }
  let replacement = [
    "/- Each closed decision covers at most eight source states.",
    "   The original tables and checker remain unchanged. -/",
    "private theorem stepCheck_append",
    "    {left right target : List StackState} {out : Nat} {needNine : Bool}",
    "    (hl : stepCheck left target out needNine = true)",
    "    (hr : stepCheck right target out needNine = true) :",
    "    stepCheck (left ++ right) target out needNine = true := by",
    "  unfold stepCheck at hl hr ⊢",
    "  rw [List.all_append, hl, hr]",
    "",
    "private theorem stepCheck_source_eq",
    "    {source chunks target : List StackState} {out : Nat} {needNine : Bool}",
    "    (hsource : source = chunks)",
    "    (hchunks : stepCheck chunks target out needNine = true) :",
    "    stepCheck source target out needNine = true := by",
    "  cases hsource",
    "  exact hchunks",
    "",
    ""
  ].join("\n");
  const partitions = [];
  for (const role of roles) {
    const states = table(role.source);
    if (!states.length) throw new Error("Empty source table " + role.source);
    const blockNames = [], proofNames = [], blocks = [];
    const prefix = role.name.replace(/_certificate$/, "");
    for (let offset = 0; offset < states.length; offset += chunkSize) {
      const number = String(offset / chunkSize).padStart(2, "0");
      const name = prefix + "_block_" + number;
      const proof = name + "_certificate";
      const selected = states.slice(offset, offset + chunkSize);
      blockNames.push(name); proofNames.push(proof);
      blocks.push({ name, theorem: proof, offset, take: chunkSize,
        state_count: selected.length, candidate_count: selected.length * 19 * 16,
        states: selected });
      replacement += [
        "private def " + name + " : List StackState :=",
        "  (" + role.source + ".drop " + offset + ").take " + chunkSize,
        "",
        "private theorem " + proof + " :",
        "    stepCheck " + name + " " + role.target + " " + role.out + " " + role.nine + " = true := by decide",
        "",
        ""
      ].join("\n");
    }
    const chunks = appendExpression(blockNames);
    const proof = proofExpression(proofNames);
    replacement += [
      "private theorem " + role.name + " :",
      "    stepCheck " + role.source + " " + role.target + " " + role.out + " " + role.nine + " = true := by",
      "  exact stepCheck_source_eq",
      "    (source := " + role.source + ")",
      "    (chunks := " + chunks + ")",
      "    (target := " + role.target + ") (out := " + role.out + ") (needNine := " + role.nine + ")",
      "    (by rfl)",
      "    " + proof,
      "",
      ""
    ].join("\n");
    const reconstructed = blocks.flatMap(x => x.states);
    if (JSON.stringify(reconstructed) !== JSON.stringify(states))
      throw new Error("Source partition mismatch for " + role.name);
    partitions.push({ ...role, state_count: states.length,
      candidate_count: states.length * 19 * 16, chunks, blocks,
      ordered_partition_exact: true });
  }
  let certificateAt = originalSection.slice(originalSection.indexOf("private theorem certificate_at"));
  for (let n = 0; n < 12; n++) {
    const from = "(List.all_eq_true.mp prefix_certificate) " + n + " (List.mem_range.mpr (by decide))";
    const to = "prefix_" + String(n + 2).padStart(2, "0") + "_certificate";
    if (certificateAt.split(from).length !== 2) throw new Error("Unexpected prefix consumer " + n);
    certificateAt = certificateAt.replace(from, to);
  }
  for (let n = 0; n < 6; n++) {
    const from = "(List.all_eq_true.mp suffix_certificate) " + n + " (List.mem_range.mpr (by decide))";
    const to = "suffix_" + (n + 17) + "_certificate";
    if (certificateAt.split(from).length !== 2) throw new Error("Unexpected suffix consumer " + n);
    certificateAt = certificateAt.replace(from, to);
  }
  replacement += certificateAt;
  const output = source.slice(0, start) + replacement + source.slice(end);
  const inverse = output.slice(0, start) + originalSection + output.slice(start + replacement.length);
  if (inverse !== source) throw new Error("Whole-source inverse mismatch");
  return { output, chunkSize, start, originalSection, replacement, partitions,
    leaf_count: partitions.reduce((n, p) => n + p.blocks.length, 0),
    unique_candidate_count: partitions.reduce((n, p) => n + p.candidate_count, 0),
    maximum_leaf_candidate_count: Math.max(...partitions.flatMap(p => p.blocks.map(b => b.candidate_count))),
    inverse_exact: true };
}
