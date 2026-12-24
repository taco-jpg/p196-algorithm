# Exact22 recorded-proof extraction

This packet reads only completed proof-check artifact17767964956, SHA256 `96cd630629daf5b1c3204d6563c84847b7bfe94bc86826baf07d2167ff24370a`. It does not rerun SAT, arithmetic trajectories, or DRAT validation.

The source inventories the recorded LRAT, fetches every referenced initial clause through the saved original DIMACS offsets, and retains exact clause IDs, literal order, variable keys, and source-family intervals. Every learned action remains in order with a dense new ID; signed hints use the same mapping. Only deletion targets absent from the compact formula are omitted. The bijective variable map places proof-only variables before the core variables. Initial and learned tautologies are explicit intake blockers.

The rebased CNF/LRAT is **unchecked after compaction**. The existing Lean route is `Std.Tactic.BVDecide.LRAT.check_sound`, with a kernel-proved finite premise. CNF Nat variables use DIMACS absolute variable minus1; IntAction remains signed1-based. No native_decide or ofReduceBool proof is accepted here.

Small exact receipts and compact data publish to this owned analysis branch only. Any file exceeding8MiB stays in the extraction artifact and is explicitly listed. Main remains unchanged; P196 remains unresolved.
