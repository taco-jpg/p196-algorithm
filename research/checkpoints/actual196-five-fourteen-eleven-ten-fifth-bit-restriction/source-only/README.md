# SAME selected m1 fifth-bit restriction

Status: **SOURCE_ONLY_UNCOMPILED**. P196 remains unresolved.

The new module retains the entire original `SelectedFiveGrowingRestrictedHistory` body as a literal prefix, including the SAME e/K/a/b/c/n witness, both canonical clocks, source widthK≥9, K+1=W, all pointwise output columns, growth mode, complete lower and upper carry vectors, and all earlier conditional restrictions. It appends exactly `b=1 → c=1`.

For b1, the old s1→b0 and a1→b0 clauses force s0 and a0 on those original bits. If c0, the SAME actual source has folded prefix[14,18,2,17,5]. The new source-only51-node certificate exclusion is applied at its own widthK, without choosing another predecessor. The fifth14 arm keeps c1 and both terminal carry values n0/n1.

Both public types are complete:153 and218 bytes, with five and eight explicit callers. The1091-byte predicate and its full1064-byte parent are expanded in the imported audit. The dependency graph retains107 exact accepted providers and seven explicitly pending suppliers,114 reachable modules, with no holes or cycles. No pending source is promoted to acceptance.

Author preparation is14/0. The32 logical bit assignments are checked separately; the appended condition removes only s0/a0/b1/c0 with each n. The16 surviving assignments are logical possibilities, not claimed actual orbit occurrences. `research/ConstraintTruthTable.lean.txt` gives exact Lean statements for that finite logical audit.

Run `node replay_preparation.cjs` to reproduce source/API preparation from the exact pinned inputs. This invokes no Lean compiler. The parent source, leaf source and historical parent closure are immutable aliases; their proofs are not rebuilt or replayed. Publication is detached and changes no live reference.
