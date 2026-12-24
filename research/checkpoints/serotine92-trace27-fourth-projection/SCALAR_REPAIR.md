# Original scalar diagnostic 和 exact constructor repair

Original actual run: [51676954673](https://github.com/taco-jpg/p196-algorithm/actions/runs/51676954673), job159742738354. Permanent failed-evidence commit: [d63e1221afdcb468a11531986669e93fc7fc5f46](https://github.com/taco-jpg/p196-algorithm/commit/d63e1221afdcb468a11531986669e93fc7fc5f46).

The strict scalar compiler exited1 after1.417229062 seconds. At source line37, `hx14 : x = 14` was supplied where the elaborated list-membership goal still required `x = 14 ∨ x ∈ []`. The prior simp-only list retained this final empty-list alternative. The only proof change is:

```lean
-- Original failed branch:
    exact Or.inr (Or.inr (Or.inr hx14))
-- Repaired branch:
    exact Or.inr (Or.inr (Or.inr (Or.inl hx14)))
```

The mathematical statement, all arithmetic arguments, physical source 和 both expanded imported audits are unchanged. This repair selects the left side of the final disjunction directly. No placeholder, extra assumption or axiom is added. It remains uncompiled until the reviewed retry actually executes.

The physical consumer never compiled: its controller correctly rejected a new prerequisite without actual acceptance. Original counts were zero successful strict builds, zero replays 和 zero endpoint audits. All103 reused generated files 和 the original636-byte ledger remained intact. The original failed capsule is21365280 bytes, SHA256 `7ff4abfb8aa06699d019a15702258a03dc860020bdb6bb7648030851874ca96c`, with298 payload records. No failed product will be restored as accepted evidence.

A separate metadata failure treated the literal finite branch string in STATUS.md as a filesystem path. STATUS.md now links the exact immutable workflow that defines that trigger. The original reference failure remains in its historical receipt; no validator changes are made. All554 maintenance tests, catalog checks,111 manifests/2475 rows 和 preservation passed in the original run.

The retry retains the same two-module/two-endpoint scope 和 original nineteen accepted imports. Native verification 和 metadata publication are unchanged. P196 remains unresolved.
