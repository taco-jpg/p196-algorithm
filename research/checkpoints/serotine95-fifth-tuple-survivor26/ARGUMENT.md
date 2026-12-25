# Conditional 34-to-26 membership filter

The new endpoint has exactly six ordered arguments: `a b c d h34 hf`. The first four are natural numbers. `h34` supplies membership of the unchanged four-tuple in the full ordered34 list. The only added premise is:

```lean
(hf : (a = 2 → b = 9) ∧ (a = 4 → b = 0 ∨ b = 1 ∨ b = 9))
```

## Exact finite implication

The input list is copied literally from the paired frozen Survivor34 source a20234c11bcc26421adab1a6808f1c58096f0cb1. Its coordinates retain the order (initial fourth, initial fifth, row6 fourth, row6 fifth). No projection or marginal-support join replaces the four-tuple.

For initial fourth2, the first implication removes exactly (2,0,9,9) 和 (2,0,9,14). The three entries with initial fifth9 remain. For initial fourth4, the second implication removes the six entries with initial fifth3. The two entries with initial fifth0 和 four with initial fifth1 remain; the existing list contains no initial-fourth4/initial-fifth9 entry to add. For initial fourth9, both implications have false antecedents, so all17 entries remain. The resulting counts are3+6+17=26, in precisely the inherited order.

## Lean proof construction

Two private definitions contain the exact full lists. A private closed `List.filter` equality uses `decide +kernel`. Its Boolean predicate is the constructive decision of the displayed conjunction, evaluated on the first 和 second projections of the right-associated four-tuple.

The public theorem exposes both full lists. It changes only the conclusion to the private26 definition, rewrites by the closed filter equality, 和 applies `List.mem_filter.mpr`. The original `h34` supplies list membership. The official Lean4.19 `decide_eq_true_iff.mpr hf` supplies the Boolean condition with no classical choice, external evaluation, or admitted proposition.

The source 和 complete imported example contain the exact same1472-byte type. The audit invokes the endpoint on all six arguments 和 includes the same fully qualified axiom query.

## Evidence boundary

The 29 executed static checks verify literal provenance, exact eight deletions, order, coordinates, source/audit type identity, positional application, primary API usage, options, 和 absence of prohibited proof mechanisms. They are source checks, not Lean compilation.

The new source is native-pending. The physical supplier of `hf`, actual196 membership, realizability, branch selection, 和 global nonexistence remain separate obligations. This packet does not repeat an old physical census or accepted theorem. Frozen34 和 the separate32 intermediate are unchanged. No native queue or workflow is modified.
