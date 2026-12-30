# Exact all-base integer-interval backward feasibility
**LEAN-VERIFIED.** Converts the complete algorithm theorem of [Agent16F2ExactIntervalPreimage](../../../reports/automata/exterior-position/integer-interval-backward-feasibility.md).
For every base `b>=2`, arbitrary finite binary overflow word and valid supplied cut, six exact affine/carry pieces compute the integer preimage.
The three coefficient regimes and two binary carries are exhaustive; their formulas equal the original modular transition.
Inverse bounds use the exact ceiling and floor, including negative intercepts, without relaxing the carry or coefficient domain.
Interval normalization removes empty pieces, sorts and merges overlaps or integer adjacency, and preserves precisely the represented integers.
Starting from the full terminal coefficient interval, every backward suffix is equivalent to existence of a complete coefficient/binary-carry trajectory.
`exact_interval_algorithm` gives the full suffix theorem; `source_algorithm_complete` supplies the equivalent existing Nat LocalStep semantics.
Full-domain emptiness is equivalent to absence of any relaxed full-time path, with no endpoint-closure assumption.
`empty_excludes_actual_path` excludes original `MultiCounterJunction.TStep` paths; `empty_excludes_positionEdge` excludes every time-closed outgoing source edge.
Nonempty domains do not certify closure or SCCs; finite demonstrations, interval-count bounds, diagonal acyclicity and ordinary/Lychrel conclusions are outside scope.
Lean: `lean/P196/Automata/RootLanguages/IntervalPreimage/`; registry: `lean/registry.d/automata/root-languages/interval-preimage/IntervalPreimage.json`.
Coverage: [PaperIntervalPreimageCoverage.md](../../../reports/automata/carry-transducers/exact-interval-preimages-formalization.md).
