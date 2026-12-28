# First-I256 independent source/data/API review

Selected source: a2ebee4c35befbd0163ffa316598316f81efdeff
Selected imported audit: ecdebddec5f28973d752c8a12576d44e77fa53cd

## Result

PASS 3137 checks / 12 findings. One selected comparison completed, with zero comparison failures and no source or audit changes. This is SOURCE_ONLY_UNCOMPILED.

All 256 target rows and all 483 ordered parent entries match the saved result. The complete saved partition has 299 nongrowing entries, 184 growing entries, and 15 empty rows. The exact attained parent-head set is [1,2,3,4,6,7,8,13,15,17].

## Public API and audit

- checked_rows: arity 0; its finite assertion is exactly the selected frontierRows relation.
- predecessor_supported: arity 4, ordered p, q, hp, hq; the target and predecessor membership hypotheses remain explicit.
- parent_outer_allowed: arity 4, ordered p, q, hp, hq; the complete finite head set remains explicit.

Each imported example has the entire source type and fully applied endpoint. The audit contains all three fully qualified axiom queries. No actual axiom output or Lean compilation is claimed.

The sole import is P196.Agent104P620Witness.PrefixInverse. Its exact held source declares prefixPredecessors : List Nat → List (List Nat), and explicitly treats the relation as a finite-prefix overapproximation. The membership proof is literal reuse of the already-reviewed SixtySeven schema; no provider or old-table proof was replayed.

## Computational boundary

The saved exploration reached its 256-target cap. It retains 209 pending words and completeQueue=false. The source-table review does not establish ancestry closure, a numerical age exclusion, or actual-orbit realization. The saved partition counts are checked against saved data; the inverse itself is not recomputed.

No inverse calculator, explorer, builder, native compiler, host probe, or prior review was executed. A future saved-edge-only graph analysis is a separate task and is absent from this report.

## History and custody

The exact input and checker were genuinely created and wholly read before the comparison. Source, audit, saved result, source input, explorer provenance and reused contexts have explicit per-file custody. Report and execution were genuinely saved and wholly read afterward.

One pre-dispatch interruption preceded this review and did not execute a comparison. There are no source corrections, reader failures, or repeated comparisons in this selected scope.

The compact report is a serialization-only companion: parsing it and pretty-printing with two-space indentation plus LF reproduces the full report exactly. No mathematical comparison was rerun to create it.

Reviewer 387 did not author the selected source or saved exploration. Adjacent earlier table/rank reviews are disclosed and reused only in their established scope.
