# FourFour incoming scalar — Lean 4.19 verified

P196 remains OPEN. The finite scalar theorem is now established; the actual-orbit attachment is still a separate pending obligation.

Module: P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar
Theorem: exact_incoming_four_four_sources

For u,a,b in Fin 2 和 W,X in Fin 19, let g=forwardPrefix [5,9,4+4*u,W,X] a 和 d=forwardPrefix g b. If g.take 3=[10,18,8+9*u] 和 d=[1,10,17,9,11], then either
- u=0,W=0,X=9 or14,a=1,b=1; or
- u=1,W=10,X=14,a=0,b=1.

The original definitions are imported unchanged. This theorem is scalar only; it does not itself assert that these words occur in the orbit.

## Original verification

Source2733f83b7edeb8fc39b6bbf60fc5a5cb5b597d5c:1441 B.
Audit a0a195e9f978d6afe125b96b36dacd1c2d0e7937:1032 B.
Object263d0e5f3ff2232f6bfde30a568a53d357f4f4dd:41720 B, SHA2562aab4b6fc2befcaabf723f3f84896f905417f63a6a5537714fa87bf07bf712d8.

All three original stages succeeded: source compilation, exact contract/predicate audit compilation, 和 lean4checker replay of this new module only. The theorem does not depend on any axioms. No accepted provider was recompiled or replayed. The complete three-provider source/object closure was checked against the existing accepted-object manifest; all identities match.

The compile duration was13.752857728s, audit0.214683588s, new-module kernel replay7.288313307s. Full commands, toolchain identities, logs 和 compressed original object are preserved. The executable runner never calls the checker without an explicit new module target.

## Preserved corrections

Attempt001 failed at the import lookup because the first P196 search root shadowed the later accepted-object root. A unified symlink search root corrected this environment issue.
Attempt002 reached elaboration 和 found an unused Direct196Overflow namespace unavailable under ActualPrefix-only imports. The exact source/audit repair deletes that one token from each open header. Contracts, predicates 和 the proof body remain literal; the old357a1d28 source remains in the parent checkpoint.
Attempt003 passed all three actual stages. The first receipt parser recognized bracketed axiom lists but not Lean's explicit axiom-free sentence; RESULT_AXIOM_PARSER_CORRECTED.json records the documentary correction using the unchanged original logs. No Lean stage was rerun for that parser correction. The historical source banner predates this verification; the exact verified bytes are retained.

This is local first-time verification of a new source, outside all frozen external native entries. M257R1 remains untouched. No Git ref or retirement gate was changed.

The prior complete Root95 coordination comment is archived alongside this packet. Further actual-orbit work continues from cf24a38ff2e1aefd806b1a3c78ffb5d487293e47.
