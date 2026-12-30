# Coherent three-column limits of the W20 outer-head argument

Status: LEAN-VERIFIED. Compilation, official kernel replay and endpoint axiom audit passed for source cbd16ead7f1aaa024d5c66e379b2c1b4933a7006. P196 remains unresolved.

## Current physical follow-through

[W20PrefixPhysical](physical-partial-prefix-projection.md) now supplies the actual-edge partial-prefix projection. [W20SavedPrefixCap](saved-prefix-representative-exclusion.md) uses the same actual coefficients and suffix carries to exclude the specified phases47..53 prefixes, hence exactly eight saved traceFor representatives, at every width>=5. The weaker finite certificates remain valid; this does not exclude their head masks, other triple paths, smaller widths or all caps.

## Exact finite statements

The original physical cap predicate is W20ScalarT240.capsB. The new traceB checker is explicitly weaker: it retains the first three coefficients at each actual time, both low/high normalization within that prefix, the prescribed original high exit, the consumed moving head and all240 successor links including239-to0. A moving edge uses a fourth coefficient and a deeper bit shared only within that edge. The full low exit, scalar boundary and temporal sharing of all deeper coefficients are omitted.

all_masks_verified and mask_verified check eight concrete240-row traces. A mask chooses independently whether the head is9 at45,125,205; all other heads equal the bulk value. Two80-row blocks compress these explicit witnesses, but traceB evaluates all240 original phase indices. This does not impose an80-period on an unknown full cap. The unverified pair-support pruning used during search does not appear in the Lean premises.

These finite witnesses show that this particular three-column relation cannot by itself eliminate the remaining head defects. They are not accepted capsB trajectories and do not establish that any defect choice extends to a complete cap.

## Exact failure of naive peeling

The all-bulk projected witness has30 times where its inferred inward head carry differs from the shifted lattice port required after deleting that head. The first-lap residues are12,16,36,38,42,48,50,54,60,66; each repeats in the concrete witness's later two laps. At time12 the head equals bulk3, while the inferred inward carry is0 and the shifted nominal port is1. TripleInterface.lean checks the full count and the specific time12 values.

At time45, both source triples[4,7,11] and[9,7,1], with inward high carry1, produce[9,15,3]. Their outgoing low carries are1 and0 respectively. phase45_merge_with_distinct_low_exits certifies this collision. Equal retained output triples therefore do not identify the missing low interface.

scalar_width_four_first_edge_fails checks a concrete omitted boundary: completing the trace's first triple with the established scalar tail at width4 already fails the original edgeB predicate. No full-cap counterexample is inferred from the relaxation.

## Sources and recovery

Canonical modules:
- lean/P196/Boundaries/Scalar240/ThirdColumn/TripleWitness.lean
- lean/P196/Boundaries/Scalar240/ThirdColumn/TripleInterface.lean

The actual search, all eight uncompressed witnesses, port provenance, finite support, failed-attempt diagnostics and corrected exporter are preserved at source checkpoint d96e2ecdf2d3f3df2d2356a574acba162714f756, branch research/494839-w20-triple-checkpoint, under research/checkpoints/494839-w20-triple. The search used9861 candidate states and26106 witness edges. These computational counts are provenance, not theorem premises.

A delayed local compile diagnosed the reserved name prefix and the unavailable Bool.and_eq_true.mp projection. The checkpoint fixes them to coeffPrefix and explicit Bool.and_eq_true simplification. Source review passed; the hosted canonical receipt determines acceptance. No sorry, admit, custom axiom or native_decide is used.

The established all-width physical theorem remains caps_head_bulk_except45, published at3fb3653c53ff1d628d3a7a3dfb9a0cc1c810a218. Its stronger full-cap premises must not be replaced by this three-column relation. Coordination: issue481 [comment8023257762](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023257762), [comment8023528585](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023528585) and [comment8023632610](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023632610).
