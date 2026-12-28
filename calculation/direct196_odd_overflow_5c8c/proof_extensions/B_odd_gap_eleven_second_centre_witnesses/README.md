# Explicit full inverse witnesses for both second centres

Status: SOURCE_ONLY_UNCOMPILED. P196 remains undecided.

## Complete formulas

Write H(m)=[5,15] ++ 9^m ++ [15,5,5] for the existing firstInverseHalf.
The notation 9^k means k copies of9, while oddMirror(X,z)=X ++ [z] ++ reverse(X).

- m=k+1: oddMirror([2,17,14] ++ 9^k ++ [7,2,12],14) is a full canonical nongrowing inverse over H(m), normalized target centre5.
- m=k+2: oddMirror([2,17,14] ++ 9^k ++ [4,7,12,12],4) is another full canonical nongrowing inverse over H(m), normalized target centre5.
- m=k+3: fix S=[2,17,14] ++ 9^(k+2) ++ [7,2,12]. The SAME complete middle word oddMirror(S,14) lies over H(m). In turn, oddMirror([1,8,17] ++ 9^k ++ [4,4,13,10,15],16) is a full canonical nongrowing inverse over S, normalized target centre7.

The half lengths are k+6, k+7, k+8 respectively; all full widths equal
2*m+11 in the corresponding parameterization. Literal centres14,4,16
are specified in the full words, not free existential parameters.

## Argument

The existing Local relation supplies the fixed exterior paths. State2
has a self-loop reading target9 with source9. Induction inserts an
arbitrary block of9s without changing either boundary state.

The second centre14 path starts0→1→3→2 with source2,17,14 over5,15,9.
Its suffix2→0→1→3 reads source7,2,12 over15,5,5 and closes with
Center(5,3,14).

For centre4, the established replicate_snoc moves one last target9 to
the suffix. That suffix2→0→1→3→2 reads source4,7,12,12 over9,15,5,5
and closes with Center(5,2,4).

For the third inverse, the exterior0→0→1→2 reads source1,8,17 over2,17,14.
Two last target9s move to the suffix. The path2→0→1→3→3→3 reads
source4,4,13,10,15 over9,9,7,2,12 and closes with Center(7,3,16).

Fixed Local/Center propositions are literal Lean decide goals.
oddPath_iff_actual gives the complete coefficient-word successor;
canonicalOdd_of_encoding gives the complete canonical fiber, with
positive outer coefficient2 or1. The third theorem's normalized
centre7 produces14, so its full output is the SAME middle word in
the first clause. There is no boundary-only substitution.

## Scope and remaining obligations

The explicit formulas strengthen the previous source ambiguity result:
they identify both middle-column alternatives. Centre14 cannot be
excluded merely by requiring a third nongrowing full inverse.

No actual196 occurrence, fourth/fifth ordinary history, or complete
classification is asserted. The exact BNonfullOddCentreRefinement
record remains a required narrow source/scope check after the shared
Git hold. No branch hypothesis is inferred from placeholder names.

Three public theorem bodies, four private path proofs, a full3 type/
axiom audit, and19 fixed Local plus3 terminal arithmetic checks are
preserved. These authored checks are not Lean execution receipts.
No holes or axiom declarations occur. Native compilation and dependency
admission remain pending; this packet is excluded from the verified tree.

Independent source review is assigned to issue_frontier. After shared
access recovery, publish this source packet plus the peer, following
the already-prioritized frozen count425 review receipts. Keep the
count425 cohort unchanged. Continue by checking the exact deeper
refinement before examining the SAME centre14 branch's fourth/fifth
history. No original accepted action needs replay.
